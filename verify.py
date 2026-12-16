"""Verify the source release, then optionally recheck the seven declarations in Lean."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
PREFIX = "CoconutDecember.StatementAudit142."
NAMES = ("T1", "T2", "T3", "T4", "T5", "C6", "T7")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_reports(raw):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)
    require(len(reports) == len(NAMES), "Expected seven axiom reports")
    require({name for name, _ in reports} == {PREFIX + n for n in NAMES}, "Wrong declaration set")
    for name, body in reports:
        require({s.strip() for s in body.split(",")} == STANDARD, "Unexpected axioms in " + name)
    require("sorryAx" not in raw and "error:" not in raw, "Unexpected Lean diagnostic")


def check_files():
    hashes = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        p = (ROOT / name).resolve()
        require(p.is_relative_to(ROOT) and name not in hashes, "Invalid path in manifest")
        with p.open("rb") as f:
            require(hashlib.file_digest(f, "sha256").hexdigest() == expected, "Hash mismatch in " + name)
        hashes[name] = expected
    with (ROOT / "MODULES.tsv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    modules = {row["module"]: row["source"] for row in rows}
    require(len(rows) == len(modules) == 645, "Wrong number of modules")
    for row in rows:
        require(hashes.get(row["source"]) == row["source_sha256"], row["module"])
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    roots = [(m, lib["srcDir"] + "/" + m.replace(".", "/") + ".lean")
             for lib in config["lean_lib"] for m in lib["roots"]]
    require(len(roots) == len(rows) and dict(roots) == modules, "Lake and MODULES.tsv disagree")
    require(config["defaultTargets"] == ["CoconutPaper"], "Wrong build target")
    check_reports((ROOT / "checks/StatementAudit142.log").read_text(encoding="utf-8"))
    print(f"Verified {len(hashes)} checksums, 645 source modules and 7 recorded axiom reports.", flush=True)
    return config["moreLeanArgs"]


def recheck(flags):
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "1")
    cmd = ["lake", "env", "lean", *flags, "Paper/StatementAudit142.lean"]
    r = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE)
    raw = r.stdout.decode("utf-8")
    if r.returncode:
        sys.stdout.buffer.write(r.stdout)
        raise ValueError("Lean failed. Run lake build first.")
    check_reports(raw)
    for line in raw.splitlines():
        if line.startswith("'" + PREFIX) and "depends on axioms" in line:
            print(line)
    print("Lean checked all seven declarations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recheck", action="store_true", help="Run Lean after lake build")
    args = parser.parse_args()
    try:
        flags = check_files()
        if args.recheck:
            recheck(flags)
    except (ValueError, OSError, KeyError) as err:
        sys.exit("Verification failed: " + str(err))
