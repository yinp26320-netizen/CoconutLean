"""Verify the source release and optionally run the four paper checks in Lean."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
PREFIX = "CoconutDecember.StatementAudit142."
NAMES = ("T1", "T2", "T3", "T4", "T5", "C6", "T7")
REVISION_PREFIX = "CoconutDecember.Revision16Check."
REVISION_NAMES = ("precision", "bound_eq", "finiteWindow", "inclusive",
                  "eosThreshold", "ofTrace", "uniformBudget")
CURRENT_PREFIX = "CoconutDecember.Revision19Check."
CURRENT_NAMES = ("compiledPass", "feedbackIteration", "geometricSize", "polynomialEnvelope",
                 "fixedNoPE", "replayTime", "windowSearch", "geometricEOS", "logDeadline",
                 "deadlineLower", "noBoundedDeadline")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_named(raw, prefix, names):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)
    require(len(reports) == len(names), "Wrong number of axiom reports for " + prefix)
    require({name for name, _ in reports} == {prefix + n for n in names},
            "Wrong declaration set for " + prefix)
    for name, body in reports:
        require({s.strip() for s in body.split(",")} == STANDARD, "Unexpected axioms in " + name)
    require("sorryAx" not in raw and "error:" not in raw, "Unexpected Lean diagnostic")


def check_reports(raw):
    check_named(raw, PREFIX, NAMES)


def check_revision(raw):
    check_named(raw, REVISION_PREFIX, REVISION_NAMES)


def check_current(raw):
    check_named(raw, CURRENT_PREFIX, CURRENT_NAMES)


EVALUATOR = (
    "CoconutDecember.Evaluator.exponential_precision",
    "CoconutDecember.Evaluator.normalization_choices",
    "CoconutDecember.Evaluator.storage_guards",
    "CoconutDecember.Evaluator.geometric_offset",
    "CoconutDecember.J4.bisectionFuel_le_iff",
    "CoconutDecember.J5.vectorBits_le_iff",
    "CoconutDecember.PEJ6StandardOnlineTrajectory.standard_commonPrefix",
)


def check_supplement(raw):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", raw)
    require("sorryAx" not in raw and "error:" not in raw, "Unexpected supplementary diagnostic")
    require(len(reports) == 137, "Unexpected number of supplementary reports")
    for name, body in reports:
        require({s.strip() for s in body.split(",")} <= STANDARD, "Unexpected axioms in " + name)
    require(set(EVALUATOR) <= {n for n, _ in reports}, "Missing evaluator reports")


def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def check_provenance(hashes, modules, paper, config):
    record = json.loads((ROOT / "checks/results.json").read_text(encoding="utf-8"))
    require(record["modules_index_sha256"] == hashes["MODULES.tsv"], "Module index mismatch")
    require(record["manuscript_pages"] == 147 and record["release"] == "v1.3.0",
            "Wrong manuscript or release")
    require(record["main_result_pages"] == dict(T1=15, T2=15, T3=18, T4=18, T5=28, C6=29, T7=29)
            and record["main_result_end_pages"] == {"T2": 16}, "Wrong manuscript page map")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [record["mathlib"]]
            == [p["rev"] for p in config["require"] if p["name"] == "mathlib"], "Mathlib pin mismatch")
    require(record["flags"] == config["moreLeanArgs"], "Lean flags differ from the build settings")
    require(set(record["runs"]) == set(record["rechecked_modules"]) ==
            {"VerifyNoPEFinal", "VerifyNoPEUnified433", "VerifyMainPE", "FirstLogRun",
             "FirstLogGeometric", "FirstLogLower", "FirstLogNoPE", "FirstBetaLower",
             "RecheckJKL", "StatementAudit142", "Revision16Check", "Revision19Check"},
            "Incomplete verification record")
    replay = record["kernel_replay"]
    require(replay["modules"] == len(modules) and replay["declarations"] > 0 and replay["exit"] == 0
            and replay["program"] == "checks/Replay.lean" and replay["program"] in hashes,
            "Incomplete kernel replay record")
    fingerprint = record["manuscript_sha256"]
    require(fingerprint in (ROOT / modules["StatementAudit142"]).read_text(encoding="utf-8"),
            "Manuscript hash disagrees with the Lean entry point")
    require(fingerprint in (ROOT / "README.md").read_text(encoding="utf-8"),
            "Manuscript hash disagrees with the README")
    if paper is not None:
        require(digest(paper) == fingerprint, "This PDF differs from the manuscript for this release.")
        print("Manuscript SHA-256 matches the release.")
    for name, run in record["runs"].items():
        require(run["exit"] == 0 and hashes[modules[name]] == run["source_sha256"],
                "Source or exit status mismatch for " + name)
        report = "checks/" + name + ".log"
        require(hashes.get(report, hashlib.sha256(b"").hexdigest()) == run["log_sha256"],
                "Log checksum mismatch for " + name)
        output = (ROOT / report).read_text(encoding="utf-8") if report in hashes else ""
        groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
        axioms = {a.strip() for group in groups for a in group.split(",")}
        require(len(groups) == output.count("depends on axioms:") == run["reports"],
                "Report count mismatch for " + name)
        require(axioms <= STANDARD and sorted(axioms) == run["axioms"]
                and "error:" not in output and "sorryAx" not in output, "Bad Lean output for " + name)


def check_files(paper):
    hashes = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        p = (ROOT / name).resolve()
        require(p.is_relative_to(ROOT) and name not in hashes, "Invalid path in manifest")
        require(digest(p) == expected, "Hash mismatch in " + name)
        hashes[name] = expected
    require(len(hashes) == 679, "Incomplete source manifest")
    with (ROOT / "MODULES.tsv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    modules = {row["module"]: row["source"] for row in rows}
    require(len(rows) == len(modules) == 647, "Wrong number of modules")
    for row in rows:
        require(hashes.get(row["source"]) == row["source_sha256"], row["module"])
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    roots = [(m, lib["srcDir"] + "/" + m.replace(".", "/") + ".lean")
             for lib in config["lean_lib"] for m in lib["roots"]]
    require(len(roots) == len(rows) and dict(roots) == modules, "Lake and MODULES.tsv disagree")
    require(config["defaultTargets"] == ["CoconutPaper"], "Wrong build target")
    check_provenance(hashes, modules, paper, config)
    check_supplement((ROOT / "checks/RecheckJKL.log").read_text(encoding="utf-8"))
    check_reports((ROOT / "checks/StatementAudit142.log").read_text(encoding="utf-8"))
    check_revision((ROOT / "checks/Revision16Check.log").read_text(encoding="utf-8"))
    check_current((ROOT / "checks/Revision19Check.log").read_text(encoding="utf-8"))
    print(f"Verified {len(hashes)} checksums and {len(rows)} Lean modules. "
          "Axiom reports verified for 7 main results, 137 supplementary checks "
          "and 18 revision checks (7 + 11).", flush=True)
    return config["moreLeanArgs"]


def recheck(flags, entry, validate):
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "1")
    cmd = ["lake", "env", "lean", *flags, "Paper/" + entry + ".lean"]
    r = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE)
    raw = r.stdout.decode("utf-8")
    if r.returncode:
        sys.stdout.buffer.write(r.stdout)
        raise ValueError("Lean failed. Run lake build first.")
    validate(raw)
    if entry == "RecheckJKL":
        print("Lean checked the supplementary declarations, including the Appendix J rules.", flush=True)
        return
    prefix = {"StatementAudit142": PREFIX, "Revision16Check": REVISION_PREFIX,
              "Revision19Check": CURRENT_PREFIX}[entry]
    for line in raw.splitlines():
        if line.startswith("'" + prefix) and "depends on axioms" in line:
            print(line)
    print(f"Lean checked all {raw.count('depends on axioms:')} declarations in {entry}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recheck", action="store_true", help="Run all four paper checks after lake build")
    parser.add_argument("--paper", type=Path, help="Check a local manuscript PDF against the release hash")
    args = parser.parse_args()
    try:
        flags = check_files(args.paper)
        if args.recheck:
            recheck(flags, "RecheckJKL", check_supplement)
            recheck(flags, "StatementAudit142", check_reports)
            recheck(flags, "Revision16Check", check_revision)
            recheck(flags, "Revision19Check", check_current)
    except (ValueError, OSError, KeyError) as err:
        sys.exit("Verification failed: " + str(err))
