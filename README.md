# CoconutLean

Lean 4 formalization of the seven main results of *Turing Completeness and Characterizing P with Chain of Continuous Thought Softmax Transformers* by Peng Yin and Xiao-Shan Gao.

**Version note.** This formalization incorporates minor revisions to the bounds on numerical precision and the number of feedback steps reported in the [arXiv version](https://arxiv.org/abs/2612.05083). These revisions do not affect the main conclusions.

[**Read the formal statements**](Paper/StatementAudit142.lean) · [**Inspect the axiom reports**](checks/StatementAudit142.log#L157-L163) · [**Download the source release**](https://github.com/yinp26320-netizen/CoconutLean/releases/tag/v1.0.0)

## Paper to Lean

The declarations below are in `CoconutDecember.StatementAudit142`. They combine the proofs for geometric positional encoding (PE) and no positional encoding (NoPE) with the model restrictions and quantitative bounds in the paper. Write $N=n+2$, including BOS and EOS.

| Result | Formal statement | What to check |
|:--|:--|:--|
| Theorem 1 | [T1](Paper/StatementAudit142.lean#L26-L47) | Geometric PE loads at EOS and simulates one transition per feedback step. Unrestricted recognition gives RE. |
| Theorem 2 | [T2](Paper/StatementAudit142.lean#L50-L55) | Geometric PE preserves the forward time bound $t$. The reverse single-tape bound is $(n+t)^{16}$. Polynomial deadlines give P. |
| Theorem 3 | [T3](Paper/StatementAudit142.lean#L59-L132) | NoPE loads within $D N^7 \lceil\log_2 N\rceil^2$ steps. One handoff per word works for every subsequent transition and acceptance observation. |
| Theorem 4 | [T4](Paper/StatementAudit142.lean#L135-L141) | For $h=t+(n+1)^8$, NoPE has forward deadline $O(h)$ and reverse single-tape time $O(h^{16})$. Polynomial deadlines give P. |
| Theorem 5 | [T5](Paper/StatementAudit142.lean#L145-L154) | A fixed single-tape machine decides whether the stored coordinate reaches the upper threshold from EOS through step $H$, inclusive, in time $O_D((N^r+H)^{16})$. |
| Corollary 6 | [C6](Paper/StatementAudit142.lean#L157-L159) | For each fixed positive rational stabilizer, unrestricted recognition gives RE in both settings. |
| Theorem 7 | [T7](Paper/StatementAudit142.lean#L163-L189) | FIRST is recognized at EOS with geometric PE. Without PE the optimal first acceptance time is $\Theta(\log N)$. The lower bound covers every sufficiently long positive input. |

### Conventions and proof locations

- The machine model uses a two-way infinite tape. The two input symbols and the blank are distinct. Accepting states halt. The [NoPE machine type](proof/port/src/Coconut/NoPERecognition145.lean#L603-L612) and [single-tape decision convention](proof/pe/dependencies/PET2Polytime.lean#L119-L138) make these assumptions explicit.
- [Phases](Paper/StatementAudit142.lean#L65-L92) uses one handoff time per word and includes the initial state. [Stored tape decoding](proof/port/NoPEStoredTape.lean#L45-L105) recovers the state and tape relative to the head. [Prices](proof/port/src/Coconut/NoPEFamily145.lean#L33-L67) gives the arithmetic bound used by `loadingBound`.
- The base precision is $q_i=a(N^r+i)$ with fixed positive integer $a$, $r=1$ for geometric PE and $r=8$ for NoPE. The formalization fixes a deterministic implementation of the coordinatewise numerical rule. [The finite-window proof](proof/pe/dependencies/PaperWindowClosure.lean#L50-L74) includes $H=0$ and equality at the high threshold.
- [PaperShape](Paper/RecheckJKL.lean#L276-L394) specializes the NoPE language results to the architecture in the paper. [strict_standard](Paper/RecheckJKL.lean#L430-L446) supplies the strict low-threshold bound for negative FIRST inputs. The [lower bound](proof/port/src/Coconut/T7StandardFirst.lean#L270-L293) applies with and without a deadline.

## Build from source

Use [Elan](https://github.com/leanprover/elan) and Git. The repository pins Lean **4.33.0-rc1** in [lean-toolchain](lean-toolchain) and Mathlib commit `9c0c555bde5a8277cd36dc4dc6dfe2a5a77a2b11` in [lake-manifest.json](lake-manifest.json). From the extracted source directory, run

```sh
lake exe cache get
lake build
```

The first command retrieves Mathlib build artifacts. The default target `CoconutPaper` builds the seven paper modules and their transitive dependencies. To include the other standalone verification entries, run `lake build CoconutPaper CoconutEntry CoconutPECheck`. On machines with limited memory, set `LEAN_NUM_THREADS=1` before building. On Windows, a short extraction path is recommended.

## Verify the release

With Python 3.11 or later, the following commands check the archive and then recheck the paper declarations after the build.

```sh
python verify.py
python verify.py --recheck
```

The first command checks the release hashes, the [645-module index](MODULES.tsv), the Lake roots and the recorded axiom reports. The second also runs Lean on [the paper entry point](Paper/StatementAudit142.lean). Its seven `#print axioms` commands report exactly `propext`, `Classical.choice` and `Quot.sound`.

The release checks on Windows recompiled the three verification entries, the six supplementary modules and the final paper entry using previously checked dependencies. The final entry was also checked through `lake env lean` with local build artifacts. These runs reused dependencies. A clean build of the entire dependency tree was not performed for this release. The source archive excludes compiled objects and local build caches.

## Version and provenance

- The statement numbering follows the 142-page manuscript with SHA-256 `503aba59acaa28737e9382b2c70c90fd8ae0447de4bf005167425e10c607c372`. Some underlying module names and comments retain identifiers for earlier drafts.
- [Paper/](Paper) contains the paper entry point, architecture and threshold proofs, and the supplementary FIRST results. [proof/](proof) contains the geometric PE and NoPE proofs and the modules connecting them. [checks/](checks) contains Lean output.
- [Third-party notices](THIRD_PARTY.md) document the two adapted PLDR source files and the licenses of the pinned dependencies.
