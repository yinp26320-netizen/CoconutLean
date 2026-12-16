# CoconutLean

Lean 4 formalization of the seven main results of [*Turing Equivalence and Characterizing P with Chain of Continuous Thought Softmax Transformers*](https://arxiv.org/abs/2612.05083) by Peng Yin and Xiao-Shan Gao.

**Manuscript covered by v1.1.0.** The 143-page revision is titled *Turing Completeness and Characterizing P with Chain of Continuous Thought Softmax Transformers*. Compared with [arXiv v1](https://arxiv.org/abs/2612.05083v1), the revision adjusts the precision and feedback bounds without changing the main conclusions. Section 1 (p. 7) identifies the seven results formalized below.

[**Read the formal statements**](Paper/StatementAudit142.lean) · [**Inspect the axiom reports**](checks/StatementAudit142.log#L157-L163) · [**Download v1.1.0**](https://github.com/yinp26320-netizen/CoconutLean/releases/tag/v1.1.0)

## Paper to Lean

The results are in `CoconutDecember.StatementAudit142`. We keep this original Lean namespace and file name so existing imports and links continue to work. The page numbers refer to the 143-page revision. Write $N=n+2$, including BOS and EOS.

| Result and page | Formal statement | What to check |
|:--|:--|:--|
| Theorem 1, p. 14 | [T1](Paper/StatementAudit142.lean#L26-L47) | Geometric PE loads at EOS and simulates one transition per feedback step. Unrestricted recognition gives RE. |
| Theorem 2, p. 14 | [T2](Paper/StatementAudit142.lean#L50-L55) | Geometric PE preserves the forward time bound $t$. The reverse single-tape bound is $(n+t)^{16}$. Polynomial deadlines give P. |
| Theorem 3, p. 16 | [T3](Paper/StatementAudit142.lean#L59-L132) | NoPE loads within $D N^7 \lceil\log_2 N\rceil^2$ steps. One handoff per word works for every subsequent transition and acceptance observation. |
| Theorem 4, p. 16 | [T4](Paper/StatementAudit142.lean#L135-L141) | For $h=t+(n+1)^8$, NoPE has forward deadline $O(h)$ and reverse single-tape time $O(h^{16})$. Polynomial deadlines give P. |
| Theorem 5, p. 26 | [T5](Paper/StatementAudit142.lean#L145-L154) | A fixed single-tape machine decides whether the stored coordinate reaches the upper threshold from EOS through step $H$, inclusive, in time $O_D((N^r+H)^{16})$. |
| Corollary 6, p. 27 | [C6](Paper/StatementAudit142.lean#L157-L159) | For each fixed positive rational stabilizer, unrestricted recognition gives RE in both settings. |
| Theorem 7, p. 27 | [T7](Paper/StatementAudit142.lean#L163-L189) | FIRST is recognized at EOS with geometric PE. Without PE the optimal first acceptance time is $\Theta(\log N)$. The lower bound covers every sufficiently long positive input. |

### Conventions and proof locations

- The machine model uses a two-way infinite tape. The two input symbols and the blank are distinct. Accepting states halt. The [NoPE machine type](proof/port/src/Coconut/NoPERecognition145.lean#L603-L612) and [single-tape decision convention](proof/pe/dependencies/PET2Polytime.lean#L119-L138) make these assumptions explicit.
- [Phases](Paper/StatementAudit142.lean#L65-L92) uses one handoff time per word and includes the initial state. [Stored tape decoding](proof/port/NoPEStoredTape.lean#L45-L105) recovers the state and tape relative to the head. [Prices](proof/port/src/Coconut/NoPEFamily145.lean#L33-L67) gives the arithmetic bound used by `loadingBound`.
- The base precision is $q_i=a(N^r+i)$ with fixed positive integer $a$, $r=1$ for geometric PE and $r=8$ for NoPE. The formalization fixes a deterministic implementation of the coordinatewise numerical rule. [The finite-window proof](proof/pe/dependencies/PaperWindowClosure.lean#L50-L74) includes $H=0$ and equality at the high threshold.
- [PaperShape](Paper/RecheckJKL.lean#L276-L394) specializes the NoPE language results to the architecture in the paper. [strict_standard](Paper/RecheckJKL.lean#L430-L446) supplies the strict low-threshold bound for negative FIRST inputs. The [lower bound](proof/port/src/Coconut/T7StandardFirst.lean#L270-L293) applies with and without a deadline.

### Numerical evaluation in the revised manuscript

The evaluator uses the current position to set its precision. The observation deadline determines how many positions are inspected. It does not change the stored values on a common prefix.

| Manuscript | Lean definitions and checks |
|:--|:--|
| §I.5, p. 129 | [Rational layer bounds](proof/pe/dependencies/EffectiveFactors.lean#L88-L96), [error recurrence](proof/pe/dependencies/LayerRecurrence.lean#L12-L25) and [NoPE input radii](proof/pe/dependencies/EffectiveNetwork.lean#L111-L141) |
| §§J.1–J.3, pp. 130–131 | [Rounding](proof/pe/dependencies/GridWrite.lean#L12), [Taylor approximation](proof/pe/dependencies/RationalExp.lean#L10-L16), [absolute dot-product bound](proof/pe/dependencies/RationalHeadScores.lean#L24-L38) and [least admissible exponential precision](Paper/RecheckJKL.lean#L514-L533) |
| §J.4, p. 132 | [Dyadic endpoints and tolerance](Paper/RecheckJKL.lean#L535-L551) and [bisection stopping rule](proof/pe/dependencies/SqrtBisection.lean#L13-L20) |
| §J.5, pp. 132–134 | [Work grid](proof/pe/dependencies/DyadicGuard.lean#L35-L51), [persistent grids](Paper/RecheckJKL.lean#L553-L559) and [agreement between the NoPE run and the single-tape evaluator](proof/port/T3T5NoPEStandardBridge.lean#L619-L644) |
| §J.6, pp. 134–136 | [Position-dependent radius](proof/pe/dependencies/PEJ6StandardOnlineTrajectory.lean#L33-L50), [first successful logarithm truncation](Paper/RecheckJKL.lean#L561-L574) and [common-prefix equality](proof/pe/dependencies/PEJ6StandardOnlineTrajectory.lean#L103-L110) |

The [supplementary Lean output](checks/RecheckJKL.log#L1665-L1697) includes the four new declarations and the checks for bisection depth, work precision and agreement across observation windows.

## Build from source

Use [Elan](https://github.com/leanprover/elan) and Git. The repository pins Lean **4.33.0-rc1** in [lean-toolchain](lean-toolchain) and Mathlib commit `9c0c555bde5a8277cd36dc4dc6dfe2a5a77a2b11` in [lake-manifest.json](lake-manifest.json). From the extracted source directory, run

```sh
lake exe cache get
lake build
```

The first command retrieves Mathlib build artifacts. The default target `CoconutPaper` builds the seven paper modules and their transitive dependencies. To include the other standalone verification entries, run `lake build CoconutPaper CoconutEntry CoconutPECheck`. On machines with limited memory, set `LEAN_NUM_THREADS=1` before building. On Windows, a short extraction path is recommended.

## Verify the release

With Python 3.11 or later, run `python verify.py` to check the files, the [645-module index](MODULES.tsv), the Lake roots and the recorded results. After `lake build`, run `python verify.py --recheck` to have Lean check [the supplementary declarations](Paper/RecheckJKL.lean) and [the seven main results](Paper/StatementAudit142.lean) again.

To check whether a local PDF is the exact manuscript used for this release, run

```sh
python verify.py --paper path/to/manuscript.pdf
```

This optional check compares file hashes locally. Recompiling the same text can change the PDF hash.

## Version and provenance

- The reference PDF has 143 pages and SHA-256 `5197f740fb597dbe7348d8ac2903cc5f838d9e6805f8bbf999af611c0fa4c8c6`. The source archive includes the Lean code and verification records. The PDF, compiled objects and local caches are excluded.
- For v1.1.0 we rechecked `RecheckJKL` and `StatementAudit142` with the pinned Lean version and previously compiled dependencies. The seven main statements and their Lean output are unchanged. All seven report only `propext`, `Classical.choice` and `Quot.sound`. The [verification record](checks/results.json) identifies the two rechecked modules and retains the records for eight unchanged prerequisites. A clean rebuild of every dependency was not performed for this release.
- [Paper/](Paper) contains the paper entry point, architecture and threshold proofs, and supplementary results. [proof/](proof) contains the geometric PE and NoPE proofs and the modules connecting them. Some names and comments retain earlier draft identifiers.
- [Third-party notices](THIRD_PARTY.md) document the two adapted PLDR source files and the licenses of the pinned dependencies.
