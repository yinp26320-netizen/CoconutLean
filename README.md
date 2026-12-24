# CoconutLean

Lean 4 formalization of the seven main results of *Turing Completeness and Characterizing P with Chain of Continuous Thought Softmax Transformers* by Peng Yin and Xiao-Shan Gao.

**Version 1.2.0** covers the 146-page manuscript. Section 1 (p. 7) lists Theorems 1–5, Corollary 6 and Theorem 7. The [arXiv preprint](https://arxiv.org/abs/2612.05083) is available separately. Compared with [arXiv v1](https://arxiv.org/abs/2612.05083v1), the manuscript revises the precision and feedback bounds while retaining the main conclusions.

[**Main statements**](Paper/StatementAudit142.lean) · [**New checks for the revision**](Paper/Revision16Check.lean) · [**Main axiom reports**](checks/StatementAudit142.log#L157-L163) · [**Download v1.2.0**](https://github.com/yinp26320-netizen/CoconutLean/releases/tag/v1.2.0)

## Paper to Lean

The results are in `CoconutDecember.StatementAudit142`. We keep this original Lean namespace and file name so existing imports and links continue to work. The page numbers refer to the 146-page revision. Write $N=n+2$, including BOS and EOS.

| Result and page | Formal statement | What to check |
|:--|:--|:--|
| Theorem 1, p. 15 | [T1](Paper/StatementAudit142.lean#L26-L47) | Geometric PE loads at EOS and simulates one transition per feedback step. Unrestricted recognition gives RE. |
| Theorem 2, p. 15 | [T2](Paper/StatementAudit142.lean#L50-L55) | Geometric PE preserves the forward time bound $t$. The reverse single-tape bound is $(n+t)^{16}$. Polynomial deadlines give P. |
| Theorem 3, p. 17 | [T3](Paper/StatementAudit142.lean#L59-L132) | NoPE loads within $D N^7 \lceil\log_2 N\rceil^2$ steps. One handoff per word works for every subsequent transition and acceptance observation. |
| Theorem 4, p. 18 | [T4](Paper/StatementAudit142.lean#L135-L141) | For $h=t+(n+1)^8$, NoPE has forward deadline $O(h)$ and reverse single-tape time $O(h^{16})$. Polynomial deadlines give P. |
| Theorem 5, pp. 27–28 | [T5](Paper/StatementAudit142.lean#L145-L154) | A fixed single-tape machine decides whether the stored coordinate reaches the upper threshold from EOS through step $H$, inclusive, in time $O_D((N^r+H)^{16})$. |
| Corollary 6, p. 28 | [C6](Paper/StatementAudit142.lean#L157-L159) | For each fixed positive rational stabilizer, unrestricted recognition gives RE in both settings. |
| Theorem 7, p. 29 | [T7](Paper/StatementAudit142.lean#L163-L189) | FIRST is recognized at EOS with geometric PE. Without PE the optimal first acceptance time is $\Theta(\log N)$. The lower bound covers every sufficiently long positive input. |

### Checks added in v1.2.0

[Revision16Check.lean](Paper/Revision16Check.lean) imports the seven main results. Its seven additional theorems connect the revised text to the existing constructions. The [Lean output](checks/Revision16Check.log) gives their types and axiom reports.

| Manuscript | What Lean checks |
|:--|:--|
| Equation (2.6), p. 9 | [precision](Paper/Revision16Check.lean#L10-L18) recovers $q_i=a(N^r+i)$ with $r=1$ for geometric PE and $r=8$ for NoPE. |
| Theorem 3, p. 17 | [bound_eq](Paper/Revision16Check.lean#L19-L26) identifies the loading bound in T3 with an arithmetic expression in the fixed coefficient table, the stabilizer and the numbers of states and tape symbols. |
| Lemma 2 and the first bound in (5.2), p. 26 | [ofTrace](Paper/Revision16Check.lean#L79-L101) relates the reference clock to the stored run. For each machine and positive rational stabilizer, [uniformBudget](Paper/Revision16Check.lean#L103-L126) supplies one NoPE installation for all input words. Its reference handoff lies within $2^\sigma N^9$ positions. The same handoff satisfies the sharper feedback bound from T3 and gives correct decoding at every subsequent time, including the initial configuration. |
| Theorem 5, pp. 27–28 | [finiteWindow](Paper/Revision16Check.lean#L30-L45) fixes one single-tape machine before the word and the horizon. It applies to any admissible network without requiring it to recognize a language. [inclusive and eosThreshold](Paper/Revision16Check.lean#L47-L57) check both endpoints and a hit exactly at the high threshold with $H=0$. |

### Conventions and proof locations

- The tape extends infinitely in both directions. The [NoPE machine type](proof/port/src/Coconut/NoPERecognition145.lean#L603-L612) and the [single-tape decision convention](proof/pe/dependencies/PET2Polytime.lean#L119-L138) require distinct input and blank symbols and halting accepting states. The [machine type used by T1](proof/pe/dependencies/PEFixedMachine.lean#L36-L43) only requires the two input symbols to be distinct.
- The rational base $B>1$ belongs to the [geometric decoder](proof/pe/dependencies/PET1LinearRecognition.lean#L23-L39). It stays fixed across inputs and may depend on the simulated machine.
- [Phases](Paper/StatementAudit142.lean#L65-L92) uses one handoff time per word and includes the initial state. [Stored tape decoding](proof/port/NoPEStoredTape.lean#L45-L105) recovers the state and tape relative to the head. [Prices](proof/port/src/Coconut/NoPEFamily145.lean#L33-L67) gives the arithmetic bound used by `loadingBound`.
- The base precision is $q_i=a(N^r+i)$ with fixed positive integer $a$, $r=1$ for geometric PE and $r=8$ for NoPE. The formalization fixes a deterministic implementation of the coordinatewise numerical rule. [The finite-window proof](proof/pe/dependencies/PaperWindowClosure.lean#L50-L74) includes $H=0$ and equality at the high threshold.
- [PaperShape](Paper/RecheckJKL.lean#L276-L394) specializes the NoPE language results to the architecture in the paper. [strict_standard](Paper/RecheckJKL.lean#L430-L446) supplies the strict low-threshold bound for negative FIRST inputs. The [lower bound](proof/port/src/Coconut/T7StandardFirst.lean#L270-L293) applies with and without a deadline.

### Numerical evaluation in the revised manuscript

The evaluator uses the current position to set its precision. The observation deadline determines how many positions are inspected. It does not change the stored values on a common prefix.

| Manuscript | Lean definitions and checks |
|:--|:--|
| §I.5, p. 130 | [Rational layer bounds](proof/pe/dependencies/EffectiveFactors.lean#L88-L96), [error recurrence](proof/pe/dependencies/LayerRecurrence.lean#L12-L25) and [NoPE input radii](proof/pe/dependencies/EffectiveNetwork.lean#L111-L141) |
| §§J.1–J.3, pp. 131–133 | [Rounding](proof/pe/dependencies/GridWrite.lean#L12), [Taylor approximation](proof/pe/dependencies/RationalExp.lean#L10-L16), [absolute dot-product bound](proof/pe/dependencies/RationalHeadScores.lean#L24-L38) and [least admissible exponential precision](Paper/RecheckJKL.lean#L514-L533) |
| §J.4, p. 133 | [Dyadic endpoints and tolerance](Paper/RecheckJKL.lean#L535-L551) and [bisection stopping rule](proof/pe/dependencies/SqrtBisection.lean#L13-L20) |
| §J.5, pp. 133–135 | [Work grid](proof/pe/dependencies/DyadicGuard.lean#L35-L51), [persistent grids](Paper/RecheckJKL.lean#L553-L559) and [agreement between the NoPE run and the single-tape evaluator](proof/port/T3T5NoPEStandardBridge.lean#L619-L644) |
| §J.6, pp. 135–138 | [Position-dependent radius](proof/pe/dependencies/PEJ6StandardOnlineTrajectory.lean#L33-L50), [first successful logarithm truncation](Paper/RecheckJKL.lean#L561-L574) and [common-prefix equality](proof/pe/dependencies/PEJ6StandardOnlineTrajectory.lean#L103-L110) |

The [supplementary Lean output](checks/RecheckJKL.log#L1665-L1697) includes the four numerical declarations and the checks for bisection depth, work precision and agreement across observation windows.

## Build from source

Use [Elan](https://github.com/leanprover/elan) and Git. The repository pins Lean **4.33.0-rc1** in [lean-toolchain](lean-toolchain) and Mathlib commit `9c0c555bde5a8277cd36dc4dc6dfe2a5a77a2b11` in [lake-manifest.json](lake-manifest.json). From the extracted source directory, run

```sh
lake exe cache get
lake build
```

The first command retrieves Mathlib build artifacts. The default target `CoconutPaper` builds the eight paper modules and their transitive dependencies. To include the other standalone verification entries, run `lake build CoconutPaper CoconutEntry CoconutPECheck`. On machines with limited memory, set `LEAN_NUM_THREADS=1` before building. On Windows, a short extraction path is recommended.

## Verify the release

Use Python 3.11 or later. Run `python verify.py` to verify the file checksums, [646 source modules](MODULES.tsv), Lake roots and recorded axiom reports. After building, `python verify.py --recheck` runs Lean on [RecheckJKL](Paper/RecheckJKL.lean), [StatementAudit142](Paper/StatementAudit142.lean) and [Revision16Check](Paper/Revision16Check.lean).

To compare a local manuscript with the reference PDF, run

```sh
python verify.py --paper path/to/manuscript.pdf
```

The comparison runs locally. A different PDF hash may reflect a recompilation, even if the text is unchanged.

## Version and provenance

- The reference manuscript has 146 pages and SHA-256 `1da9f0b9ae83a3e26f9420d51dcb483962f44a1636b599092f829ff074d3c0fd`. The repository and source archive exclude the manuscript PDF, compiled objects and local caches.
- For v1.2.0 we rechecked the eight paper modules and three verification entries with the pinned Lean version and previously compiled dependencies. The [verification record](checks/results.json) lists the eleven runs. This was an incremental check. The seven main statements and their Lean output are unchanged from v1.1.0.
- The seven main results and seven new revision checks report only `propext`, `Classical.choice` and `Quot.sound`. The [137 supplementary axiom reports](checks/RecheckJKL.log) use only axioms from this same set. The coverage claim concerns the seven main results and the additional declarations linked here.
- [Paper/](Paper) contains the paper entry point, architecture and threshold proofs, and supplementary results. [proof/](proof) contains the geometric PE and NoPE proofs and the modules connecting them. Some names and comments retain earlier draft identifiers.
- [Third-party notices](THIRD_PARTY.md) document the two adapted PLDR source files and the licenses of the pinned dependencies.
