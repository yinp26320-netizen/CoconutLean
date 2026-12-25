# CoconutLean

Lean 4 formalization of the seven main results of *Turing Completeness and Characterizing P with Chain of Continuous Thought Softmax Transformers* by Peng Yin and Xiao-Shan Gao.

**Version 1.3.0** covers the 147-page manuscript. Section 1 (pp. 7–8) lists Theorems 1–5, Corollary 6 and Theorem 7. The [arXiv preprint](https://arxiv.org/abs/2612.05083) is available separately. Compared with [arXiv v1](https://arxiv.org/abs/2612.05083v1), the manuscript revises the precision and feedback bounds while retaining the main conclusions.

[**Main statements**](Paper/StatementAudit142.lean) · [**Eleven additional checks**](Paper/Revision19Check.lean) · [**Main axiom reports**](checks/StatementAudit142.log#L157-L163) · [**Download v1.3.0**](https://github.com/yinp26320-netizen/CoconutLean/releases/tag/v1.3.0)

## Paper to Lean

The results are in `CoconutDecember.StatementAudit142`. We keep this original Lean namespace and file name so existing imports and links continue to work. The page numbers refer to the 147-page revision. Write $N=n+2$, including BOS and EOS.

| Result and page | Formal statement | What to check |
|:--|:--|:--|
| Theorem 1, p. 15 | [T1](Paper/StatementAudit142.lean#L26-L47) | Geometric PE loads at EOS and simulates one transition per feedback step. Unrestricted recognition gives RE. |
| Theorem 2, pp. 15–16 | [T2](Paper/StatementAudit142.lean#L50-L55) | Geometric PE preserves the forward time bound $t$. The reverse single-tape bound is $(n+t)^{16}$. Polynomial deadlines give P. |
| Theorem 3, p. 18 | [T3](Paper/StatementAudit142.lean#L59-L132) | NoPE loads within $D N^7 \lceil\log_2 N\rceil^2$ steps. One handoff per word works for every subsequent transition and acceptance observation. |
| Theorem 4, p. 18 | [T4](Paper/StatementAudit142.lean#L135-L141) | For $h=t+(n+1)^8$, NoPE has forward deadline $O(h)$ and reverse single-tape time $O(h^{16})$. Polynomial deadlines give P. |
| Theorem 5, p. 28 | [T5](Paper/StatementAudit142.lean#L145-L154) | A fixed single-tape machine decides whether the stored coordinate reaches the upper threshold from EOS through step $H$, inclusive, in time $O_D((N^r+H)^{16})$. |
| Corollary 6, p. 29 | [C6](Paper/StatementAudit142.lean#L157-L159) | For each fixed positive rational stabilizer, unrestricted recognition gives RE in both settings. |
| Theorem 7, p. 29 | [T7](Paper/StatementAudit142.lean#L163-L189) | FIRST is recognized at EOS with geometric PE. Without PE the optimal first acceptance time is $\Theta(\log N)$. The lower bound covers every sufficiently long positive input. |

### Checks added in v1.3.0

The revision explains how a fixed network executes a program and asks what changes when the feedback deadline need not be polynomial. [Revision19Check.lean](Paper/Revision19Check.lean) proves eleven statements. The [Lean output](checks/Revision19Check.log) includes their types and axiom reports. The seven main statements and proofs are unchanged from v1.2.0.

| Manuscript | What Lean checks |
|:--|:--|
| §§1 and A.4, pp. 5–7 and 41–48 | [compiledPass and feedbackIteration](Paper/Revision19Check.lean#L15-L52) combine two lists of register updates before one commit. Fixed rational computation blocks implement the update up to a positive common scale. Feeding the result back iterates it for any finite number of passes. These two checks use exact arithmetic after the reads. They cover the computation part of the compiler. The broader hypotheses on routines and read interfaces in Lemma A.C and Theorem A.U are outside these two statements. |
| Appendix B.5, pp. 58–59 | [geometricSize](Paper/Revision19Check.lean#L54-L69) checks five layers with two heads each. With $q$ states and $m$ tape symbols, the half-width satisfies $p\le 60q(m+1)^2$. The query, key and value widths are all $p$. |
| §§5.3–5.4 and G.6, pp. 26–28 and 122–123 | [fixedNoPE](Paper/Revision19Check.lean#L83-L119) connects [dimensions and dense parameter count](proof/port/src/Coconut/NoPERationalRecognition.lean#L239-L251), [rational encoding](proof/port/src/Coconut/G6RationalDecoder.lean#L1731-L1741) and the stored run of the same network. For $C'=(q+1)(m+3)^2$ branches after renaming, the count is bounded by a fixed multiple of $(C')^2$ and the bit budget by $b\lceil\log_2(2+C')\rceil$. The design and $b$ are fixed before the source machine. Since $q\ge 1$, $C'\le 18q(m+1)^2$ gives the same asymptotic bounds in the original sizes. [polynomialEnvelope](Paper/Revision19Check.lean#L74-L81) gives the second inequality of (5.2), including the empty input. |
| §§6.1–6.2, pp. 28–29 | [replayTime and windowSearch](Paper/Revision19Check.lean#L123-L166) preserve the same machine and constant for the bounds in $R=N^r+H$ and $J=N+H$. The exponents in $J$ are 16 for geometric PE and 128 for NoPE. A hit persists as the window grows. A successful finite window exists exactly when there is an unrestricted hit. |
| §§6.3 and 8, pp. 29–30 and 32 | [geometricEOS and logDeadline](Paper/Revision19Check.lean#L171-L197) use the same FIRST predicate. Geometric PE separates at EOS. One NoPE model recognizes FIRST with deadline $\lceil\log_2(8N)\rceil$ and every pointwise larger deadline. [deadlineLower and noBoundedDeadline](Paper/Revision19Check.lean#L201-L228) show that every successful NoPE deadline eventually dominates $c\ln N$ for some $c>0$, ruling out even an eventually bounded deadline. No polynomial or monotonicity assumption is needed. |

The deadline results concern FIRST. Whether the two language classes coincide under logarithmic feedback budgets remains open in §8.

### Checks added in v1.2.0

[Revision16Check.lean](Paper/Revision16Check.lean) imports the seven main results. Its seven additional theorems connect the revised text to the existing constructions. The [Lean output](checks/Revision16Check.log) gives their types and axiom reports.

| Manuscript | What Lean checks |
|:--|:--|
| Equation (2.6), p. 10 | [precision](Paper/Revision16Check.lean#L11-L18) recovers $q_i=a(N^r+i)$ with $r=1$ for geometric PE and $r=8$ for NoPE. |
| Theorem 3, p. 18 | [bound_eq](Paper/Revision16Check.lean#L20-L26) identifies the loading bound in T3 with an arithmetic expression in the fixed coefficient table, the stabilizer and the numbers of states and tape symbols. |
| Lemma 2 and the first bound in (5.2), pp. 26–27 | [ofTrace](Paper/Revision16Check.lean#L80-L102) relates the reference clock to the stored run. For each machine and positive rational stabilizer, [uniformBudget](Paper/Revision16Check.lean#L104-L126) supplies one NoPE installation for all input words. Its reference handoff lies within $2^\sigma N^9$ positions. The same handoff satisfies the sharper feedback bound from T3 and gives correct decoding at every subsequent time, including the initial configuration. |
| Theorem 5, p. 28 | [finiteWindow](Paper/Revision16Check.lean#L31-L46) fixes one single-tape machine before the word and the horizon. It applies to any admissible network without requiring it to recognize a language. [inclusive and eosThreshold](Paper/Revision16Check.lean#L48-L58) check both endpoints and a hit exactly at the high threshold with $H=0$. |

### Conventions and proof locations

- The tape extends infinitely in both directions. The [NoPE machine type](proof/port/src/Coconut/NoPERecognition145.lean#L603-L612) and the [single-tape decision convention](proof/pe/dependencies/PET2Polytime.lean#L119-L138) require distinct input and blank symbols and halting accepting states. The [machine type used by T1](proof/pe/dependencies/PEFixedMachine.lean#L36-L43) only requires the two input symbols to be distinct. Section 2.2 leaves the blank and halting conventions implicit. The halting convention matters for exact step-by-step simulation after acceptance.
- The rational base $B>1$ belongs to the [geometric decoder](proof/pe/dependencies/PET1LinearRecognition.lean#L23-L39). It stays fixed across inputs and may depend on the simulated machine.
- [Phases](Paper/StatementAudit142.lean#L65-L92) uses one handoff time per word and includes the initial state. [Stored tape decoding](proof/port/NoPEStoredTape.lean#L45-L105) recovers the state and tape relative to the head. [Prices](proof/port/src/Coconut/NoPEFamily145.lean#L33-L67) gives the arithmetic bound used by `loadingBound`.
- The base precision is $q_i=a(N^r+i)$ with fixed positive integer $a$, $r=1$ for geometric PE and $r=8$ for NoPE. The formalization fixes a deterministic implementation of the coordinatewise numerical rule. [The finite-window proof](proof/pe/dependencies/PaperWindowClosure.lean#L50-L74) includes $H=0$ and equality at the high threshold.
- [PaperShape](Paper/RecheckJKL.lean#L276-L394) specializes the NoPE language results to the architecture in the paper. [strict_standard](Paper/RecheckJKL.lean#L430-L446) supplies the strict low-threshold bound for negative FIRST inputs. The [lower bound](proof/port/src/Coconut/T7StandardFirst.lean#L270-L293) applies with and without a deadline.

### Numerical evaluation in the revised manuscript

The evaluator uses the current position to set its precision. The observation deadline determines how many positions are inspected. It does not change the stored values on a common prefix.

| Manuscript | Lean definitions and checks |
|:--|:--|
| §I.5, p. 131 | [Rational layer bounds](proof/pe/dependencies/EffectiveFactors.lean#L88-L96), [error recurrence](proof/pe/dependencies/LayerRecurrence.lean#L12-L25) and [NoPE input radii](proof/pe/dependencies/EffectiveNetwork.lean#L111-L141) |
| §§J.1–J.3, pp. 132–134 | [Rounding](proof/pe/dependencies/GridWrite.lean#L12), [Taylor approximation](proof/pe/dependencies/RationalExp.lean#L10-L16), [absolute dot-product bound](proof/pe/dependencies/RationalHeadScores.lean#L24-L38) and [least admissible exponential precision](Paper/RecheckJKL.lean#L514-L533) |
| §J.4, p. 134 | [Dyadic endpoints and tolerance](Paper/RecheckJKL.lean#L535-L551) and [bisection stopping rule](proof/pe/dependencies/SqrtBisection.lean#L13-L20) |
| §J.5, pp. 134–136 | [Work grid](proof/pe/dependencies/DyadicGuard.lean#L35-L51), [persistent grids](Paper/RecheckJKL.lean#L553-L559) and [agreement between the NoPE run and the single-tape evaluator](proof/port/T3T5NoPEStandardBridge.lean#L619-L644) |
| §J.6, pp. 136–139 | [Position-dependent radius](proof/pe/dependencies/PEJ6StandardOnlineTrajectory.lean#L33-L50), [first successful logarithm truncation](Paper/RecheckJKL.lean#L561-L574) and [common-prefix equality](proof/pe/dependencies/PEJ6StandardOnlineTrajectory.lean#L103-L110) |

The [supplementary Lean output](checks/RecheckJKL.log#L1665-L1697) includes the four numerical declarations and the checks for bisection depth, work precision and agreement across observation windows.

## Build from source

Use [Elan](https://github.com/leanprover/elan) and Git. The repository pins Lean **4.33.0-rc1** in [lean-toolchain](lean-toolchain) and Mathlib commit `9c0c555bde5a8277cd36dc4dc6dfe2a5a77a2b11` in [lake-manifest.json](lake-manifest.json). From the extracted source directory, run

```sh
lake exe cache get
lake build
```

The first command retrieves Mathlib build artifacts. The default target `CoconutPaper` builds the nine paper modules and their transitive dependencies. On machines with limited memory, set `LEAN_NUM_THREADS=1` before building. On Windows, a short extraction path is recommended.

To build all seven libraries, including the standalone verification entries, run

```sh
lake build CoconutPaper CoconutNoPE CoconutPE CoconutPLDR CoconutPECheck CoconutEntry CoconutJoint
```

## Verify the release

Use Python 3.11 or later. Run `python verify.py` to verify the file checksums, [647 proof modules](MODULES.tsv), Lake roots and recorded axiom reports. After building, `python verify.py --recheck` runs Lean on [RecheckJKL](Paper/RecheckJKL.lean), [StatementAudit142](Paper/StatementAudit142.lean), [Revision16Check](Paper/Revision16Check.lean) and [Revision19Check](Paper/Revision19Check.lean).

After building all seven libraries, replay all 647 proof modules in the Lean kernel with

```sh
lake env lean -s 131072 --run checks/Replay.lean
```

[Replay.lean](checks/Replay.lean) is a standalone audit program. It reads the compiled objects for every indexed module, rejects project axioms and replays the declarations using Lean's kernel with only external dependencies preloaded. Like Lean's own replay procedure, it skips unsafe and partial compiler helpers. Add `--entries` to replay only the twelve verification entries against their prebuilt dependencies. Run the build first so the compiled objects reflect your sources.

To compare a local manuscript with the reference PDF, run

```sh
python verify.py --paper path/to/manuscript.pdf
```

The comparison runs locally. A different PDF hash may reflect a recompilation, even if the text is unchanged.

## Version and provenance

- The reference manuscript has 147 pages and SHA-256 `5b645661749b3f75e36e304ceb401936915d494cafc8b458555d4d737e2172e8`. The repository and source archive exclude the manuscript PDF, compiled objects and local caches.
- For v1.3.0 we recompiled all nine paper modules and three verification entries with Lean 4.33.0-rc1, reusing checked dependency objects. The [verification record](checks/results.json) lists the twelve runs. The seven main results give byte-identical output to v1.2.0.
- The kernel replay checked 123,830 declarations across all 647 proof modules. It used compiled objects and preloaded external dependencies. This was an incremental source build followed by a project-wide kernel replay.
- The seven main results and eighteen revision checks report only `propext`, `Classical.choice` and `Quot.sound`. The [137 supplementary axiom reports](checks/RecheckJKL.log) use only axioms from this same set. The coverage claim concerns the seven main results and the additional declarations linked here. Matching the formal statements to the manuscript is a separate reading of the definitions and conventions.
- [Paper/](Paper) contains the paper entry point, architecture and threshold proofs, and supplementary results. [proof/](proof) contains the geometric PE and NoPE proofs and the modules connecting them. Some names and comments retain earlier draft identifiers.
- [Third-party notices](THIRD_PARTY.md) document the two adapted PLDR source files and the licenses of the pinned dependencies.
