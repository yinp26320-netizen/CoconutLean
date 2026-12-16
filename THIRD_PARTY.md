# Third-party materials

## PLDR-LLM mathematical foundations

The following files are copyright 2026 Burc Gokden and are distributed under the [Apache License, Version 2.0](proof/port/pe-prereqs/PldrLlmMathFoundations/LICENSE).

- [LayerNorm.lean](proof/port/pe-prereqs/PldrLlmMathFoundations/LayerNorm.lean)
- [Softmax.lean](proof/port/pe-prereqs/PldrLlmMathFoundations/Softmax.lean)

The CoconutLean copies narrow the Mathlib imports and add a change notice. The declarations and proofs are unchanged. The source revision and file hashes are recorded in [sources.json](proof/port/pe-prereqs/sources.json).

## Lean, Mathlib and transitive dependencies

[The pins directory](pins) preserves the corresponding upstream license files and Mathlib's dependency manifest. [The root manifest](lake-manifest.json) pins the versions used by this project. Each upstream license applies to its respective dependency.
