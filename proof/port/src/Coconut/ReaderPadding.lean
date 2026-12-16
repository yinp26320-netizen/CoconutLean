import Coconut.ReadoutFeedback

/-! Compatibility when purely affine FFNs are padded by unused ReLU neurons.
Only zero rows/columns are added; the actual physical vectors, heads, output
projections, two full LNs and caches are identical. -/
namespace Coconut.ReaderPadding

theorem ffn_zero_extra {p r s : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ) (x : Phys p) :
    ffn K A (0 : Matrix (Fin r) (Fin p) ℚ) 0 x =
      ffn K A (0 : Matrix (Fin s) (Fin p) ℚ) 0 x := by
  funext i
  cases i <;> simp [ffn, qmul, firstWeights, secondWeights, Fintype.sum_sum_type]

theorem block_zero_extra {p r s : ℕ} (eps K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ) (x : Phys p) :
    computationBlock eps K A (0 : Matrix (Fin r) (Fin p) ℚ) 0 x =
      computationBlock eps K A (0 : Matrix (Fin s) (Fin p) ℚ) 0 x := by
  simp only [computationBlock]
  rw [ffn_zero_extra (s := s)]

theorem bos_finish_extra {p r s : ℕ} (L : BosRead.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (x : Phys p) (a : Fin 2 → Vec p) :
    AttentionBlock.finish (BosRead.parameters (r := r) L eps K heps) x a =
      AttentionBlock.finish (BosRead.parameters (r := s) L eps K heps) x a := by
  rw [BosRead.finish_eq, BosRead.finish_eq, block_zero_extra (s := s)]

theorem bos_step_extra {p r s t : ℕ} (L : BosRead.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (past : AttentionBlock.History 2 t p) (x : Phys p) :
    AttentionBlock.step (BosRead.parameters (r := r) L eps K heps) past x =
      AttentionBlock.step (BosRead.parameters (r := s) L eps K heps) past x := by
  apply Prod.ext
  · exact bos_finish_extra L eps K heps x _
  · rfl

theorem bos_full_extra {p r s : ℕ} (L : BosRead.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (x : AttentionPrefix.Stream p) (n : ℕ) :
    AttentionBlock.full (BosRead.parameters (r := r) L eps K heps) x n =
      AttentionBlock.full (BosRead.parameters (r := s) L eps K heps) x n :=
  bos_finish_extra L eps K heps (x n) _

def initial {p r : ℕ} (L : Initialization.Layout p) (eps K c : ℚ) (heps : 0 < eps) :
    AttentionBlock.Parameters p 2 p r := EosRead.parameters L.reader eps K heps (Initialization.matrix L c) 0 0

theorem initial_finish_zero {p r : ℕ} (L : Initialization.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (x : Phys p) (a : Fin 2 → Vec p) :
    AttentionBlock.finish (initial (r := r) L eps K c heps) x a =
      AttentionBlock.finish (Initialization.parameters L eps K c heps) x a := by
  rw [initial, Initialization.parameters, EosRead.finish_eq, EosRead.finish_eq, block_zero_extra (s := 0)]

theorem initial_step_zero {p r t : ℕ} (L : Initialization.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (past : AttentionBlock.History 2 t p) (x : Phys p) :
    AttentionBlock.step (initial (r := r) L eps K c heps) past x =
      AttentionBlock.step (Initialization.parameters L eps K c heps) past x := by
  apply Prod.ext
  · exact initial_finish_zero L eps K c heps x _
  · rfl

theorem initial_full_zero {p r : ℕ} (L : Initialization.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (x : AttentionPrefix.Stream p) (n : ℕ) :
    AttentionBlock.full (initial (r := r) L eps K c heps) x n =
      AttentionBlock.full (Initialization.parameters L eps K c heps) x n :=
  initial_finish_zero L eps K c heps (x n) _

end Coconut.ReaderPadding
