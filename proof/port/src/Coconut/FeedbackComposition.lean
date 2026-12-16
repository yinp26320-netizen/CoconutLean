import Coconut.SeedPartition

/-! Reassociation of runs preserves the entire indexed runtime state. The
heterogeneous equality only reconciles arithmetic indices; it changes neither
hidden values nor any layer's caches. -/
namespace Coconut.FeedbackComposition

theorem advance_heq {p H d r n m : ℕ} (bs : CausalNetwork.Network p H d r)
    (h : n = m) (s : FeedbackPrefix.State bs n) (t : FeedbackPrefix.State bs m) (hs : HEq s t) :
    HEq (FeedbackPrefix.advance bs s) (FeedbackPrefix.advance bs t) := by
  subst m
  cases eq_of_heq hs
  rfl

theorem continue_add {p H d r n : ℕ} (bs : CausalNetwork.Network p H d r)
    (s : FeedbackPrefix.State bs n) (a b : ℕ) :
    HEq (Prefill.continueRun bs (Prefill.continueRun bs s a) b) (Prefill.continueRun bs s (a+b)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change HEq (FeedbackPrefix.advance bs _) (FeedbackPrefix.advance bs _)
    exact advance_heq bs (Nat.add_assoc n a b) _ _ ih

theorem continue_three {p H d r n : ℕ} (bs : CausalNetwork.Network p H d r)
    (s : FeedbackPrefix.State bs n) (a b c : ℕ) :
    HEq (Prefill.continueRun bs (Prefill.continueRun bs (Prefill.continueRun bs s a) b) c)
      (Prefill.continueRun bs s (a+(b+c))) :=
  (continue_add bs (Prefill.continueRun bs s a) b c).trans (continue_add bs s a (b+c))

theorem observe_eq {p H d r n m : ℕ} (bs : CausalNetwork.Network p H d r) {α : Type*}
    (f : ∀ t, FeedbackPrefix.State bs t → α) (h : n = m)
    (s : FeedbackPrefix.State bs n) (t : FeedbackPrefix.State bs m) (hs : HEq s t) : f n s = f m t := by
  subst m
  rw [eq_of_heq hs]

end Coconut.FeedbackComposition
