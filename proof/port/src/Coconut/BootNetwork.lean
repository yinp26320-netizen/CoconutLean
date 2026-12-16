import Coconut.BootTransition

/-! Six actual blocks: two nonzero reading blocks followed by the two clock
blocks, one BOOT correction group, and the simultaneous final commit. All
matrices are rational, of fixed width; every block uses both full POST-LNs. -/
namespace Coconut.BootNetwork

open BootTransition Initialization

def zeroHead {p : ℕ} (L : BootTransition.Layout p) : Head p p where
  width_pos := by have := L.base.room; omega
  WQ := 0
  WK := 0
  WV := 0
  bQ := 0
  bK := 0
  bV := 0

def computation {p : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (g : Groups.Group p 2) : AttentionBlock.Parameters p 2 p 2 where
  physical_pos := by have := L.base.room; omega
  head_count_pos := by decide
  eps := eps
  eps_pos := heps
  heads := fun _ => zeroHead L
  WO := 0
  bO := 0
  W1 := firstWeights g.C
  b1 := 0
  W2 := secondWeights K g.A g.D
  b2 := 0

def tail {p : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (gs : List (Groups.Group p 2)) : CausalNetwork.Network p 2 p 2 := gs.map (computation L eps K heps)

def network {p : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) :
    CausalNetwork.Network p 2 p 2 :=
  BosRead.parameters L.base.reader.base eps K heps ::
    ReaderPadding.initial L.base eps K c heps :: tail L eps K heps (groups L)

theorem fixed_depth {p : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) :
    (network L eps K c heps).length = 6 := rfl

theorem computation_ffn {p : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (g : Groups.Group p 2) (x : Phys p) :
    AttentionBlock.feedForward (computation L eps K heps g) x = ffn K g.A g.C g.D x := by
  simp [AttentionBlock.feedForward, computation, ffn]
  rfl

theorem computation_mix {p : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (g : Groups.Group p 2) (a : Fin 2 → Vec p) : AttentionBlock.mix (computation L eps K heps g) a = 0 := by
  funext i
  simp [AttentionBlock.mix, computation, qmul]

theorem computation_finish {p : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (g : Groups.Group p 2) (x : Phys p) (a : Fin 2 → Vec p) :
    AttentionBlock.finish (computation L eps K heps g) x a = computationBlock eps K g.A g.C g.D x := by
  simp only [AttentionBlock.finish, computation_mix, add_zero, computation_ffn]
  simp only [computationBlock, add_zero]
  rfl

theorem tail_pass {p t : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (gs : List (Groups.Group p 2)) (past : CausalNetwork.Caches (tail L eps K heps gs) t) (x : Phys p) :
    (CausalNetwork.pass (tail L eps K heps gs) past x).1 = Groups.runBlocks eps K gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (CausalNetwork.pass (tail L eps K heps gs) past.2
      (AttentionBlock.finish (computation L eps K heps g) x _)).1 = _
    rw [computation_finish]
    exact ih past.2 (computationBlock eps K g.A g.C g.D x)

theorem tail_full {p : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (gs : List (Groups.Group p 2)) (x : AttentionPrefix.Stream p) (n : ℕ) :
    CausalNetwork.full (tail L eps K heps gs) x n = Groups.runBlocks eps K gs (x n) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change CausalNetwork.full (tail L eps K heps gs)
      (AttentionBlock.full (computation L eps K heps g) x) n = _
    rw [ih]
    change Groups.runBlocks eps K gs (AttentionBlock.finish (computation L eps K heps g) (x n) _) = _
    rw [computation_finish]
    rfl

theorem tail_pair {p t : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (tail L eps K heps (groups L)) t) {a : ℝ} (ha : 0 < a) (v : Vec p) :
    (CausalNetwork.pass (tail L eps K heps (groups L)) past (a • pair v)).1 =
      Groups.runScale eps K (groups L) a v • pair (Groups.run (groups L) v) := by
  rw [tail_pass]
  exact Groups.runBlocks_pair (by have := L.base.room; omega) eps K heps hK _ ha v

theorem tail_ready {p t : ℕ} (L : BootTransition.Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (tail L eps K heps (groups L)) t) (v : Vec p) (hv : Ready L.base v) :
    ∃ w : Vec p, Ready L.base w ∧ (CausalNetwork.pass (tail L eps K heps (groups L)) past (pair v)).1 = pair w := by
  refine ⟨Groups.runScale eps K (groups L) 1 v • Groups.run (groups L) v,
    ready_smul L.base _ _ (run_ready L v hv), ?_⟩
  simpa only [one_smul, pair_smul] using tail_pair L eps K heps hK past (by norm_num : (0 : ℝ) < 1) v

theorem tail_profile {p t : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (tail L eps K heps (groups L)) t) {a : ℝ} (ha : 0 < a) (f : ℝ) (b : Bool) :
    (CausalNetwork.pass (tail L eps K heps (groups L)) past (a • pair (profile L c f b))).1 =
      Groups.runScale eps K (groups L) a (profile L c f b) • pair (profile L c f true) := by
  rw [tail_pair L eps K heps hK past ha, run_profile]

/-- Cleanup remains an actual invariant after all four downstream blocks. -/
theorem pass_ready {p t : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K c heps) t) (v : Vec p) :
    ∃ w : Vec p, Ready L.base w ∧ (CausalNetwork.pass (network L eps K c heps) past (pair v)).1 = pair w := by
  obtain ⟨u, hu⟩ := ReadoutFeedback.first_paired L.base eps K heps hK past.1 v
  obtain ⟨z, hz, he⟩ := InitProtocol.step_ready L.base eps K c heps hK past.2.1 u
  change ∃ w, Ready L.base w ∧ (CausalNetwork.pass (tail L eps K heps (groups L)) past.2.2
    (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base eps K c heps) past.2.1
      (AttentionBlock.step (BosRead.parameters (r := 2) L.base.reader.base eps K heps) past.1 (pair v)).1).1).1 = pair w
  rw [ReaderPadding.bos_step_extra (s := 0), hu, ReaderPadding.initial_step_zero, he]
  exact tail_ready L eps K heps hK past.2.2 z hz

/-- The BOOT handoff is committed in the same pass as raw initialization.
No supplied interpreter-correctness premise or runtime decoding is involved. -/
theorem prefill_formula {p n : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    let a := nextScale eps K (matrix L.base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 (BosBounds.kappa p eps K n)
      (BosBounds.profile L.base.reader.base (tokens (Fin.last n)) n)
    (Prefill.prefill (network L eps K c heps) seed (fun j => BosProtocol.embed L.base.reader.base (tokens j))).hidden =
      Groups.runScale eps K (groups L) a (profile L c (BosRead.fingerprint n) false) •
        pair (profile L c (BosRead.fingerprint n) true) := by
  have htail (x : AttentionPrefix.Stream p) (k : ℕ) :
      CausalNetwork.full (network L eps K c heps) x k =
        Groups.runBlocks eps K (groups L)
          (CausalNetwork.full (ReadoutFeedback.network L.base eps K c heps) x k) := by
    let front (r : ℕ) := AttentionBlock.full
      (BosRead.parameters (r := r) L.base.reader.base eps K heps) x
    have hb : front 2 = front 0 := funext fun j =>
      ReaderPadding.bos_full_extra (r := 2) (s := 0) L.base.reader.base eps K heps x j
    have hi := ReaderPadding.initial_full_zero (r := 2) L.base eps K c heps (front 2) k
    have hread := hi.trans (congrArg (fun y =>
      AttentionBlock.full (parameters L.base eps K c heps) y k) hb)
    exact (tail_full L eps K heps (groups L)
      (AttentionBlock.full (ReaderPadding.initial (r := 2) L.base eps K c heps) (front 2)) k).trans
      (congrArg (Groups.runBlocks eps K (groups L)) hread)
  dsimp only
  have he := ReadoutFeedback.prefill_formula L.base eps K c heps hK seed tokens ht
  rw [Prefill.prefill_hidden, CausalNetwork.prefix_eq_full] at he ⊢
  rw [htail]
  rw [he, Groups.runBlocks_pair (by have := L.base.room; omega) eps K heps hK _
    (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _)]
  rw [← profile_boot_state, run_profile]

end Coconut.BootNetwork
