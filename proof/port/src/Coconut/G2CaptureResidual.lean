import Coconut.G2CarrierRecovery
import Coconut.G2WaitCommit

/-! Bounds for the actual second read after RESET. The saved energy
is summed over every shadow slot and the prepared query occurs once.
The WAIT count and the rational scale coefficients use the same G. -/

namespace Coconut.G2CaptureResidual
noncomputable section
open ScaleProfile CaptureScale WaitProfile ReadySlots
open DecodePrecisionSchedule PositiveQueryCalibration
open G2CarrierRecovery G2ExitCarrierBound CausalNetwork C7DeployedLayout
open C7SameNetworkBoot (constant)
open Groups (Group)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable {p n m G r : ℕ} {eps K : ℚ}

theorem precision_pos (t : ℕ) : 0 < precision t :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) _

section Coefficients

def alpha (p G m : ℕ) (eps K : ℚ) : ℝ := (coefficients p eps K (readRows G m)).1
def gamma (p G m : ℕ) (eps K : ℚ) : ℝ := (coefficients p eps K (readRows G m)).2
def H (R : ReadySlots.Layout p) (v : Vec p) (G m : ℕ) (eps K : ℚ) : ℝ :=
  alpha p G m eps K * (4 + WaitNorm.saved R v) + gamma p G m eps K
def residual (G m : ℕ) (eps K : ℚ) (a : ℝ) : ℝ :=
  (beta eps K : ℝ)^((m+1)*(G+5)+1) * a⁻¹^2

theorem gains (he : 0 < eps) (hk : BosBounds.GainBudget eps K) :
    (0 ≤ b eps K ∧ b eps K ≤ 1/4) ∧ (0 ≤ beta eps K ∧ beta eps K ≤ 1/4) := by
  have k := sq_pos_of_pos hk.1
  unfold b beta
  refine ⟨⟨div_nonneg he.le k.le,?_⟩,div_nonneg (sq_nonneg _) k.le,?_⟩
  · rw [div_le_iff₀ k]
    linarith [hk.2.2.1]
  · rw [div_le_iff₀ k]
    linarith [hk.2.2.2.1]

theorem offsets (G m : ℕ) :
    ∀ d ∈ SeedNorm.rows G m, d.1 ≤ 17/16 ∧ d.2 ≤ 17/16 := by
  have h : initialOffset m ≤ 17/16 ∧ clock12Offset m ≤ 17/16 ∧
      clockVOffset m ≤ 17/16 ∧ finalOffset m ≤ 17/16 := by
    cases m with
    | zero =>
      obtain ⟨a,b,c,d⟩ := terminal_offsets
      rw [a,b,c,d]
      norm_num
    | succ m =>
      obtain ⟨a,b,c⟩ := advancing_offsets m
      rw [a,b,c,initialOffset]
      have e : tick (m+1) ≤ 1/4 := by
        have z := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2)
          (by norm_num) (show 2 ≤ m+1+2 by omega)
        norm_num [tick] at z ⊢
        exact z
      have pos : 0 ≤ tick (m+1) := by unfold tick; positivity
      have s := pow_le_pow_left₀ pos e 2
      constructor
      · linarith
      exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨a,b,c,e⟩ := h
  intro d hd
  simp only [SeedNorm.rows, SeedNorm.tailRows, List.mem_append, List.mem_cons,
    List.mem_replicate, List.not_mem_nil, or_false] at hd
  rcases hd with (rfl|rfl) | ((rfl|rfl)|⟨_,rfl⟩)|rfl <;> simp_all

theorem offsets_read (G m : ℕ) :
    ∀ d ∈ readRows G m, d.1 ≤ 17/16 ∧ d.2 ≤ 17/16 := by
  have step (j : ℕ) :
      ∀ d ∈ SeedScale.runRows G m j, d.1 ≤ 17/16 ∧ d.2 ≤ 17/16 := by
    induction j with
    | zero => simp [SeedScale.runRows]
    | succ j ih =>
      intro d hd
      rcases List.mem_append.mp hd with h|h
      · exact ih d h
      · exact offsets G (m-j) d h
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · exact step _ d h
  · obtain rfl := List.mem_singleton.mp h
    norm_num

theorem gamma_le (p : ℕ) (hb : 0 ≤ b eps K) (hβ : 0 ≤ beta eps K)
    (ds : List (ℚ × ℚ)) (bound : ∀ d ∈ ds, d.1 ≤ 17/16 ∧ d.2 ≤ 17/16) :
    (coefficients p eps K ds).2 ≤ 17/16*(coefficients p eps K ds).1 := by
  induction ds with
  | nil => simp [coefficients]
  | cons d ds ih =>
    have l := bound d (by simp)
    have prev := ih (fun e h => bound e (by simp [h]))
    have hh : d.2+b eps K*d.1 ≤ (1+b eps K)*(17/16) := by
      linarith [mul_le_mul_of_nonneg_left l.1 hb,l.2]
    simp only [coefficients]
    rw [mul_add (17/16 : ℚ)]
    refine add_le_add prev ?_
    convert div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (pow_nonneg hβ ds.length)) (Nat.cast_nonneg (α:=ℚ) p) using 1
    ring

/-- All physical shadows, with no sparsity hypothesis on the user of SAVE. -/
theorem saved_bound (R : ReadySlots.Layout p) (v : Vec p) (prep : ReadyNetwork.Prepared R m v) :
    0 ≤ WaitNorm.saved R v ∧ WaitNorm.saved R v + 6 ≤ (p:ℝ) := by
  let active := Finset.univ.filter (Shadow R)
  have included : active ⊆ Finset.univ.image (persistent R) := by
    intro i hi
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hi
    have low := (ReadySlots.bounds R).2.2.2.2
    exact Finset.mem_image.mpr ⟨⟨i.val,by have := h.2; omega⟩,Finset.mem_univ _,rfl⟩
  have count : active.card ≤ width R :=
    (Finset.card_le_card included).trans (Finset.card_image_le.trans (by simp [Index]))
  have room : width R ≤ p - width R := R.room
  have size : 6 ≤ width R := by have := (ReadySlots.bounds R).2.2.2.2; omega
  have card : (active.card:ℝ) + 6 ≤ p := by exact_mod_cast (show active.card + 6 ≤ p by omega)
  have upper : WaitNorm.saved R v ≤ active.card := by
    unfold WaitNorm.saved
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ _i ∈ active, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨l,u⟩ := prep.saved i (Finset.mem_filter.mp hi).2
        nlinarith
      _ = (active.card:ℝ) := by simp
  exact ⟨Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity), by linarith⟩

theorem ranges (R : ReadySlots.Layout p) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    (G : ℕ) (he : 0<eps) (hk : BosBounds.GainBudget eps K) :
    alpha p G m eps K ∈ Set.Icc (1/(p:ℝ)) (2/(p:ℝ)) ∧
    gamma p G m eps K ∈ Set.Icc 0 (17/16 * alpha p G m eps K) ∧
    H R v G m eps K ∈ Set.Icc (1/(p:ℝ)) 2 := by
  obtain ⟨hb,hβ⟩ := gains he hk
  have hp : 0<p := by have := R.base.base.room; omega
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp
  have h := CaptureCoefficients.alpha_range p eps K hp hb hβ (readRows G m) (by simp [readRows])
  have ha : alpha p G m eps K ∈ Set.Icc (1/(p:ℝ)) (2/(p:ℝ)) := by
    unfold alpha
    constructor
    · simpa using (Rat.cast_le (K:=ℝ)).mpr h.1
    · simpa using (Rat.cast_le (K:=ℝ)).mpr h.2
  have hg : gamma p G m eps K ∈ Set.Icc 0 (17/16 * alpha p G m eps K) := by
    unfold gamma alpha
    constructor
    · exact_mod_cast CaptureCoefficients.gamma_nonnegative p eps K hb.1 hβ.1 _
        (CaptureCoefficients.read_rows_nonnegative G m)
    · simpa using (Rat.cast_le (K:=ℝ)).mpr (gamma_le p hb.1 hβ.1 _ (offsets_read G m))
  refine ⟨ha,hg,?_⟩
  obtain ⟨pos,upper⟩ := saved_bound R v prep
  have nn : 0 ≤ alpha p G m eps K := (by positivity : (0:ℝ) ≤ 1/p).trans ha.1
  unfold H
  constructor
  · nlinarith [ha.1,hg.1,mul_nonneg nn pos]
  · have z := mul_le_mul_of_nonneg_left upper nn
    have lim := (le_div_iff₀ hpr).mp ha.2
    linarith [hg.2]

end Coefficients

section Decay

theorem length_le_bits (p n : ℕ) : n ≤ queryBits p n := by
  have h : 2^n ≤ queryThreshold p n := by
    have e : (2:ℕ)^n ≤ 4^n := Nat.pow_le_pow_left (by decide) _
    unfold queryThreshold toleranceDenominator
    exact e.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<64)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  have h' : (2:ℕ)^n ≤ 2^(queryBits p n) :=
    h.trans (SeedCounter.ceil_log_spec _)
  by_contra hn
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega :
    queryBits p n < n))) h'

/-- A sufficient budget on fixed data. Its left side is in binary
exponents of radius, not inverse squares. -/
def FitsDepth (p G s : ℕ) : Prop :=
  s ≤ (Nat.clog 2 p + 4) * (G+2)

theorem depth_room (p G s n : ℕ) (size : FitsDepth p G s) :
    let m := SeedCounter.rounds p (queryBits p n)
    n+s+1+2*m ≤ (m+1)*(G+5)+1 := by
  intro m
  have len := length_le_bits p n
  have k : Nat.clog 2 p + 4 ≤ m := by unfold m SeedCounter.rounds; omega
  have l := size.trans (Nat.mul_le_mul_right (G+2) k)
  have nm : n ≤ m := by unfold m SeedCounter.rounds; omega
  rw [Nat.mul_add] at l
  rw [Nat.add_mul, Nat.mul_add]
  omega

theorem absorbed {a : ℝ} {j t : ℕ} (hp : 0<p)
    (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (scale : a⁻¹^2 ≤ 4*((2:ℝ)^j)^2)
    (room : j+1+2*SeedCounter.rounds p t ≤ (SeedCounter.rounds p t+1)*(G+5)+1) :
    residual G (SeedCounter.rounds p t) eps K a ∈ Set.Icc 0 (precision t/(64*(p:ℝ))) := by
  let m := SeedCounter.rounds p t
  have ht : (beta eps K : ℝ) ∈ Set.Icc (0:ℝ) (1/4) := by
    constructor
    · exact_mod_cast (gains he hk).2.1
    · simpa using (Rat.cast_le (K:=ℝ)).mpr (gains he hk).2.2
  refine ⟨mul_nonneg (pow_nonneg ht.1 _) (sq_nonneg _),residual_precision_le hp t ?_⟩
  have hs : a⁻¹^2 ≤ (4:ℝ)^(j+1) := by
    refine scale.trans (le_of_eq ?_)
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_succ]
    norm_num
    ring
  calc
    _ ≤ (1/4:ℝ)^((m+1)*(G+5)+1) * (4:ℝ)^(j+1) :=
      mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 _) hs (sq_nonneg _) (by positivity)
    _ ≤ (1/4:ℝ)^(j+1+2*m) * (4:ℝ)^(j+1) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/4) (by norm_num) room) (by positivity)
    _ = (1/16:ℝ)^m := by
      rw [pow_add, pow_mul, mul_right_comm, ← mul_pow]
      norm_num
    _ ≤ 2*(1/16:ℝ)^m := le_mul_of_one_le_left (by positivity) (by norm_num)

theorem calibrated (R : ReadySlots.Layout p) (v : Vec p) {t : ℕ}
    (prep : ReadyNetwork.Prepared R (SeedCounter.rounds p t) v)
    (G : ℕ) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    {a u lam ℓ : ℝ} (pos : 0<u) (actual : lam = -u * v (qprep R))
    (inv : u⁻¹^2 = alpha p G (SeedCounter.rounds p t) eps K * WaitNorm.base R v +
      gamma p G (SeedCounter.rounds p t) eps K + residual G (SeedCounter.rounds p t) eps K a)
    (small : residual G (SeedCounter.rounds p t) eps K a ∈ Set.Icc 0 (precision t/(64*(p:ℝ))))
    (target : ℓ ∈ Set.Icc (0:ℝ) (1/8))
    (under : v (qprep R) ≤ 2*ℓ*Real.sqrt (radicand
      (alpha p G (SeedCounter.rounds p t) eps K) (H R v G (SeedCounter.rounds p t) eps K) ℓ))
    (err : 2*ℓ*Real.sqrt (radicand
      (alpha p G (SeedCounter.rounds p t) eps K) (H R v G (SeedCounter.rounds p t) eps K) ℓ) -
        v (qprep R) ≤ 3*(p:ℝ)*precision (localBits p t)) :
    lam ∈ Set.Icc (-ℓ) 0 ∧ -(1/2:ℝ) ≤ lam ∧ |lam - (-ℓ)| < precision t := by
  let m := SeedCounter.rounds p t
  have hp : 4 ≤ p := by have := R.base.base.room; have := ReadySlots.bounds R; omega
  have hpr : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0<p)
  obtain ⟨ha,_,hh⟩ := ranges R v prep G he hk
  have res := calibrated_query hp t ⟨(by positivity : (0:ℝ) ≤ 1/p).trans ha.1,ha.2⟩
    hh target prep.query.1 under err small.1 small.2
  have eq : H R v G m eps K + alpha p G m eps K * v (qprep R)^2 +
      residual G m eps K a = u⁻¹^2 := by
    rw [inv]
    unfold H WaitNorm.base m
    ring
  have query : -v (qprep R) / Real.sqrt (H R v G m eps K +
      alpha p G m eps K * v (qprep R)^2 + residual G m eps K a) = lam := by
    rw [eq, Real.sqrt_sq (inv_nonneg.mpr pos.le), div_inv_eq_mul,actual]
    ring
  dsimp only at res
  rw [query] at res
  refine ⟨res.1,by linarith [res.1.1,target.2],?_⟩
  rw [sub_neg_eq_add]
  exact res.2.trans_lt (by linarith [precision_pos t])

end Decay

section FixedSearch
open C7FixedTrialToRecords C7SameNetworkBoot EncodedParserFeedbackRun EncodedParserGates
open ConstantParserPrefixCost
open ScaleBounds (Bounded)
open C7R8RestoredReader (encoded)
open C7R9Network (stored)
open C7R8DualPayload (common)

theorem initial_bank (n : ℕ) (fs : List (List Bool)) :
    Bounded 1 (Entry.bank (BosRead.fingerprint (n+1)) fs 0) := by
  let x := BosRead.fingerprint (n+1)
  change Bounded 1 (parserInput (EncodedConstantParser.encode
    (ConstantParserPrefixCost.start x (packed fs))))
  rw [← EncodedConstantParser.boot_entry]
  intro i
  obtain ⟨slot,rfl⟩ := slotIndex.surjective i
  cases slot with
  | reg r =>
    rw [parserInput_register]
    cases r with
    | carrier | unread | markers | left | right => norm_num [registerVector,EncodedConstantParser.start]
    | constant =>
      simp only [registerVector,EncodedConstantParser.start,BootstrapConstant.cast_encode]
      rw [abs_of_nonneg (Stack.encode_bounds _).1]
      exact (Stack.encode_bounds _).2.trans ((Stack.cap_lt_half _).le.trans (by norm_num))
    | fingerprint =>
      change |x| ≤ 1
      rw [abs_of_nonneg (BosBounds.fingerprint_nonneg _)]
      exact (BosBounds.fingerprint_lt_quarter _).le.trans (by norm_num)
    | control c =>
      simp only [registerVector]
      split <;> norm_num
  | test | flag => simp [parserInput,FiniteCircuit.encode,liftRegisters]

theorem padded_bank {D : ℕ} (n : ℕ) (fs : List (List Bool)) {x : Vec D}
    (ext : IsPadded (Entry.bank (BosRead.fingerprint (n+1)) fs 0) x) :
    Bounded 1 x := by
  rw [ext.eq]
  intro i
  unfold padded
  split
  · exact initial_bank n fs _
  · norm_num

theorem logical_box (ls : List (Group p r)) {d : ℕ}
    (factor : (GroupBudget.radius ls:ℝ) ≤ (2:ℝ)^d)
    (x : Vec p) (init : Bounded 1 x) (j : ℕ) :
    Bounded ((2:ℝ)^(d*j)) (Coupled.logical ls x j) := by
  induction j with
  | zero => simpa only [Nat.mul_zero,pow_zero,Coupled.logical] using init
  | succ j ih =>
    intro i
    rw [Coupled.logical, Nat.mul_succ, pow_add, mul_comm]
    exact (GroupBudget.run_bound ls (by positivity : (0:ℝ) ≤ 2^(d*j)) _ ih i).trans
      (mul_le_mul_of_nonneg_right factor (by positivity))

theorem embed_box {D : ℕ} {L : NoPELayout.Layout p} (fit : Fits D L)
    (u : Fin D) (x : Vec D) {A : ℝ} (nn : 0 ≤ A) (hx : Bounded A x) :
    Bounded A (push (move fit) (stored D (encoded u x) 0)) := by
  have en : Bounded A (encoded u x) := by
    intro i
    refine Fin.addCases (m:=readerWidth D) (n:=D) (fun j => ?_) (fun j => ?_) i
    · rw [C7R8RestoredReader.encoded_low]
      split
      · exact hx _
      · simpa using nn
    · rw [C7R8RestoredReader.encoded_high]
      exact hx _
  intro i
  by_cases h : ∃ j, move fit j = i
  · obtain ⟨j,rfl⟩ := h
    rw [push_image,C7R9Network.no_scratch]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      exact en _
    · rw [Fin.append_right]
      simpa using nn
  · rw [push_off _ _ _ h,abs_zero]
    exact nn

variable {q h : ℕ} (P : C7R6SearchBank.Ports q) (work : List (Group q h)) (m : ℕ)

def searchFactor : ℝ :=
  GroupBudget.radius (C7R8DualPayload.rows (common m q)
    (C7R4CommonRead.table m work P.archive))

/-- The repeated factor belongs to the small fixed length program.
It does not include the target machine, its embedding width, the
clock layers, the caller, or any inactive target computation. -/
theorem stage_box {L : NoPELayout.Layout p} (fit : Fits (C7R4CommonRead.w m q+4) L)
    (n : ℕ) (fs : List (List Bool)) {d : ℕ} (growth : searchFactor P work m ≤ (2:ℝ)^d) (j : ℕ) :
    Bounded ((2:ℝ)^(d*j)) (push (move fit)
      (stored _ (encoded ((common m q).unit.castAdd 4) (C7R9Bridge.stage P work m n fs j)) 0)) := by
  apply embed_box _ _ _ (by positivity)
  unfold C7R9Bridge.stage
  exact logical_box _ growth _ (padded_bank n fs
    (C7R4CycleEntry.base_padded m n q fs).append.append.append.append) j

end FixedSearch

section Rows

variable (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
local notation "h₀" => Initialization.slot L.base 0
local notation "front" => network L gs eps K he fs
local notation "last" => C7R3ReaderPrefix.compute L eps K he g
local notation "bs" => (front ++ [last])
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed (word L raw))
local notation "allRows" => (gs ++ [g])
local notation "boot" => InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint (n+1))
local notation "old" => (fun j => (state j).hidden (.inl h₀))
local notation "domain" => Legal L gs g eps K he fs seed raw
local notation "weak" => Transient L gs g eps K he fs seed raw

/-- The row at RESET is an input, so only strictly earlier rows occur
in this estimate. No contract about a later handoff is used. -/
theorem to_reset (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : Groups.run allRows boot h₀ = 1)
    {d z τ C T k : ℕ}
    (factor : (GroupBudget.radius allRows:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^d)
    (box : radius allRows B ≤ (2:ℝ)^z)
    (clock : T ≤ τ+C*C7R5Sizes.L (n+2)^5)
    (le : T ≤ k)
    (early : ∀ j<T, weak j) (late : ∀ j, T ≤ j → j < k → domain B j) :
    (old k)⁻¹^2 ≤ 4*((2:ℝ)^(n+(slack d τ C + z)))^2 := by
  have grow (j : ℕ) (lim : j ≤ T) :
      (old j)⁻¹^2 ≤ 4*((2:ℝ)^(d*j+z))^2 := by
    induction j with
    | zero =>
      rw [Nat.mul_zero,zero_add]
      exact (eos_inverse L gs g eps K he fs seed raw hk hB unit).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (le_trans zero_le_one (le_max_left _ _)) box 2) (by norm_num))
    | succ j ih =>
      have step := expand L gs g eps K he fs seed raw hk linear factor (early j lim)
        (one_le_pow₀ (by norm_num)) (ih (by omega))
      rw [show d*(j+1)+z=d+(d*j+z) by rw [Nat.mul_succ]; omega,pow_add]
      exact step
  let R := (2:ℝ)^(n+(slack d τ C + z))
  have hR : radius allRows B ≤ R :=
    box.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have start : (old T)⁻¹^2 ≤ 4*R^2 := by
    have h := publication_slack d τ C n T clock
    exact (grow T le_rfl).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)) 2) (by norm_num))
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  have tail (i : ℕ) (hi : i ≤ s) : (old (T+i))⁻¹^2 ≤ 4*R^2 := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have prev : (old (T+i))⁻¹^2 ≤ 16*R^2 := by
        linarith [ih (by omega),sq_nonneg R]
      exact (contract_row L gs g eps K he fs seed raw hk linear
        (le_trans (by positivity) hB) _ (late (T+i) (by omega) (by omega)) hR prev).2
  exact tail s le_rfl

end Rows

section Deployment
open G2WaitCommit G2DeployedParameters
variable {d u k s : ℕ} (R : ReadySlots.Layout p) (ts : List (Group p u))
    (fit : Fits d R.base.base) (pr : C7R9Network.Program d r s) (room : Room d k R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit pr room
local notation "g" => commit u fit pr room
local notation "G₀" => (ts.length+groups pr)
local notation "rows" => fullRows ts fit pr room
local notation "live" => C7DeployedLayout.run L rows eps K he fs seed raw
local notation "h₀" => Initialization.slot R.base.base.base 0
local notation "boot" => InitProtocol.bootState R.base.base.base (constant fs) (BosRead.fingerprint (n+1))
local notation "t₀" => queryBits p n
local notation "m₀" => SeedCounter.rounds p t₀
local notation "domain" => Legal L gs g eps K he fs seed raw
local notation "weak" => Transient L gs g eps K he fs seed raw
local notation "input" => (fun j => (AttentionBlock.step (BosRead.parameters (r:=2+span p u d r s)
      R.base.base.base.reader.base eps K he) (live j).caches.1 (live j).hidden).1)

/-- The precondition on s₀ concerns only the network's fixed weights,
the publisher clock constants and the ordinary depth. -/
theorem reset_residual (hk : BosBounds.GainBudget eps K)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : Groups.run rows boot h₀ = 1)
    {j z τ C T i : ℕ}
    (growth : (GroupBudget.radius rows:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^j)
    (box : radius rows B ≤ (2:ℝ)^z)
    (size : FitsDepth p G₀ (slack j τ C + z))
    (clock : T ≤ τ+C*C7R5Sizes.L (n+2)^5)
    (le : T ≤ i) (early : ∀ l<T, weak l)
    (late : ∀ l, T ≤ l → l < i → domain B l)
    {v : Vec p} (prep : ReadyNetwork.Prepared R m₀ v)
    {a : ℝ} (atReset : (live i).hidden = a • pair (ReadyReset.reset R v)) :
    residual G₀ m₀ eps K a ∈ Set.Icc 0 (precision t₀/(64*(p:ℝ))) := by
  have hist := to_reset L gs g eps K he fs seed raw hk (commit_D u fit pr room)
    hB unit growth box clock le early late
  have carrier : ReadyReset.reset R v h₀ = 1 := by
    change ReadyReset.reset R v (SampleSlots.reg R.base 0) = _
    simp [ReadyReset.reset_reg,prep.carrier]
  unfold C7DeployedLayout.run at atReset
  rw [full_network] at atReset
  dsimp only at hist
  rw [atReset,Pi.smul_apply,smul_eq_mul,pair_inl,carrier,mul_one] at hist
  exact absorbed (by have := R.base.base.room; omega) he hk hist (depth_room p _ _ n size)

def Magnitude (p : ℕ) (t : ℕ) (α h ℓ x : ℝ) : Prop :=
  x ≤ 2*ℓ*Real.sqrt (radicand α h ℓ) ∧
  2*ℓ*Real.sqrt (radicand α h ℓ) - x ≤ 3*(p:ℝ)*precision (localBits p t)

/-- This premise is about the stored lower radicand and the integer
root, not the unknown input to the attention head. -/
theorem magnitude_of_record {t : ℕ} {α h : ℝ} {ℓ : ℚ}
    (hp : 4 ≤ p) (pos : (ℓ:ℝ) ∈ Set.Ioc (0:ℝ) (1/8))
    (ha : α ∈ Set.Icc 0 (2/(p:ℝ))) (hh : h ∈ Set.Icc (1/(p:ℝ)) 2)
    (A : ℕ) {B : ℕ} (den : 0<B) (lo : 1/(8*(p:ℝ)) ≤ (A:ℝ)/B)
    (weakA : (A:ℝ)/B ≤ radicand α h ℓ)
    (err : radicand α h ℓ - (A:ℝ)/B ≤ 4*precision (localBits p t)) :
    Magnitude p t α h ℓ (prepareMagnitude p t ℓ A B) :=
  (prepareMagnitude_spec hp t pos ha hh A den lo weakA err).2

theorem magnitude_zero (p t : ℕ) (α h : ℝ) :
    Magnitude p t α h 0 0 := by
  unfold Magnitude
  have := precision_pos (localBits p t)
  simp only [mul_zero,zero_mul,sub_zero]
  exact ⟨le_rfl,by positivity⟩

/-- Read the physical coordinate at the actual first block of CAPTURE.
In particular the coefficient G includes every target group, and
the last +1 is the first block of CAPTURE itself. -/
theorem physical_query (hk : BosBounds.GainBudget eps K)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : Groups.run rows boot h₀ = 1)
    {j z τ C T i : ℕ}
    (growth : (GroupBudget.radius rows:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^j)
    (box : radius rows B ≤ (2:ℝ)^z)
    (size : FitsDepth p G₀ (slack j τ C + z))
    (clock : T ≤ τ+C*C7R5Sizes.L (n+2)^5)
    (le : T ≤ i) (early : ∀ l<T, weak l)
    (late : ∀ l, T ≤ l → l < i → domain B l)
    {v : Vec p} (prep : ReadyNetwork.Prepared R m₀ v)
    {a : ℝ} (ha : 0<a) (atReset : (live i).hidden = a • pair (ReadyReset.reset R v))
    {ℓ : ℝ} (target : ℓ ∈ Set.Icc (0:ℝ) (1/8))
    (mag : Magnitude p t₀ (alpha p G₀ m₀ eps K) (H R v G₀ m₀ eps K) ℓ (v (qprep R))) :
    let q := (input (i+(m₀+1))) (.inl (SampleSlots.reg R.base 8))
    q ∈ Set.Icc (-ℓ) 0 ∧ -(1/2:ℝ) ≤ q ∧ |q - (-ℓ)| < precision t₀ := by
  have small := reset_residual R ts fit pr room eps K he fs seed raw hk hB
    unit growth box size clock le early late prep atReset
  obtain ⟨b,hb,_,inv,q⟩ := capture_after_wait R ts fit pr room eps K he hk.1 fs seed raw
    i v prep ha atReset
  exact calibrated R v prep G₀ he hk (a:=a) (u:=b) hb q inv small target mag.1 mag.2

end Deployment

section Compression
open G2WaitCommit G2DeployedParameters FiniteCircuit
open C7FixedTrialToRecords.Round2Clock (pad)
open private G2WaitCommit.basis_reindex from Coconut.G2WaitCommit

/-- Coverage of logical prefixes only. Every actual normalization is
retained in the run and its inverse-square recurrence. -/
def Covers (ys xs : List (Group p r)) : Prop :=
  ∀ (x : Vec p) (i : ℕ), ∃ j, Groups.run (xs.take i) x = Groups.run (ys.take j) x

theorem Covers.refl (xs : List (Group p r)) : Covers xs xs := fun _ i => ⟨i,rfl⟩

theorem skip_id (f : Group p r) (hid : ∀ x, Groups.eval f x=x)
    (front bs : List (Group p r)) (h : ℕ) :
    Covers (front ++ bs) (front ++ (List.replicate h f ++ bs)) := by
  intro x i
  induction front generalizing x i with
  | nil =>
    simp only [List.nil_append]
    induction h generalizing i with
    | zero => exact ⟨i,rfl⟩
    | succ h ih =>
      cases i with
      | zero => exact ⟨0,rfl⟩
      | succ i =>
        simp only [List.replicate_succ, List.cons_append, List.take_succ_cons, Groups.run,hid]
        exact ih i
  | cons a front ih =>
    cases i with
    | zero => exact ⟨0,rfl⟩
    | succ i =>
      obtain ⟨j,hj⟩ := ih (Groups.eval a x) i
      exact ⟨j+1,hj⟩

theorem blank_wrap {d k : ℕ} {L : NoPELayout.Layout p} (room : Room d k L) (b : ℕ) {u : ℕ}
    (x : Vec p) :
    Groups.eval (widen (wrap room (pad b (G2TargetPrefix.blank p u)))) x=x := by
  rw [widen_eval]
  let e := (perm room).toEmbedding
  funext j
  have inside : ∃ i, e i=j := (perm room).surjective j
  have aa (i : Fin p) : (pad b (G2TargetPrefix.blank p u)).A i = basis i := by
    funext k
    simp [pad,G2TargetPrefix.blank,Matrix.one_apply,basis]
  have dd (i : Fin p) : (pad b (G2TargetPrefix.blank p u)).D i = 0 := by
    funext j
    refine Fin.addCases (fun x => ?_) (fun x => ?_) j
    · simp [pad,G2TargetPrefix.blank]
    · simp [pad]
  change Groups.eval (G2WaitCommit.gate (Initialization.slot L.base 10) (compileGroup e (pad b (G2TargetPrefix.blank p u)))) x j=_
  apply gate_preserve
  · simp only [compileGroup,dif_pos inside,aa,G2WaitCommit.basis_reindex,inside.choose_spec]
  · simp only [compileGroup,dif_pos inside,dd]

theorem cover_reserve {d k u s : ℕ} {L : NoPELayout.Layout p}
    (ts : List (Group p u)) (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (room : Room d k L) (h : ℕ) :
    Covers (fullRows ts fit pr room)
      (fullRows (G2TargetPrefix.reserve p u h ++ ts) fit pr room) := by
  simp only [fullRows,frontRows,ordinaryRows,«prefix»,G2TargetPrefix.reserve,
    List.map_append,List.map_replicate,List.append_assoc]
  exact skip_id _ (blank_wrap room _ (u:=u)) _ _ _

theorem passive_reserve {d k u : ℕ} {L : NoPELayout.Layout p}
    {ts : List (Group p u)} {room : Room d k L} (ht : Passive room ts) (h : ℕ) :
    Passive room (G2TargetPrefix.reserve p u h ++ ts) := by
  intro x zero sh0 g hg
  rcases List.mem_append.mp hg with h₁|h₂
  · exact reserve_passive room u h x zero sh0 g h₁
  · exact ht x zero sh0 g h₂

end Compression

section Rows
open G2TerminalTransport
open private G2ExitCarrierBound.eos_core_transport from Coconut.G2ExitCarrierBound
open ScaleBounds (Bounded)

variable (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)

local notation "h₀" => Initialization.slot L.base 0
local notation "front" => network L gs eps K he fs
local notation "last" => C7R3ReaderPrefix.compute L eps K he g
local notation "bs" => (front ++ [last])
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed (word L raw))
local notation "allRows" => (gs ++ [g])
local notation "propAt" => (fun j => proposed g.A (feedbackZ L gs g eps K he fs seed raw j))
local notation "readAt" => logicalRead L gs g eps K he fs seed raw
local notation "old" => (fun j => (state j).hidden (.inl h₀))
local notation "domain" => Legal L gs g eps K he fs seed raw

local notation "boot" => InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint (n+1))

theorem compressed_eos (ys : List (Group p r)) (cover : Covers ys allRows)
    (hk : BosBounds.GainBudget eps K)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : Groups.run allRows boot h₀ = 1) :
    (old 0)⁻¹^2 ≤ 4*(radius ys B)^2 := by
  let token := BootSampleInput.prompt raw
  have ht (i : Fin (n+2)) : token i = .bos ↔ i.val=0 := BootSampleInput.prompt_bos raw i
  have base := ReadoutFeedback.prefill_formula L.base eps K (constant fs) he hk.1 seed token ht
  have hp : 0 < p := by have := L.base.room; omega
  have hB' : 0 ≤ B := le_trans (by positivity) hB
  let a := bootGain L eps K (constant fs) (token (Fin.last (n+1))) (n+1)
  have ha : 0 < a := nextScale_pos he hk.1 _ _ _ (BosBounds.kappa_pos he hk.1 _) _
  have hin : a⁻¹^2 ≤ 4*(radius ys B)^2 :=
    boot_bound L he hk _ _ _ (le_max_left _ _) (hB.trans (radius_ge _ hB'))
  have hboot : Bounded B boot := fun i => (boot_box _ _ _ i).trans hB
  have cap := through_groups he hk allRows boot ha hin (fun i => by
    obtain ⟨j,hj⟩ := cover boot i
    rw [hj]
    exact energies hp ys hB' boot hboot j)
  have eq : (state 0).hidden =
      Groups.runScale eps K allRows a boot • pair (Groups.run allRows boot) :=
    (G2ExitCarrierBound.eos_core_transport L gs g eps K he fs seed raw).trans
      ((congrArg (Groups.runBlocks eps K allRows : Phys p → Phys p) base).trans
        (Groups.runBlocks_pair hp eps K he hk.1 allRows ha boot))
  dsimp only
  rw [eq, Pi.smul_apply,smul_eq_mul,pair_inl,unit,mul_one]
  exact cap

theorem compressed_row (ys : List (Group p r)) (skip : Covers ys allRows)
    (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 0 ≤ B) (j : ℕ) (legal : domain B j)
    {R : ℝ} (cover : radius ys B ≤ R)
    (earlier : (old j)⁻¹^2 ≤ 16*R^2) :
    floorAt eps R ≤ propAt j h₀ ∧
    (old (j+1))⁻¹^2 ≤ 4*R^2 := by
  obtain ⟨a,x,ha,row,unit,ready,box,obs,carry⟩ := legal
  have hp : 0 < p := by have := L.base.room; omega
  let y := readAt j a x
  let b := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a x) y
  let z := Groups.run gs y
  let c := Groups.runScale eps K gs b y
  have hR : B ≤ R := (radius_ge ys hB).trans cover
  have hx : energy x ≤ R^2 :=
    ScaleBounds.energy_bound hp (hB.trans hR) x (fun i => (box i).trans hR)
  have hy (i : ℕ) : energy (Groups.run ((allRows).take i) y) ≤ R^2 := by
    obtain ⟨j,hj⟩ := skip y i
    rw [hj]
    exact (energies hp ys hB y obs j).trans (pow_le_pow_left₀
      (hB.trans (radius_ge ys hB)) cover 2)
  have inv : a⁻¹^2 ≤ 16*R^2 := by
    simpa only [row,Pi.smul_apply,smul_eq_mul,pair_inl,unit,mul_one] using earlier
  have hb := BosProtocol.gainScale_pos he hk.1 ha x
  have hb' : 0 < b := BosProtocol.gainScale_pos he hk.1 hb y
  have bnd : b⁻¹^2 ≤ 4*R^2 := read_bound he hk y hb (hy 0) (contract_read he hk x ha hx inv)
  have hgs (i : ℕ) : energy (Groups.run (gs.take i) y) ≤ R^2 := by
    by_cases hi : i ≤ gs.length
    · simpa only [List.take_append_of_le_length hi] using hy i
    · have ht : gs.length ≤ i := by omega
      rw [List.take_of_length_le ht]
      simpa only [List.take_left] using hy gs.length
  have hz : energy z ≤ R^2 := by simpa only [List.take_length] using hgs gs.length
  have hc : 0 < c := Groups.runScale_pos eps K he hk.1 gs hb' _
  have hc' : c⁻¹^2 ≤ 4*R^2 := through_groups he hk gs y hb' bnd hgs
  have pre := prefix_exact L gs g eps K he fs seed raw hk.1 j ha x row ready
  obtain ⟨proposal,out⟩ := commit_exact L gs g eps K he fs seed raw hk.1 linear j hc z pre
  have next : Groups.eval g z h₀ = 1 := by rw [Groups.run_append] at carry; exact carry
  have hnext : energy (Groups.eval g z) ≤ R^2 := by
    have hh := hy (allRows).length
    rw [List.take_length,Groups.run_append] at hh
    exact hh
  constructor
  · change _ ≤ proposed g.A (feedbackZ L gs g eps K he fs seed raw j) h₀
    dsimp only at proposal
    rw [proposal,Pi.smul_apply,smul_eq_mul,next,mul_one]
    exact first_ln_floor he z hc hc' hz
  · dsimp only
    rw [out,Pi.smul_apply,smul_eq_mul,pair_inl,next,mul_one,
      nextScale_inverse_square he hk.1 _ _ _ hc]
    exact block_bound he hk (energy_nonneg z) hz hnext hc'


theorem compressed_expand (ys : List (Group p r)) (skip : Covers ys allRows)
    (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {d j : ℕ} (factor : (GroupBudget.radius ys:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^d)
    (src : Transient L gs g eps K he fs seed raw j)
    {R : ℝ} (one : 1 ≤ R) (prior : (old j)⁻¹^2 ≤ 4*R^2) :
    (old (j+1))⁻¹^2 ≤ 4*((2:ℝ)^d * R)^2 := by
  have pos : 0 < R := lt_of_lt_of_le zero_lt_one one
  have legal := transient_domain L gs g eps K he fs seed raw hk.1 src pos.le prior
  have growth : R ≤ (2:ℝ)^d * R :=
    le_mul_of_one_le_left pos.le (one_le_pow₀ (by norm_num))
  have cov : radius ys (3*((p:ℝ)*R)/2) ≤ (2:ℝ)^d * R := by
    refine max_le (one.trans growth) ?_
    convert mul_le_mul_of_nonneg_right factor pos.le using 1
    ring
  refine (compressed_row L gs g eps K he fs seed raw ys skip hk linear (by positivity) j legal cov ?_).2
  exact prior.trans (by nlinarith [pow_le_pow_left₀ pos.le growth 2])

end Rows

section Sharper
open ScaleBounds (Bounded)
open G2InclusiveReadBound
variable (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
local notation "h₀" => Initialization.slot L.base 0
local notation "front" => network L gs eps K he fs
local notation "last" => C7R3ReaderPrefix.compute L eps K he g
local notation "bs" => (front ++ [last])
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed (word L raw))
local notation "allRows" => (gs ++ [g])
local notation "boot" => InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint (n+1))
local notation "old" => (fun j => (state j).hidden (.inl h₀))
local notation "domain" => Legal L gs g eps K he fs seed raw
local notation "weak" => Transient L gs g eps K he fs seed raw

theorem source_legal (hk : 0<K) {j : ℕ} (early : weak j)
    {x : Vec p} (unit : x h₀=1) (same : ∃ a : ℝ, 0<a ∧ (state j).hidden=a • pair x)
    {B : ℝ} (box : Bounded B x) :
    domain (3*B/2) j := by
  obtain ⟨c,y,hc,actual,hy,ready,carry⟩ := early
  have eq := unique_scale y x _ hy unit _ ⟨c,hc,actual⟩ same
  subst y
  exact to_legal L gs g eps K he fs seed raw hk ⟨c,x,hc,actual,unit,ready,box,carry⟩

/-- A large-layout factor is paid at the latch only. The length search
uses its own fixed table, uniformly over all embeddings of that table. -/
theorem sharper (ys : List (Group p r)) (skip : Covers ys allRows)
    (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : Groups.run allRows boot h₀ = 1)
    {d e z τ C T k : ℕ}
    (factor : (GroupBudget.radius ys:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^e)
    (box : radius ys B ≤ (2:ℝ)^z)
    (clock : T+1 ≤ τ+C*C7R5Sizes.L (n+2)^5)
    (le : T+1 ≤ k)
    (search : ∀ j<T, domain (3*((2:ℝ)^(d*j))/2) j)
    (latch : weak T) (late : ∀ j, T+1 ≤ j → j < k → domain B j) :
    (old k)⁻¹^2 ≤ 4*((2:ℝ)^(n+(slack d τ C + z + e)))^2 := by
  let s := n+(slack d τ C+z)
  have hb : 0 ≤ B := by linarith [abs_nonneg ((constant fs):ℝ)]
  have grow : (GroupBudget.radius ys : ℝ) * B ≤ (2:ℝ)^z :=
    (le_max_right _ _).trans box
  have monotone : radius ys B ≤ (2:ℝ)^s :=
    box.trans (pow_le_pow_right₀ (by norm_num) (by unfold s; omega))
  have init : (old 0)⁻¹^2 ≤ 4*((2:ℝ)^s)^2 :=
    (compressed_eos L gs g eps K he fs seed raw ys skip hk hB unit).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) monotone 2) (by norm_num))
  have before (j : ℕ) (hj : j ≤ T) : (old j)⁻¹^2 ≤ 4*((2:ℝ)^s)^2 := by
    induction j with
    | zero => exact init
    | succ j ih =>
      have hn : d*j ≤ n + slack d τ C :=
        (Nat.mul_le_mul_left d (show j ≤ T+1 by omega)).trans
          (publication_slack d τ C n (T+1) clock)
      have cap : radius ys (3*((2:ℝ)^(d*j))/2) ≤ (2:ℝ)^s := by
        apply max_le (one_le_pow₀ (by norm_num))
        have small : (3:ℝ)/2 ≤ B := by linarith [abs_nonneg ((constant fs):ℝ)]
        have amp : (0:ℝ) ≤ GroupBudget.radius ys :=
          zero_le_one.trans (by exact_mod_cast GroupBudget.radius_one ys)
        calc
          _ = ((GroupBudget.radius ys:ℝ)*(3/2)) * (2:ℝ)^(d*j) := by ring
          _ ≤ (2:ℝ)^z * 2^(d*j) := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left small amp).trans grow) (by positivity)
          _ ≤ (2:ℝ)^s := by
            rw [←pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by unfold s; omega)
      have pre : (old j)⁻¹^2 ≤ 16*((2:ℝ)^s)^2 := by
        linarith [ih (by omega),sq_nonneg ((2:ℝ)^s)]
      exact (compressed_row L gs g eps K he fs seed raw ys skip hk linear
        (by positivity) _ (search j hj) cap pre).2
  have middle := compressed_expand L gs g eps K he fs seed raw ys skip hk linear factor latch
    (one_le_pow₀ (by norm_num)) (before T le_rfl)
  rw [←pow_add] at middle
  have total := monotone.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left s e))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  have after (j : ℕ) (hj : j ≤ i) : (old (T+1+j))⁻¹^2 ≤ 4*((2:ℝ)^(e+s))^2 := by
    induction j with
    | zero => exact middle
    | succ j ih =>
      have pre : (old (T+1+j))⁻¹^2 ≤ 16*((2:ℝ)^(e+s))^2 := by
        linarith [ih (by omega),sq_nonneg ((2:ℝ)^(e+s))]
      exact (compressed_row L gs g eps K he fs seed raw ys skip hk linear hb _
        (late (T+1+j) (by omega) (by omega)) total pre).2
  rw [show n+(slack d τ C + z + e) = e+s by unfold s; omega]
  exact after i le_rfl

end Sharper
 
section Warmup
open G2WaitCommit G2DeployedParameters C7FixedTrialToRecords
open C7R8DualPayload (common)
open C7R9Handoff (program)

variable {q h U k s : ℕ} {L : NoPELayout.Layout p}
    (ts : List (Group p U)) (room : Room (C7R4CommonRead.w m q + 4) k L)
    (P : C7R6SearchBank.Ports q) (work : List (Group q h))
    (next : List (Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "net" => program P work m next
local notation "fg" => frontRows ts fit net room
local notation "cm" => commit U fit net room
local notation "early" => Transient L fg cm eps K hp fs seed raw
local notation "domain" => Legal L fg cm eps K hp fs seed raw

theorem search_legal (hk : 0<K) {hf : fs.length=6} {C t : ℕ}
    {b c : Bool} {v z : List Bool} {orig : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))}
    (pub : Publication ts room P work next fit eps K hp fs orig seed raw hf C t b c v z)
    (weak : ∀ j<t+2, early j) {d : ℕ} (growth : searchFactor P work m ≤ (2:ℝ)^d)
    (j : ℕ) (hj : j<t+1) :
    domain (3*((2:ℝ)^(d*j))/2) j := by
  have row := (pub.prior j (by omega)).2
  unfold C7DeployedLayout.run at row
  rw [full_network] at row
  have h := encoded_unit fit ((common m q).unit.castAdd 4) (C7R9Bridge.stage P work m n fs j) 0
  exact source_legal L fg cm eps K hp fs seed raw hk (weak j (by omega))
    (h.trans (C7R9Bridge.carrier P work m fs hf j)) row
    (stage_box P work m fit n fs growth j)

end Warmup

section Actual
open G2WaitCommit G2DeployedParameters C7FixedTrialToRecords C7FixedTrialToRecords.Round2Output
variable {h u k s q : ℕ} (R : ReadySlots.Layout p) (ts : List (Group p u))
    (room : Room (C7R4CommonRead.w m q+4) k R.base.base)
    (P : C7R6SearchBank.Ports q) (work : List (Group q h))
    (next : List (Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
local notation "D₀" => (C7R4CommonRead.w m q+4)
local notation "pr" => C7R9Handoff.program P work m next
local notation "τ₀" => ConstantParserPrefixCost.parserTicks fs
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit pr room
local notation "g" => commit u fit pr room
local notation "G₀" => (ts.length+groups pr)
local notation "rows" => fullRows ts fit pr room
local notation "live" => C7DeployedLayout.run L rows eps K he fs seed raw
local notation "h₀" => Initialization.slot R.base.base.base 0
local notation "boot" => InitProtocol.bootState R.base.base.base (constant fs) (BosRead.fingerprint (n+1))
local notation "t₀" => queryBits p n
local notation "m₀" => SeedCounter.rounds p t₀
local notation "domain" => Legal L gs g eps K he fs seed raw
local notation "weak" => Transient L gs g eps K he fs seed raw
local notation "input" => (fun j => (AttentionBlock.step (BosRead.parameters (r:=2+span p u D₀ (Entry.Neurons+6+h+6+3+RowWidth+4) s)
      R.base.base.base.reader.base eps K he) (live j).caches.1 (live j).hidden).1)

/-- Read the physical coordinate at the actual first block of CAPTURE.
In particular the coefficient G includes every target group, and
the last +1 is the first block of CAPTURE itself. -/
theorem publication_query (hk : BosBounds.GainBudget eps K)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : Groups.run rows boot h₀ = 1)
    {j e z C t i : ℕ} {hf : fs.length=6}
    {b c : Bool} {xs ys : List Bool} {orig : Phys (C7R9Network.width D₀)}
    (pub : Publication ts room P work next fit eps K he fs orig seed raw hf C t b c xs ys)
    (growth : searchFactor P work m ≤ (2:ℝ)^j)
    {short : List (Group p (2+span p u D₀ (Entry.Neurons+6+h+6+3+RowWidth+4) s))}
    (skip : Covers short rows)
    (factor : (GroupBudget.radius short:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^e)
    (box : radius short B ≤ (2:ℝ)^z)
    (size : FitsDepth p G₀ (slack j τ₀ (C+2) + z + e))
    (le : t+2 ≤ i) (early : ∀ l<t+2, weak l)
    (late : ∀ l, t+2 ≤ l → l < i → domain B l)
    {v : Vec p} (prep : ReadyNetwork.Prepared R m₀ v)
    {a : ℝ} (ha : 0<a) (atReset : (live i).hidden = a • pair (ReadyReset.reset R v))
    {ℓ : ℝ} (target : ℓ ∈ Set.Icc (0:ℝ) (1/8))
    (mag : Magnitude p t₀ (alpha p G₀ m₀ eps K) (H R v G₀ m₀ eps K) ℓ (v (qprep R))) :
    let q := (input (i+(m₀+1))) (.inl (SampleSlots.reg R.base 8))
    q ∈ Set.Icc (-ℓ) 0 ∧ -(1/2:ℝ) ≤ q ∧ |q - (-ℓ)| < precision t₀ := by
  have search := search_legal ts room P work next fit eps K he fs seed raw hk.1 pub early growth
  have hist := sharper L gs g eps K he fs seed raw short skip hk (commit_D u fit pr room)
    hB unit factor box (T:=t+1) (τ:=τ₀) (C:=C+2) ((Nat.le_succ _).trans pub.cost) le
    search (early _ (Nat.lt_succ_self _)) late
  have carrier : ReadyReset.reset R v h₀ = 1 := by
    change ReadyReset.reset R v (SampleSlots.reg R.base 0) = _
    simp [ReadyReset.reset_reg,prep.carrier]
  have witness := atReset
  unfold C7DeployedLayout.run at witness
  rw [full_network] at witness
  dsimp only at hist
  rw [witness,Pi.smul_apply,smul_eq_mul,pair_inl,carrier,mul_one] at hist
  have small := absorbed (eps:=eps) (K:=K) (p:=p) (t:=t₀) (G:=G₀)
    (by have := R.base.base.room; omega) he hk hist (depth_room p _ _ n size)
  obtain ⟨b,hb,_,inv,q⟩ := capture_after_wait R ts fit pr room eps K he hk.1 fs seed raw
    i v prep ha atReset
  exact calibrated R v prep G₀ he hk (a:=a) (u:=b) hb q inv small target mag.1 mag.2

end Actual

section FixedDepth
open LoaderBudgetSearch ConstantParserPrefixCost G2DeployedParameters

/-- Bit envelope before the choice of G. The comparison field is the
actual final number of ordinary groups. -/
def bits (p G : ℕ) := Nat.clog 2 p + 4 + (G+2).log2

def padding (A : ℕ) := 2*(A + excess A)

/-- One fixed padding value absorbs even its own contribution to the
six-field parser. It works for every larger final count as well. -/
theorem fit_fixed (p G A s : ℕ) (large : padding A ≤ G)
    (bound : s ≤ A*bits p G) : FitsDepth p G s := by
  let P := Nat.clog 2 p + 4
  have pos : 4 ≤ P := Nat.le_add_left _ _
  have hl : (G+2).log2 ≤ C7R5Sizes.L (G+2)^5 := by
    have h : C7R5Sizes.L (G+2) = (G+2).log2 + 2 := by
      unfold C7R5Sizes.L F4ReciprocalBitStream.ceilLog2
      rw [if_neg (by omega), Nat.add_sub_cancel]
      omega
    rw [h]
    exact (Nat.le_add_right _ _).trans (Nat.le_self_pow (by decide) _)
  have dec := (Nat.mul_le_mul_left A hl).trans (fifth A G)
  have a : 2*(A+excess A)*P ≤ G*P := Nat.mul_le_mul_right P large
  have b : 4*G ≤ P*G := Nat.mul_le_mul_right G pos
  have c : excess A ≤ excess A*P := Nat.le_mul_of_pos_right _ (by omega)
  change s ≤ P*(G+2)
  change s ≤ A*(P+(G+2).log2) at bound
  nlinarith only [bound,a,b,c,dec,Nat.zero_le P]

theorem log2_bound {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

theorem log2_clog (n : ℕ) : n.log2 ≤ Nat.clog 2 n := by
  apply Nat.le_of_not_gt
  intro big
  have hn : 0<n := by
    by_contra! h
    have hz : n = 0 := by omega
    rw [hz, Nat.log2_eq_log_two] at big
    simp at big
  exact (Nat.not_lt_of_ge ((Nat.log2_self_le hn.ne').trans (SeedCounter.ceil_log_spec n)))
    (Nat.pow_lt_pow_right (by decide) big)

def parserRate (eps : ℚ) (c : ℕ) :=
  37 + 3*((gain eps).log2 + eps.num.natAbs.log2 + eps.den.log2 + 2 + 64*(c+2))

theorem parser_ceiling (p G : ℕ) (eps : ℚ) (costs : Costs) {c : ℕ}
    (hd : costs.budgetCoefficient.log2 ≤ c*bits p G) :
    parserTicks (config costs p G eps).payloads ≤ parserRate eps c * bits p G := by
  let σ := (config costs p G eps).sigma
  let W := bits p G
  have pos : 1 ≤ W := by unfold W bits; omega
  have len : σ.log2 ≤ 64*(c+2)*W := by
    have h : σ ≤ 64*(costs.budgetCoefficient.log2+2) :=
      (firstBudgetExponent_spec costs.budgetCoefficient).2.1
    have b := Nat.log2_le_self σ
    change costs.budgetCoefficient.log2 ≤ c*W at hd
    nlinarith only [h,b,hd,pos]
  have hp : p.log2 ≤ W := (log2_clog p).trans (by unfold W bits; omega)
  have hg : G.log2 ≤ W :=
    (log2_bound (show G ≤ G+2 by omega)).trans (Nat.le_add_left _ _)
  have eq : parserTicks (config costs p G eps).payloads =
      37 + 3*(p.log2 + (gain eps).log2 + G.log2 + eps.num.natAbs.log2 + eps.den.log2 + σ.log2) := by
    rw [parserTicks_eq,config_payload]
    simp only [fields,sixPayloads,fixedPayloads,fixed,List.map_append,List.map_cons,
      List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,List.length_append,
      List.length_cons,List.length_nil,binary_length]
    unfold σ
    omega
  rw [eq]
  let a := (gain eps).log2 + eps.num.natAbs.log2 + eps.den.log2
  have ha : a ≤ a*W := Nat.le_mul_of_pos_right _ pos
  change _ ≤ (37+3*(a+2+64*(c+2)))*W
  unfold a at ha ⊢
  nlinarith only [ha,pos,hp,hg,len]

/-- Neither a word nor the final width appears in this multiplier.
The last two exponents can be obtained from the unpadded group list. -/
def multiplier (eps : ℚ) (c d C : ℕ) :=
  d * parserRate eps c + excess (d*(C+2)) + c

theorem fixed_choice (p G : ℕ) (eps : ℚ) (costs : Costs) (c d C e z : ℕ)
    (cost : costs.budgetCoefficient.log2 ≤ c * bits p G)
    (rad : z + e ≤ c * bits p G)
    (enough : padding (multiplier eps c d C) ≤ G) :
    FitsDepth p G (slack d (parserTicks (config costs p G eps).payloads) (C+2)+z+e) := by
  apply fit_fixed _ _ _ _ enough
  have a := Nat.mul_le_mul_left d (parser_ceiling p G eps costs cost)
  have b : excess (d*(C+2)) ≤ excess (d*(C+2))*bits p G :=
    Nat.le_mul_of_pos_right _ (by unfold bits; omega)
  unfold multiplier slack
  nlinarith only [a,b,rad]


/-- A polynomial bound on the cost coefficient and matrix growth
suffices. The exponents here may cover the original, shorter list. -/
theorem layout_budget (p G : ℕ) (eps : ℚ) (costs : Costs) (a d C : ℕ)
    {r : ℕ} (short : List (Group p r))
    (cost : costs.budgetCoefficient.log2 ≤ a * bits p G)
    (mat : (GroupBudget.radius short : ℝ) ≤ 2^(a*bits p G))
    (large : padding (multiplier eps (2*a+5) d C) ≤ G) :
    ∃ e z : ℕ, (GroupBudget.radius short:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^e ∧
      radius short 5 ≤ (2:ℝ)^z ∧
      FitsDepth p G (slack d (parserTicks (config costs p G eps).payloads) (C+2) + z + e) := by
  let W := bits p G
  have hp : (p:ℝ) ≤ 2^W := by
    exact_mod_cast (SeedCounter.ceil_log_spec p).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by unfold W bits; omega : Nat.clog 2 p ≤ W))
  have nz : 0 < W := by unfold W bits; omega
  refine ⟨a*W+(W+1),a*W+3,?_,?_,?_⟩
  · rw [pow_add,pow_succ]
    exact mul_le_mul mat (by nlinarith) (by positivity) (by positivity)
  · refine max_le (one_le_pow₀ (by norm_num)) ?_
    rw [pow_add]
    exact mul_le_mul mat (by norm_num) (by norm_num) (by positivity)
  · apply fixed_choice p G eps costs (2*a+5) d C
    · exact cost.trans (Nat.mul_le_mul_right W (by omega))
    · change _ ≤ (2*a+5)*W
      nlinarith
    · exact large

end FixedDepth

end
end Coconut.G2CaptureResidual
