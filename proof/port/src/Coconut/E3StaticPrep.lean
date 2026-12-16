import Coconut.G2CaptureResidual
import Coconut.F4SquareProductGates
import Coconut.G5SharpLoadTime
import Coconut.F4EncodedPopGate
import Coconut.F1ReturnToNextRequest
import Mathlib.Data.Nat.Size

-- StaticScale.lean  SHA-256 041430bfc6340ec8586f10e5e97963bc5f020bec12a382f4a5468615735e7de3

/- Substitute two word-independent rational upper coefficients for the
reader.  Every estimate concerns the original finite WAIT schedule. -/
namespace Coconut.StaticScale
open ScaleProfile SeedScale WaitProfile CaptureScale
open G2CaptureResidual (gains gamma_le offsets)
open CaptureCoefficients (alpha_envelope gamma_nonnegative rows_nonnegative)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500

def stretch (r : ℚ) (s : ℚ × ℚ) := (r*s.1,r*s.2)
def len (G m : ℕ) := (m+1)*(G+5)+1

theorem before (G m k : ℕ) :
    runRows G (m+1) (k+1) = SeedNorm.rows G (m+1) ++ runRows G m k := by
  induction k with
  | zero => simp [runRows]
  | succ k ih =>
    rw [runRows,ih,runRows,Nat.succ_sub_succ_eq_sub,List.append_assoc]

theorem later (G m : ℕ) :
    readRows G (m+1) = SeedNorm.rows G (m+1) ++ readRows G m := by
  simp only [readRows,before,List.append_assoc]

theorem grow (G m : ℕ) :
    SeedNorm.rows G (m+1) =
      (SeedNorm.rows G 1).map (stretch ((1/4:ℚ)^m)) := by
  obtain ⟨a,b,c⟩ := advancing_offsets m
  obtain ⟨d,e,f⟩ := advancing_offsets 0
  have ht : tick (m+1)^2 = (1/4:ℚ)^m*tick 1^2 := by
    unfold tick
    rw [show m+1+2=m+3 by omega,pow_add,mul_pow,←pow_mul,Nat.mul_comm m 2,pow_mul]
    norm_num
  simp only [SeedNorm.rows,SeedNorm.tailRows,a,b,c,d,e,f,initialOffset,ht,
    List.map_append,List.map_cons,List.map_nil,List.map_replicate,stretch]
  ring_nf

variable (p G : ℕ) (eps K : ℚ)
local notation "B" => beta eps K
local notation "C" => coefficients p eps K
local notation "trip" => SeedNorm.rows G 1

theorem addRows (x y : List (ℚ × ℚ)) :
    C (x++y) = ((C y).1+B^y.length*(C x).1,(C y).2+B^y.length*(C x).2) := by
  induction x with
  | nil => simp [coefficients]
  | cons d ds ih =>
    simp only [List.cons_append,coefficients,ih,List.length_append,pow_add]
    congr 1 <;> ring

theorem scaled (x : List (ℚ × ℚ)) (r : ℚ) :
    C (x.map (stretch r)) = ((C x).1,r*(C x).2) := by
  induction x with
  | nil => simp [coefficients]
  | cons d ds ih =>
    simp only [List.map_cons,List.length_map,coefficients,ih,stretch]
    congr 1;ring

theorem byWidth (hp : 0<p) (x : List (ℚ × ℚ)) :
    stretch p (C x) = coefficients 1 eps K x := by
  have h : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  induction x with
  | nil => simp [stretch,coefficients]
  | cons d ds ih =>
    simp only [coefficients,←ih,stretch,Nat.cast_one,div_one]
    congr 1 <;> field_simp

def queueA := (C trip).1 / (1-B^(G+5))
def queueD := (C trip).2 / (1-B^(G+5)/4)

def fixedA := (C (readRows G 0)).1+B^(len G 0)*queueA p G eps K
def fixedD := (C (readRows G 0)).2+B^(len G 0)*queueD p G eps K

theorem fixed_scale (hp : 0<p) :
    (p:ℚ)*fixedA p G eps K = fixedA 1 G eps K ∧
    (p:ℚ)*fixedD p G eps K = fixedD 1 G eps K := by
  unfold fixedA fixedD queueA queueD
  rw [←byWidth p eps K hp,←byWidth p eps K hp]
  unfold stretch
  constructor <;> ring

theorem identities (he : 0<eps) (hk : BosBounds.GainBudget eps K) (m : ℕ) :
    fixedA p G eps K = (C (readRows G m)).1 + B^(len G m)*queueA p G eps K ∧
    fixedD p G eps K = (C (readRows G m)).2 + B^(len G m)*(1/4)^m*queueD p G eps K := by
  obtain ⟨_,hβ⟩ := gains he hk
  have hB : B^(G+5) < 1 := pow_lt_one₀ hβ.1 (by linarith [hβ.2]) (by omega)
  have hA : (1-B^(G+5))*queueA p G eps K = (C trip).1 := by
    have h : 0<1-B^(G+5) := by linarith
    unfold queueA;field_simp
  have hD : (1-B^(G+5)/4)*queueD p G eps K = (C trip).2 := by
    have h : 0<1-B^(G+5)/4 := by linarith
    unfold queueD;exact mul_div_cancel₀ _ h.ne'
  induction m with
  | zero => simp [fixedA,fixedD]
  | succ m ih =>
    have l : (readRows G m).length = len G m := readRows_length G m
    have u : len G (m+1) = len G m+(G+5) := by unfold len;ring
    rw [ih.1,ih.2,later,addRows,grow,scaled,l,u,pow_add B,pow_succ (1/4:ℚ)]
    rw [←hA,←hD]
    constructor <;> ring

theorem queue (hp : 0<p) (he : 0<eps) (hk : BosBounds.GainBudget eps K) :
    queueA p G eps K ∈ Set.Icc 0 (2/(p:ℚ)) ∧ queueD p G eps K ∈ Set.Icc 0 (3/(p:ℚ)) := by
  obtain ⟨hb,hβ⟩ := gains he hk
  have hB : B^(G+5) < 1 := pow_lt_one₀ hβ.1 (by linarith [hβ.2]) (by omega)
  have hB0 := pow_nonneg hβ.1 (G+5)
  have ha := alpha_envelope p eps K hp hb hβ trip
  rw [SeedNorm.rows_length] at ha
  have hd := gamma_le p hb.1 hβ.1 trip (offsets G 1)
  have h0 := gamma_nonnegative p eps K hb.1 hβ.1 trip (rows_nonnegative G 1)
  have hh : 0 < 1-B^(G+5) := by linarith
  have hh' : 0 < 1-B^(G+5)/4 := by linarith
  unfold queueA queueD
  refine ⟨⟨div_nonneg ha.1 hh.le,(div_le_iff₀ hh).mpr ha.2⟩,
    div_nonneg h0 hh'.le,(div_le_iff₀ hh').mpr ?_⟩
  apply hd.trans
  apply (mul_le_mul_of_nonneg_left ha.2 (by norm_num : (0:ℚ) ≤ 17/16)).trans
  have p0 : (0:ℚ) < p := by exact_mod_cast hp
  rw [div_mul_eq_mul_div 2,div_mul_eq_mul_div 3,←mul_div_assoc,div_le_div_iff_of_pos_right p0]
  linarith only [hB0]

theorem finite (hp : 0<p) (he : 0<eps) (hk : BosBounds.GainBudget eps K) (m : ℕ) :
    fixedA p G eps K ≤ 2/(p:ℚ) ∧
    fixedA p G eps K - (C (readRows G m)).1 ∈ Set.Icc 0 (B^(len G m)*(2/(p:ℚ))) ∧
    fixedD p G eps K - (C (readRows G m)).2 ∈ Set.Icc 0 (B^(len G m)*(3/(p:ℚ))) := by
  obtain ⟨hb,hβ⟩ := gains he hk
  obtain ⟨u,v⟩ := queue p G eps K hp he hk
  have w := pow_nonneg hβ.1 (len G m)
  have ha := (alpha_envelope p eps K hp hb hβ (readRows G m)).2
  rw [show (readRows G m).length=len G m from readRows_length G m] at ha
  have hu := mul_le_mul_of_nonneg_left u.2 w
  have hv := mul_le_mul_of_nonneg_left v.2 w
  obtain ⟨i,j⟩ := identities p G eps K he hk m
  rw [i,j,add_sub_cancel_left,add_sub_cancel_left]
  refine ⟨by linarith,⟨mul_nonneg w u.1,hu⟩,
    mul_nonneg (mul_nonneg w (by positivity)) v.1,?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right w
    (pow_le_one₀ (by norm_num) (by norm_num))) v.1).trans hv

end Coconut.StaticScale

-- Relaxation.lean  SHA-256 45da39dc2372208e04837c4400f14c95953af7816cba0540b3cf6e6558d37ab0

namespace Coconut.Relaxation
open DecodePrecisionSchedule PositiveQueryCalibration F4SquareProductGates
open private PositiveQueryCalibration.radicand_bounds from Coconut.PositiveQueryCalibration
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

/-- One evaluation uses an upper square and two multiplications by the
same dyadic request. The root, division and real-to-integer conversion
are absent from the instruction. -/
noncomputable def update (T : ℕ) (a h l y : ℝ) :=
  let z := squareTrace y T
  y + max 0 ((h/4 + a*(l*(l*z.f)) - z.f - z.a/2)/2)

noncomputable def orbit (T : ℕ) (a h l : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => update T a h l (orbit T a h l j)

def count (p t : ℕ) := 8*p*(localBits p t+Nat.clog 2 p+5)
noncomputable def q (p t : ℕ) (a h l : ℝ) :=
  2*(l * orbit (localBits p t) a h l (count p t))

/-- The same counter already reserved in G.5. -/
theorem count_eq (p n : ℕ) :
    count p (queryBits p n) = G5SharpLoadTime.rootTerms p n := rfl

theorem block (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    (1-x)^k * (1+k*x) ≤ 1 := by
  have h := sub_nonneg.mpr hx.2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h _)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg x)]

theorem decay {p : ℕ} (hp : 4≤p) (t : ℕ) :
    (1-1/(8*(p:ℝ)))^(count p t) ≤ precision (localBits p t) := by
  let x := 1/(8*(p:ℝ))
  have h : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (0:ℝ)<p := by linarith
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold x;positivity,
    (div_le_iff₀ (by positivity : 0<8*(p:ℝ))).mpr (by linarith)⟩
  have hv := block x hx (8*p)
  have he : ((8*p:ℕ):ℝ)*x=1 := by unfold x; push_cast;field_simp
  rw [he] at hv
  have hhalf : (1-x)^(8*p) ≤ 1/2 := by linarith
  unfold count
  rw [pow_mul]
  apply (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hx.2) _) hhalf _).trans
  rw [show precision (localBits p t) = (1/2:ℝ)^(localBits p t) by
    simp [precision, zpow_neg,one_div]]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem local_error {T : ℕ} {α H a h l y : ℝ}
    (ha : 0 ≤ a-α) (hu : a-α ≤ (1/4:ℝ)^T/8)
    (hh : 0 ≤ h-H) (hv : h-H ≤ (1/4:ℝ)^T)
    (hl : l ∈ Set.Icc (0:ℝ) (1/8)) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hd : 1-α*l^2 ∈ Set.Icc (0:ℝ) 1) :
    let z := squareTrace y T
    let r := h/4 + a*(l*(l*z.f)) - z.f - z.a/2
    let good := H/4 - (1-α*l^2)*y^2
    good - (1/4:ℝ)^T ≤ r ∧ r ≤ good := by
  intro z r good
  obtain ⟨u,_,_,f,g,lo,hi⟩ := squareTrace_spec y T hy.1 hy.2
  have w : l^2 * z.f ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (sq_nonneg _) f, (mul_le_of_le_one_right (sq_nonneg _) g).trans
      (pow_le_one₀ hl.1 (by linarith [hl.2]))⟩
  have e := (mul_le_of_le_one_right ha w.2).trans hu
  have d := mul_nonneg ha w.1
  have k := mul_nonneg hd.1 lo
  have j := (mul_le_of_le_one_left lo hd.2).trans hi
  unfold r good z at *
  rw [u]
  constructor <;> linarith only [e,d,k,j,hh,hv,show 0 ≤ (1/4:ℝ)^T by positivity]

theorem converge {p T : ℕ} (hp : 4≤p) {α H a h l : ℝ}
    (hα : α ∈ Set.Icc 0 (2/(p:ℝ))) (hH : H ∈ Set.Icc (1/(p:ℝ)) 2)
    (hl : l ∈ Set.Icc (0:ℝ) (1/8))
    (ha : a-α ∈ Set.Icc 0 ((1/4:ℝ)^T/8))
    (hh : h-H ∈ Set.Icc 0 ((1/4:ℝ)^T)) (j : ℕ) :
    let s := Real.sqrt (radicand α H l)
    let y := orbit T a h l j
    y ∈ Set.Icc (0:ℝ) s ∧ s-y ≤ (1-1/(8*(p:ℝ)))^j + 4*p*(1/4:ℝ)^T := by
  let D := 1-α*l^2
  let s := Real.sqrt (radicand α H l)
  let c := 1-1/(8*(p:ℝ))
  have h4 : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ)<p := by linarith
  have hc : 0≤c := by
    unfold c
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity : 0<8*(p:ℝ))];linarith
  have hh0 : 0<H := (by positivity : (0:ℝ)<1/p).trans_le hH.1
  have hd : D ∈ Set.Icc (0:ℝ) 1 := by
    have w : α ≤ 1/2 := hα.2.trans ((div_le_iff₀ hpos).mpr (by linarith))
    have v : l^2 ≤ 1 := pow_le_one₀ hl.1 (by linarith [hl.2])
    unfold D
    exact ⟨by linarith [mul_le_of_le_one_right hα.1 v],by linarith [mul_nonneg hα.1 (sq_nonneg l)]⟩
  have z := PositiveQueryCalibration.radicand_bounds hp hα hH hl
  have hs : s ∈ Set.Icc (0:ℝ) 1 := ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr z.2⟩
  have eq : D*s^2=H/4 := by
    have dp : 0<D := by
      have k : 0<H/(4*D) := z.1
      by_contra! h
      exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hh0.le (by linarith))) k
    unfold s
    rw [Real.sq_sqrt z.1.le]
    change D*(H/(4*D))=H/4
    field_simp
  have speed : 1/(8*(p:ℝ)) ≤ D*s/2 := by
    have k := mul_le_mul_of_nonneg_left (pow_two s ▸ mul_le_of_le_one_right hs.1 hs.2 : s^2 ≤ s) hd.1
    rw [show 1/(8*(p:ℝ))=(1/(p:ℝ))/8 by ring]
    apply (div_le_div_of_nonneg_right hH.1 (by norm_num : (0:ℝ)≤8)).trans
    rw [show H/8 = (H/4)/2 by ring,←eq]
    exact div_le_div_of_nonneg_right k (by norm_num)
  change orbit T a h l j ∈ Set.Icc (0:ℝ) s ∧ s-orbit T a h l j ≤ c^j + 4*p*(1/4:ℝ)^T
  induction j with
  | zero =>
    simp only [orbit,pow_zero,sub_zero]
    exact ⟨⟨le_rfl,hs.1⟩,hs.2.trans (le_add_of_nonneg_right (by positivity))⟩
  | succ j ih =>
    let y := orbit T a h l j
    let v := squareTrace y T
    let r := h/4 + a*(l*(l*v.f)) - v.f - v.a/2
    have hy : y ∈ Set.Icc (0:ℝ) s := ih.1
    have e : 0 ≤ s-y := sub_nonneg.mpr hy.2
    have hxy : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans hs.2⟩
    have b : H/4 - D*y^2 - (1/4:ℝ)^T ≤ r ∧ r ≤ H/4 - D*y^2 :=
      local_error ha.1 ha.2 hh.1 hh.2 hl hxy hd
    have fact : H/4-D*y^2=D*(s+y)*(s-y) := by rw [←eq];ring
    rw [fact] at b
    have u : D*(s+y) ≤ 2 := (mul_le_of_le_one_left (add_nonneg hs.1 hy.1) hd.2).trans
      (by linarith [hs.2,hxy.2])
    have a0 : 1/(8*(p:ℝ)) ≤ D*(s+y)/2 := speed.trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy.1) hd.1) (by norm_num))
    change y + max 0 (r/2) ∈ Set.Icc (0:ℝ) s ∧ s-(y+max 0 (r/2)) ≤ c^(j+1)+4*p*(1/4:ℝ)^T
    refine ⟨⟨add_nonneg hy.1 (le_max_left ..),?_⟩,?_⟩
    · rw [←le_sub_iff_add_le']
      apply max_le e
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm (s-y)]
      exact b.2.trans (mul_le_mul_of_nonneg_right u e)
    · calc
        _ ≤ c*(s-y)+(1/4:ℝ)^T/2 := by
          unfold c;linarith only [b.1,mul_le_mul_of_nonneg_right a0 e,le_max_right (0:ℝ) (r/2)]
        _ ≤ c*(c^j+4*p*(1/4:ℝ)^T)+(1/4:ℝ)^T/2 :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 hc) le_rfl
        _ = _ := by rw [pow_succ];unfold c;field_simp;ring

end Coconut.Relaxation

-- Qprep.lean  SHA-256 eaf566b8aaacecc03b110e97b41ccc85b854aaca87aedc7850457d55c5529774

namespace Coconut.Relaxation
open private PositiveQueryCalibration.radicand_bounds from Coconut.PositiveQueryCalibration
open StaticScale PositiveQueryCalibration DecodePrecisionSchedule G2CaptureResidual
open F4SquareProductGates ScaleProfile
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem accuracy {p t : ℕ} (hp : 4≤p) {α H a h l : ℝ}
    (hα : α ∈ Set.Icc 0 (2/(p:ℝ))) (hH : H ∈ Set.Icc (1/(p:ℝ)) 2)
    (hl : l ∈ Set.Icc (0:ℝ) (1/8))
    (ha : a-α ∈ Set.Icc 0 ((1/4:ℝ)^(localBits p t)/8))
    (hh : h-H ∈ Set.Icc 0 ((1/4:ℝ)^(localBits p t))) :
    q p t a h l ∈ Set.Icc (0:ℝ) (1/4) ∧ Magnitude p t α H l (q p t a h l) := by
  let T := localBits p t
  let s := Real.sqrt (radicand α H l)
  let y := orbit T a h l (count p t)
  obtain ⟨ok,bound⟩ := converge hp hα hH hl ha hh (count p t)
  have z := PositiveQueryCalibration.radicand_bounds hp hα hH hl
  have hs : s ≤ 1 := Real.sqrt_le_one.mpr z.2
  have hy : 0≤y := ok.1
  have le : y≤s := ok.2
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have w : (1/4:ℝ)^T ≤ precision T := by
    rw [show precision T = (1/2:ℝ)^T by simp [precision,one_div,zpow_neg]]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have e : 0 < precision T := by unfold precision; positivity
  have v : s-y ≤ precision T + 4*p*precision T := bound.trans
    (add_le_add (decay hp t) (mul_le_mul_of_nonneg_left w (by positivity)))
  change 2*(l*y) ∈ Set.Icc (0:ℝ) (1/4) ∧ 2*(l*y) ≤ 2*l*s ∧ 2*l*s-2*(l*y) ≤ 3*p*precision T
  refine ⟨⟨by have := hl.1; positivity,?_⟩,?_,?_⟩
  · linarith [mul_le_of_le_one_right hl.1 (le.trans hs),hl.2]
  · linarith [mul_le_mul_of_nonneg_left le hl.1]
  · linarith only [mul_le_mul_of_nonneg_right hl.2 (sub_nonneg.mpr le),v,
      mul_le_mul_of_nonneg_right hp' e.le,e]

theorem tail (p G t : ℕ) (eps K : ℚ) (he : 0<eps) (hk : BosBounds.GainBudget eps K) :
    (beta eps K:ℝ)^(len G (SeedCounter.rounds p t)) ≤ (1/4:ℝ)^(localBits p t)/64 := by
  obtain ⟨_,β⟩ := gains he hk
  have low : (0:ℝ) ≤ beta eps K := by exact_mod_cast β.1
  have high : (beta eps K:ℝ) ≤ 1/4 := by simpa using (Rat.cast_le (K:=ℝ)).mpr (β.2)
  have many : localBits p t + 3 ≤ len G (SeedCounter.rounds p t) := by
    unfold len localBits SeedCounter.rounds
    rw [Nat.mul_add];omega
  apply (pow_le_pow_left₀ low high _).trans
  apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/4) (by norm_num) many).trans
  rw [pow_add];exact le_of_eq (by ring)

noncomputable def sumUpper {p : ℕ} (R : ReadySlots.Layout p) (x : Vec p) (T : ℕ) :=
  ∑ i, if ReadySlots.Shadow R i then (squareTrace |x i| T).f else 0

theorem sum_error {p : ℕ} (R : ReadySlots.Layout p) (x : Vec p) (T : ℕ)
    (valid : ∀ i, ReadySlots.Shadow R i → -1 ≤ x i ∧ x i ≤ 1) :
    sumUpper R x T - WaitNorm.saved R x ∈ Set.Icc 0 (p*((1/4:ℝ)^T/4)) := by
  unfold sumUpper WaitNorm.saved
  rw [←Finset.sum_sub_distrib]
  let a := (1/4:ℝ)^T/4
  have e (i : Fin p) :
      (if ReadySlots.Shadow R i then (squareTrace |x i| T).f else 0) -
      (if ReadySlots.Shadow R i then x i^2 else 0) ∈ Set.Icc 0 a := by
    by_cases t : ReadySlots.Shadow R i
    · rw [if_pos t,if_pos t,←sq_abs]
      have h := squareTrace_spec |x i| T (abs_nonneg _) (abs_le.mpr (valid i t))
      exact h.2.2.2.2.2
    · rw [if_neg t,if_neg t,sub_zero]
      exact ⟨le_rfl, by unfold a; positivity⟩
  refine ⟨Finset.sum_nonneg (fun i _ => (e i).1),?_⟩
  apply (Finset.sum_le_sum (fun i _ => (e i).2)).trans
  simp [a]

theorem overhead {p G t : ℕ} {eps K : ℚ} (hp : 4≤p)
    (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    {S Z : ℝ} (S0 : 0≤S) (S1 : S ≤ p)
    (sz : Z-S ∈ Set.Icc 0 (p*((1/4:ℝ)^localBits p t/4))) :
    let m := SeedCounter.rounds p t
    let a := (fixedA p G eps K:ℝ)
    let g := (fixedD p G eps K:ℝ)
    let u := (1/4:ℝ)^localBits p t
    a-alpha p G m eps K ∈ Set.Icc 0 (u/8) ∧
    (a*Z+g)-(alpha p G m eps K*S+gamma p G m eps K) ∈ Set.Icc 0 u := by
  intro m a g u
  let F := alpha p G m eps K
  let d := gamma p G m eps K
  let w := (beta eps K:ℝ)^(len G m)
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have pos : (0:ℝ)<p := by linarith
  have p0 : 0<p := by omega
  have non : 0 ≤ w := pow_nonneg (by exact_mod_cast (gains he hk).2.1) _
  have tiny : w ≤ u/64 := tail p G t eps K he hk
  obtain ⟨b,ha,hg⟩ := StaticScale.finite p G eps K p0 he hk m
  have a1 : a ≤ 2/p := by unfold a;simpa using (Rat.cast_le (K:=ℝ)).mpr (b)
  have a0 : 0 ≤ a-F := by unfold a F alpha; exact_mod_cast ha.1
  have da : a-F ≤ w*(2/p) := by unfold a F alpha w; simpa using (Rat.cast_le (K:=ℝ)).mpr (ha.2)
  have d0 : 0 ≤ g-d := by unfold g d gamma; exact_mod_cast hg.1
  have dd : g-d ≤ w*(3/p) := by unfold g d gamma w; simpa using (Rat.cast_le (K:=ℝ)).mpr (hg.2)
  have fa : 0 ≤ F := by
    unfold F alpha
    obtain ⟨hb,hβ⟩ := gains he hk
    exact_mod_cast (CaptureCoefficients.alpha_envelope p eps K p0 hb hβ _).1
  have ra : 0 ≤ a := by linarith only [fa,a0]
  have aq := da.trans (mul_le_of_le_one_right non ((div_le_iff₀ pos).mpr (by linarith)))
  have dq := dd.trans (mul_le_of_le_one_right non ((div_le_iff₀ pos).mpr (by linarith)))
  have u0 : 0≤u := by unfold u;positivity
  have v : (a-F)*S ≤ w*2 :=
    (mul_le_mul da S1 S0 (by positivity)).trans (by rw [mul_assoc, div_mul_cancel₀ _ pos.ne'])
  have r : a*(Z-S) ≤ u/2 :=
    (mul_le_mul a1 sz.2 sz.1 (by positivity)).trans (le_of_eq (by unfold u; field_simp;ring))
  change a-F ∈ Set.Icc 0 (u/8) ∧ (a*Z+g)-(F*S+d) ∈ Set.Icc 0 u
  exact ⟨⟨a0,by linarith only [u0,aq,tiny]⟩,
    by linarith only [mul_nonneg ra sz.1,mul_nonneg a0 S0,d0],
    by linarith only [v,r,dq,tiny,u0]⟩

noncomputable def magnitude {p : ℕ} (R : ReadySlots.Layout p) (x : Vec p) (G t : ℕ)
    (eps K : ℚ) (l : ℝ) :=
  let a := (fixedA p G eps K:ℝ)
  let h := a*(4 + sumUpper R x (localBits p t)) + (fixedD p G eps K:ℝ)
  q p t a h l

/-- No entry claim on the new qprep is needed. Shadow inputs alone
suffice. R.room implies the energy bound even for nonsparse layouts. -/
theorem energy {p : ℕ} (R : ReadySlots.Layout p) (x : Vec p)
    (valid : ∀ i, ReadySlots.Shadow R i → -1 ≤ x i ∧ x i ≤ 1) :
    0 ≤ WaitNorm.saved R x ∧ WaitNorm.saved R x + 6 ≤ (p:ℝ) := by
  let I := Finset.univ.filter (ReadySlots.Shadow R)
  have sub : I ⊆ Finset.univ.image (ReadySlots.persistent R) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have low := h.2
    exact Finset.mem_image.mpr ⟨⟨i.val,by have := (ReadySlots.bounds R).2.2.2.2;omega⟩,Finset.mem_univ _,rfl⟩
  have card : I.card ≤ ReadySlots.width R :=
    (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp [ReadySlots.Index]))
  have room : ReadySlots.width R ≤ p-ReadySlots.width R := R.room
  have large : 6 ≤ ReadySlots.width R := by have := (ReadySlots.bounds R).2.2.2.2;omega
  have small : (I.card:ℝ)+6 ≤ (p:ℝ) := by exact_mod_cast (show I.card+6 ≤ p by omega)
  have upper : WaitNorm.saved R x ≤ I.card := by
    unfold WaitNorm.saved
    rw [←Finset.sum_filter]
    calc
      _ ≤ ∑ _i ∈ I, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨l,u⟩ := valid i (Finset.mem_filter.mp hi).2
        nlinarith
      _ = _ := by simp
  exact ⟨Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity),by linarith⟩

theorem delivers_box {p : ℕ} (R : ReadySlots.Layout p) (x : Vec p) (G t : ℕ)
    (eps K : ℚ) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (valid : ∀ i, ReadySlots.Shadow R i → -1 ≤ x i ∧ x i ≤ 1)
    {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) (1/8)) :
    let m := SeedCounter.rounds p t
    let u := magnitude R x G t eps K l
    (u ∈ Set.Icc (0:ℝ) (1/4) ∧
    Magnitude p t (alpha p G m eps K) (H R x G m eps K) l u) ∧
    ∀ j, orbit (localBits p t) (fixedA p G eps K)
      ((fixedA p G eps K:ℝ)*(4+sumUpper R x (localBits p t))+(fixedD p G eps K:ℝ)) l j ∈
      Set.Icc (0:ℝ) 1 := by
  intro m u
  obtain ⟨s,z⟩ := energy R x valid
  have p4 : 4 ≤ p := by exact_mod_cast (by linarith : (4:ℝ) ≤ p)
  have p0 : 0 < p := by omega
  have p' : (0:ℝ)<p := by positivity
  obtain ⟨hb,hβ⟩ := gains he hk
  have a := CaptureCoefficients.alpha_range p eps K p0 hb hβ (CaptureScale.readRows G m)
    (by simp [CaptureScale.readRows])
  have al : 1/(p:ℝ) ≤ alpha p G m eps K := by unfold alpha;simpa using (Rat.cast_le (K:=ℝ)).mpr (a.1)
  have atp : alpha p G m eps K ≤ 2/(p:ℝ) := by unfold alpha;simpa using (Rat.cast_le (K:=ℝ)).mpr (a.2)
  have an : 0 ≤ alpha p G m eps K := (by positivity : (0:ℝ) ≤ 1/p).trans al
  have dg : 0 ≤ gamma p G m eps K := by
    unfold gamma
    exact_mod_cast CaptureCoefficients.gamma_nonnegative p eps K hb.1 hβ.1 _
      (CaptureCoefficients.read_rows_nonnegative G m)
  have top : gamma p G m eps K ≤ 17/16*alpha p G m eps K := by
    unfold gamma alpha
    simpa using (Rat.cast_le (K:=ℝ)).mpr (gamma_le p hb.1 hβ.1 _ (offsets_read G m))
  have b : H R x G m eps K ∈ Set.Icc (1/(p:ℝ)) 2 := by
    unfold H
    constructor
    · linarith only [al,dg,an,mul_nonneg an s]
    · linarith only [top,an,mul_le_mul_of_nonneg_left z an,(le_div_iff₀ p').mp atp]
  have est := sum_error R x (localBits p t) valid
  have ed : 4+sumUpper R x (localBits p t)-(4+WaitNorm.saved R x) ∈
      Set.Icc 0 (p*((1/4:ℝ)^localBits p t/4)) := by rw [add_sub_add_left_eq_sub];exact est
  have v := overhead (G:=G) p4 he hk (by linarith : 0≤4+WaitNorm.saved R x) (by linarith) ed
  refine ⟨accuracy p4 ⟨an,atp⟩ b hl v.1 v.2,fun j => ?_⟩
  have cv := (converge p4 ⟨an,atp⟩ b hl v.1 v.2 j).1
  have z' := PositiveQueryCalibration.radicand_bounds p4 ⟨an,atp⟩ b hl
  exact ⟨cv.1,cv.2.trans (Real.sqrt_le_one.mpr z'.2)⟩

theorem delivers {p : ℕ} (R : ReadySlots.Layout p) (x : Vec p) (G t : ℕ)
    (eps K : ℚ) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (valid : ∀ i, ReadySlots.Shadow R i → -1 ≤ x i ∧ x i ≤ 1)
    {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) (1/8)) :
    let m := SeedCounter.rounds p t
    let u := magnitude R x G t eps K l
    u ∈ Set.Icc (0:ℝ) (1/4) ∧
    Magnitude p t (alpha p G m eps K) (H R x G m eps K) l u :=
  (delivers_box R x G t eps K he hk valid hl).1

end Coconut.Relaxation

-- StackLoop.lean  SHA-256 fa8212fce51f5c63af3c792b844d379c099d6e76f335498f86c48eeac81ae4d4

namespace Coconut.Relaxation.StackLoop
open SeedCounter (code)
open F4EncodedPopGate (encode reference bitValue)
open F4SquareProductGates
open PositiveQueryCalibration DecodePrecisionSchedule
set_option maxHeartbeats 1000000
set_option maxRecDepth 9500
noncomputable section

/-- All fields are scalar slots. The shared slots hold the *encoded*
unary precision, dyadic word and computed saved-energy charge. -/
structure Bank where
  timer : ℝ
  word : ℝ
  charge : ℝ

inductive Return
  | first (pending y : ℝ) (z : SquareState)
  | second (pending y : ℝ) (z : SquareState)
  | finish

inductive State
  | next (pending y : ℝ)
  | square (pending y counter : ℝ) (z : SquareState)
  | read (dest : Return) (operand rest acc : ℝ)
  | halt (answer : ℝ)

def back (a : ℚ) (b : Bank) (u : ℝ) : Return → State
  | .first i y z => .read (.second i y z) u b.word 0
  | .second i y z => .next i (y + max 0 ((b.charge/4 + a*u - z.f - z.a/2)/2))
  | .finish => .halt (2*u)

/-- A single finite instruction table independent of all loop lengths.
The only tests on data are the already separated binary pop tags.
There is no comparison with a root or with a threshold of the analogue input. -/
def step (a : ℚ) (b : Bank) : State → State
  | .next i y => if SeedCounter.nonempty i = 1 then
      .square (10*i-1) y b.timer (squareInit y)
    else .read .finish y b.word 0
  | .square i y k z => if SeedCounter.nonempty k = 1 then
      .square i y (10*k-1) (squareStep z)
    else .read (.first i y z) z.f b.word 0
  | .read dest operand rest acc =>
    let x := F4EncodedPopGate.run rest operand acc
    if x.active = 1 then .read dest operand x.stack x.accum else back a b acc dest
  | .halt y => .halt y

def value (ds : List Bool) := reference 1 ds 0
def cost (T d : ℕ) := T+2*d+4
def ticks (T d M : ℕ) := M*cost T d + (d+2)

theorem linear (ds : List Bool) (x r : ℝ) :
    reference x ds (x*r) = x * reference 1 ds r := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    rw [reference,reference]
    rw [show (x*r+bitValue d x)/2 = x*((r+bitValue d 1)/2) by
      cases d <;> simp only [bitValue,Bool.false_eq_true,if_false,if_true] <;> ring]
    exact ih _

variable (a : ℚ) (b : Bank)
local notation "go" => step a b

theorem readAll (dest : Return) (ds : List Bool) (x y : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    go^[ds.length+1] (.read dest x (encode ds) y) = back a b (reference x ds y) dest := by
  induction ds generalizing y with
  | nil =>
    rw [List.length_nil,Function.iterate_one,step,F4EncodedPopGate.run_empty hx.2 hy.2]
    simp [reference]
  | cons d ds ih =>
    have hb : bitValue d x ∈ Set.Icc (0:ℝ) 1 := by
      cases d <;> simp [bitValue,hx]
    have h : (y+bitValue d x)/2 ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by linarith [hy.1,hb.1],by linarith [hy.2,hb.2]⟩
    rw [List.length_cons,Function.iterate_succ_apply,step,F4EncodedPopGate.run_cons d ds hx hy.1]
    simpa only [ite_true,bitValue,reference] using ih _ h

theorem readWord (dest : Return) (ds : List Bool) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (word : b.word = encode ds) :
    go^[ds.length+1] (.read dest x b.word 0) = back a b (value ds*x) dest := by
  rw [word,readAll a b dest ds x 0 hx ⟨le_rfl,zero_le_one⟩,mul_comm (value ds)]
  simpa [value] using congrArg (fun t => back a b t dest) (linear ds x 0)

theorem squares (i y : ℝ) (k j : ℕ) :
    go^[k+1] (.square i y (code k) (squareTrace y j)) =
      .read (.first i y (squareTrace y (j+k))) (squareTrace y (j+k)).f b.word 0 := by
  induction k generalizing j with
  | zero => simp [step,SeedCounter.nonempty_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply,step,SeedCounter.nonempty_succ,if_pos rfl,SeedCounter.pop]
    rw [show j+(k+1)=j+1+k by omega]
    exact ih (j+1)

theorem one (T i : ℕ) (ds : List Bool) (y : ℝ)
    (timer : b.timer = code T) (word : b.word = encode ds)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hl : value ds ∈ Set.Icc (0:ℝ) (1/8)) :
    go^[cost T ds.length] (.next (code (i+1)) y) =
      .next (code i) (update T a b.charge (value ds) y) := by
  have f := squareTrace_spec y T hy.1 hy.2
  have hz : (squareTrace y T).f ∈ Set.Icc (0:ℝ) 1 := ⟨f.2.2.2.1,f.2.2.2.2.1⟩
  have hx : value ds * (squareTrace y T).f ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hl.1 hz.1,(mul_le_of_le_one_right hl.1 hz.2).trans (by linarith [hl.2])⟩
  have sq := squares a b (code i) y T 0
  rw [Nat.zero_add,squareTrace] at sq
  rw [show cost T ds.length = ((ds.length+1)+(ds.length+1)+(T+1))+1 by unfold cost;omega,
    Function.iterate_succ_apply, step,SeedCounter.nonempty_succ,if_pos rfl,SeedCounter.pop,
    Function.iterate_add_apply,timer,sq,Function.iterate_add_apply,readWord a b _ ds _ hz word,
    back,readWord a b _ ds _ hx word]
  rfl

theorem loop (T i j : ℕ) (ds : List Bool)
    (timer : b.timer = code T) (word : b.word = encode ds)
    (hl : value ds ∈ Set.Icc (0:ℝ) (1/8))
    (box : ∀ k, orbit T a b.charge (value ds) k ∈ Set.Icc (0:ℝ) 1) :
    go^[i*cost T ds.length] (.next (code i) (orbit T a b.charge (value ds) j)) =
      .next (code 0) (orbit T a b.charge (value ds) (j+i)) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,Function.iterate_add_apply,one a b T i ds _ timer word (box j) hl,
      show j+(i+1)=j+1+i by omega]
    exact ih (j+1)

theorem output (T M : ℕ) (ds : List Bool)
    (timer : b.timer = code T) (word : b.word = encode ds)
    (hl : value ds ∈ Set.Icc (0:ℝ) (1/8))
    (box : ∀ k, orbit T a b.charge (value ds) k ∈ Set.Icc (0:ℝ) 1) :
    go^[ticks T ds.length M] (.next (code M) 0) =
      .halt (2*(value ds * orbit T a b.charge (value ds) M)) := by
  have l := loop a b T M 0 ds timer word hl box
  rw [Nat.zero_add,orbit] at l
  rw [ticks,Nat.add_comm,Function.iterate_add_apply,l,Function.iterate_succ_apply,
    step,SeedCounter.code_zero,SeedCounter.nonempty_zero,if_neg zero_ne_one,
    readWord a b _ ds _ (box M) word]
  rfl

end
end Coconut.Relaxation.StackLoop

-- StackStart.lean  SHA-256 ce9cf49c76351edc2628f5e097b6275777c40d4e0e573d0d59c4362fdd5c6910

namespace Coconut.Relaxation.StackStart
open StackLoop StaticScale G2CaptureResidual PositiveQueryCalibration
open SeedCounter (code nonempty)
open F4SquareProductGates
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
noncomputable section

/-- A single scan of the unary precision makes both timers and seed.
The initial records have O(log p) digits, even for the outer loop. -/
structure Work where
  left : ℝ
  inner : ℝ
  outer : ℝ
  seed : ℝ

def push (x : ℝ) := (x+1)/10
theorem push_code (n : ℕ) : push (code n) = code (n+1) := by
  unfold push
  linarith [SeedCounter.pop n]

def work (p i j : ℕ) : Work :=
  ⟨code i, code (localBits p j), code (localBits p j + Nat.clog 2 p + 5),
    WaitClock.seed (SeedCounter.rounds p j)⟩

def inject (p : ℕ) (tape : ℝ) : Work :=
  {work p 0 0 with left := tape}

def tick (w : Work) : Work :=
  if nonempty w.left = 1 then ⟨10*w.left-1,push w.inner,push w.outer,w.seed/2⟩ else w

theorem tick_work (p i j : ℕ) : tick (work p (i+1) j) = work p i (j+1) := by
  have eq : localBits p (j+1) = localBits p j + 1 := by unfold localBits;omega
  have eq' : SeedCounter.rounds p (j+1) = SeedCounter.rounds p j + 1 := by
    unfold SeedCounter.rounds;omega
  simp only [tick,work,SeedCounter.nonempty_succ,if_pos,SeedCounter.pop,push_code,
    eq,eq',WaitClock.seed_succ,show localBits p j+1+Nat.clog 2 p+5 =
      localBits p j+Nat.clog 2 p+5+1 by omega]

theorem init (p i j : ℕ) : tick^[i] (work p i j) = work p 0 (j+i) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply,tick_work,ih,show j+1+i=j+(i+1) by omega]

/-- While running the fixed number 8p, keep its index in [0,1].
No weight encodes a unary word of length p. -/
structure Mult where
  times : ℝ
  left : ℝ
  out : ℝ

def frac (N i : ℕ) := (i:ℝ) / (N:ℝ)

def mult (N : ℕ) (base : ℝ) (w : Mult) : Mult :=
  if clip (N*w.times) = 1 then
    if nonempty w.left = 1 then ⟨w.times,10*w.left-1,push w.out⟩
    else ⟨w.times-1/N,base,w.out⟩
  else w

theorem plus (N i : ℕ) (pos : 0<N) :
    clip (N*frac N (i+1)) = 1 ∧ frac N (i+1) - 1/N = frac N i := by
  have pn : (0:ℝ)<N := by positivity
  unfold frac
  have z : (N:ℝ)*((↑(i+1):ℝ)/N) = (i:ℝ)+1 := by push_cast;field_simp
  rw [z]
  constructor
  · unfold clip
    rw [relu_of_nonneg (by positivity),relu_of_nonneg (by linarith)]
    ring
  · push_cast;ring

theorem times (N i k u v : ℕ) (pos : 0<N) :
    (mult N (code k))^[u+1] ⟨frac N (i+1),code u,code v⟩ =
      ⟨frac N i,code k,code (v+u)⟩ := by
  induction u generalizing v with
  | zero =>
    rw [Function.iterate_one,mult]
    simp only [(plus N i pos).1,if_pos,SeedCounter.code_zero,SeedCounter.nonempty_zero,
      if_neg zero_ne_one,(plus N i pos).2,Nat.add_zero]
  | succ u ih =>
    rw [Function.iterate_succ_apply]
    simp only [mult,(plus N i pos).1,if_pos,SeedCounter.nonempty_succ,
      SeedCounter.pop,push_code,show v+(u+1)=v+1+u by omega] at *
    exact ih (v+1)

theorem fill (N i k v : ℕ) (pos : 0<N) :
    (mult N (code k))^[i*(k+1)] ⟨frac N i,code k,code v⟩ =
      ⟨frac N 0,code k,code (v+i*k)⟩ := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,Function.iterate_add_apply,times N i k k v pos,ih,Nat.succ_mul,
      show v+k+i*k=v+(i*k+k) by omega]

/-- One parallel shadow pass. Components outside the shadow bank have no
effect on the sum and need no storage. For Shape.forStates there are 96. -/
structure Scan (p : ℕ) where
  left : ℝ
  reg : Fin p → SquareState

def scan {p : ℕ} (z : Scan p) : Scan p :=
  if nonempty z.left = 1 then ⟨10*z.left-1,fun i => squareStep (z.reg i)⟩ else z

noncomputable def collect {p : ℕ} (R : ReadySlots.Layout p) (z : Scan p) : ℝ :=
  ∑ i, if ReadySlots.Shadow R i then (z.reg i).f else 0

def chart {p : ℕ} (x : Vec p) (k j : ℕ) : Scan p :=
  ⟨code k,fun i => squareTrace |x i| j⟩

theorem pass {p : ℕ} (x : Vec p) (k j : ℕ) :
    scan^[k] (chart x k j) = chart x 0 (j+k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have e : scan (chart x (k+1) j) = chart x k (j+1) := by
      simp only [scan,chart,SeedCounter.nonempty_succ,if_pos,SeedCounter.pop,squareTrace]
    rw [Function.iterate_succ_apply,e,ih,show j+1+k=j+(k+1) by omega]

def bank {p : ℕ} (R : ReadySlots.Layout p) (G : ℕ) (eps K : ℚ)
    (w : Work) (word : ℝ) (z : Scan p) : Bank :=
  ⟨w.inner,word,(fixedA p G eps K:ℝ)*(4+collect R z)+(fixedD p G eps K:ℝ)⟩

def stages (p t : ℕ) := 8*p*((localBits p t + Nat.clog 2 p + 5)+1)

theorem counters (p t : ℕ) (hp : 0<p) :
    let w := tick^[t] (inject p (code t))
    let v := (mult (8*p) w.outer)^[stages p t] ⟨1,w.outer,0⟩
    w.inner = code (localBits p t) ∧ w.seed = WaitClock.seed (SeedCounter.rounds p t) ∧
    v.out = code (count p t) := by
  have h : tick^[t] (inject p (code t)) = work p 0 t := by
    simpa only [Nat.zero_add] using! init p t 0
  rw [h]
  refine ⟨rfl,rfl,?_⟩
  have pos : 0<8*p := by omega
  have one : frac (8*p) (8*p) = 1 := div_self (by exact_mod_cast pos.ne')
  have z := fill (8*p) (8*p) (localBits p t + Nat.clog 2 p + 5) 0 pos
  rw [one,SeedCounter.code_zero,Nat.zero_add] at z
  exact congrArg Mult.out z

end
end Coconut.Relaxation.StackStart

-- StackMachine.lean  SHA-256 147c46af8898cb0a0e1f09fadfec2432f59c71725edd67c13a3ed17c0c049147

namespace Coconut.Relaxation.StackStart
open StackLoop StaticScale G2CaptureResidual PositiveQueryCalibration
open SeedCounter (code nonempty)
open F4SquareProductGates
set_option maxHeartbeats 1350000
set_option maxRecDepth 10000
noncomputable section

inductive PC (p : ℕ)
 | init (w : Work)
 | copy (w : Work) (v : Mult)
 | norm (w : Work) (rem : ℝ) (s : Scan p)
 | root (seed : ℝ) (b : Bank) (z : State)

variable {p : ℕ} (R : ReadySlots.Layout p) (G : ℕ) (eps K : ℚ) (x : Vec p) (word : ℝ)

/-- One instruction table. x and word are read-only fields, unchanged
throughout this call. Natural run-length witnesses do not occur here. -/
def pulse : PC p → PC p
  | .init w => if nonempty w.left = 1 then .init (tick w)
    else .copy w ⟨1,w.outer,0⟩
  | .copy w v => if clip (↑(8*p)*v.times) = 1 then .copy w (mult (8*p) w.outer v)
    else .norm w v.out ⟨w.inner,fun i => squareInit |x i|⟩
  | .norm w rem s => if nonempty s.left = 1 then .norm w rem (scan s)
    else .root w.seed (bank R G eps K w word s) (.next rem 0)
  | .root seed b z => .root seed b (step (fixedA p G eps K) b z)

local notation "go" => pulse R G eps K x word

theorem clock_run (i j : ℕ) :
    go^[i] (.init (work p i j)) = .init (work p 0 (j+i)) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    have h : nonempty (work p (i+1) j).left = 1 := SeedCounter.nonempty_succ i
    rw [Function.iterate_succ_apply,pulse,if_pos h,tick_work,ih,show j+1+i=j+(i+1) by omega]

theorem one_run (w : Work) (i k u v : ℕ) (pos : 0<8*p) (eq : w.outer = code k) :
    go^[u+1] (.copy w ⟨frac (8*p) (i+1),code u,code v⟩) =
      .copy w ⟨frac (8*p) i,code k,code (v+u)⟩ := by
  have e := plus (8*p) i pos
  induction u generalizing v with
  | zero =>
    rw [Function.iterate_one,pulse]
    simp only [mult,e.1,if_pos,SeedCounter.code_zero,SeedCounter.nonempty_zero,
      if_neg zero_ne_one,e.2,Nat.add_zero,eq]
  | succ u ih =>
    rw [Function.iterate_succ_apply,pulse]
    simp only [mult,e.1,if_pos,SeedCounter.nonempty_succ,
      SeedCounter.pop,push_code,show v+(u+1)=v+1+u by omega]
    exact ih (v+1)

theorem many_run (w : Work) (i k v : ℕ) (pos : 0<8*p) (eq : w.outer = code k) :
    go^[i*(k+1)] (.copy w ⟨frac (8*p) i,code k,code v⟩) =
      .copy w ⟨frac (8*p) 0,code k,code (v+i*k)⟩ := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,Function.iterate_add_apply,one_run R G eps K x word w i k k v pos eq,
      ih,Nat.succ_mul i k,show v+k+i*k=v+(i*k+k) by omega]

theorem norm_run (w : Work) (rem : ℝ) (k j : ℕ) :
    go^[k] (.norm w rem (chart x k j)) = .norm w rem (chart x 0 (j+k)) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have e : scan (chart x (k+1) j) = chart x k (j+1) := by
      simp only [scan,chart,SeedCounter.nonempty_succ,if_pos,SeedCounter.pop,squareTrace]
    have h : nonempty (chart x (k+1) j).left = 1 := SeedCounter.nonempty_succ k
    rw [Function.iterate_succ_apply,pulse,if_pos h,e,ih,show j+1+k=j+(k+1) by omega]

theorem roots (s : ℝ) (b : Bank) (z : State) (i : ℕ) :
    go^[i] (.root s b z) = .root s b ((step (fixedA p G eps K) b)^[i] z) := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply,pulse,ih,Function.iterate_succ_apply]

def startTicks (p t : ℕ) := ((localBits p t+1)+(stages p t+1))+(t+1)

def build (t : ℕ) := bank R G eps K (work p 0 t) word (chart x 0 (localBits p t))

theorem begin_run (t : ℕ) (hp : 0<p) :
    go^[startTicks p t] (.init (inject p (code t))) =
      .root (WaitClock.seed (SeedCounter.rounds p t)) (build R G eps K x word t) (.next (code (count p t)) 0) := by
  let w := work p 0 t
  let k := localBits p t + Nat.clog 2 p + 5
  let m := count p t
  let z := chart x (localBits p t) 0
  have pos : 0 < 8*p := by omega
  have one : frac (8*p) (8*p) = 1 := div_self (by exact_mod_cast pos.ne')
  have a : go^[t+1] (.init (inject p (code t))) = .copy w ⟨1,code k,0⟩ := by
    change go^[t+1] (.init (work p t 0)) = _
    rw [Function.iterate_succ_apply',clock_run,Nat.zero_add,pulse,
      if_neg (show nonempty (work p 0 t).left ≠ 1 by exact SeedCounter.nonempty_zero.trans_ne zero_ne_one)]
    rfl
  have b : go^[stages p t+1] (.copy w ⟨1,code k,0⟩) = .norm w (code m) z := by
    have r := many_run R G eps K x word w (8*p) k 0 pos rfl
    rw [one,SeedCounter.code_zero,Nat.zero_add] at r
    have c : clip (↑(8*p:ℕ)*frac (8*p) 0) ≠ 1 := by norm_num [frac,clip,relu]
    unfold stages
    rw [Function.iterate_succ_apply',r,pulse]
    simp only [if_neg c]
    rfl
  have n := norm_run R G eps K x word w (code m) (localBits p t) 0
  rw [Nat.zero_add] at n
  have endTag : nonempty (chart x 0 (localBits p t)).left ≠ 1 :=
    SeedCounter.nonempty_zero.trans_ne zero_ne_one
  rw [startTicks,Function.iterate_add_apply,a,Function.iterate_add_apply,b,
    Function.iterate_succ_apply',show z = chart x (localBits p t) 0 from rfl,n,pulse,if_neg endTag]
  rfl

def chargeTicks (p t d : ℕ) :=
  ticks (localBits p t) d (count p t) + startTicks p t

/-- Postcondition for the actual iterate, with a witness for the register
file that is returned by the program, and the two fields for READY. -/
theorem launch (t : ℕ) (ds : List Bool)
    (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (valid : ∀ i, ReadySlots.Shadow R i → -1 ≤ x i ∧ x i ≤ 1)
    (hl : value ds ∈ Set.Icc (0:ℝ) (1/8)) :
    let m := SeedCounter.rounds p t
    ∃ b q, (pulse R G eps K x (F4EncodedPopGate.encode ds))^[chargeTicks p t ds.length]
      (.init (inject p (code t))) = .root (WaitClock.seed m) b (.halt q) ∧
      q ∈ Set.Icc (0:ℝ) (1/4) ∧
      Magnitude p t (alpha p G m eps K) (H R x G m eps K) (value ds) q := by
  intro m
  let w := F4EncodedPopGate.encode ds
  let b := build R G eps K x w t
  have h := delivers_box R x G t eps K he hk valid hl
  have hp : 0<p := by have := R.base.base.room;omega
  refine ⟨b,magnitude R x G t eps K (value ds),?_,h.1⟩
  rw [chargeTicks,Function.iterate_add_apply,begin_run R G eps K x _ t hp,roots,
    output (fixedA p G eps K) b _ _ ds rfl rfl hl h.2]
  rfl

end
end Coconut.Relaxation.StackStart

-- StackCommit.lean  SHA-256 ef9d90aaf250465d591339715368d021c21901b117c7dab09f36b5ae2c875895

namespace Coconut.Relaxation.StackStart
open StackLoop StaticScale G2CaptureResidual PositiveQueryCalibration
open ReadySlots SampleSlots FiniteCircuit
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

variable {p : ℕ} (R : ReadySlots.Layout p) (a b : Fin p)

/-- One rational linear group uses the two return slots and the unchanged
shadow. No dependence on t, n, or the value of any input data. -/
noncomputable def store : Groups.Group p 2 where
  A i :=
    if i.val=0 ∨ i.val=6 ∨ i.val=(ready R).val then basis (reg R.base 0)
    else if Shadow R i then basis i
    else if i.val=(qprep R).val then basis a
    else if i.val=(seedprep R).val then basis b else 0
  C := 0
  D := 0

noncomputable def resetGroup : Groups.Group p 2 := ⟨ReadyReset.matrix R,0,0⟩

def saveOut (z : Vec p) := Groups.eval (store R a b) z

theorem store_eval (z : Vec p) (i : Fin p) :
    saveOut R a b z i =
      if i.val=0 ∨ i.val=6 ∨ i.val=(ready R).val then z (reg R.base 0)
      else if Shadow R i then z i
      else if i.val=(qprep R).val then z a
      else if i.val=(seedprep R).val then z b else 0 := by
  change dot ((store R a b).A i) z + dot 0 _ = _
  simp only [dot_zero,add_zero,store]
  split_ifs <;> simp

theorem both (z : Vec p) :
    Groups.run [store R a b,resetGroup R] z = ReadyReset.reset R (saveOut R a b z) := by
  rw [←ReadyReset.matrix_eval]
  funext i
  change dot (ReadyReset.matrix R i) (saveOut R a b z) + dot 0 _ = _
  simp only [dot_zero,add_zero]
  rfl

theorem transfer {G t : ℕ} {l y : ℝ} {u v : ℚ}
    (z x : Vec p) (unit : z (reg R.base 0)=1)
    (qa : z a=y) (sb : z b=WaitClock.seed (SeedCounter.rounds p t))
    (saved : ∀ i, Shadow R i → z i=x i)
    (valid : ∀ i, Shadow R i → -1 ≤ x i ∧ x i ≤ 1)
    (bound : y ∈ Set.Icc (0:ℝ) (1/4))
    (mag : Magnitude p t (alpha p G (SeedCounter.rounds p t) u v)
      (H R x G (SeedCounter.rounds p t) u v) l y) :
    let m := SeedCounter.rounds p t
    let r := saveOut R a b z
    ReadyNetwork.Prepared R m r ∧
    Magnitude p t (alpha p G m u v) (H R r G m u v) l (r (qprep R)) ∧
    Groups.run [store R a b,resetGroup R] z = ReadyReset.reset R r := by
  intro m r
  have hc : 24≤(ready R).val ∧ (ready R).val<NoPELayout.digitalStart R.base.base :=
    control_range R _
  have hd := (bounds R).2.2
  have hq : (qprep R).val = NoPELayout.analogStart R.base.base+26 := rfl
  have hs : (seedprep R).val = NoPELayout.analogStart R.base.base+27 := rfl
  have low (i : Fin p) (hi : i.val ≤ 16) :
      r i = if i.val=0 ∨ i.val=6 then (1:ℝ) else 0 := by
    rw [show r=saveOut R a b z from rfl,store_eval,unit]
    have outside : ¬Shadow R i := by unfold Shadow; omega
    simp [outside,show i.val ≠ (ready R).val by omega,
      show i.val ≠ (qprep R).val by omega,show i.val ≠ (seedprep R).val by omega]
  have hr (j : Fin 17) : r (reg R.base j) = if j.val=0 ∨ j.val=6 then 1 else 0 :=
    low _ (show j.val≤16 by omega)
  have sh (i : Fin p) (h : Shadow R i) : r i = x i := by
    have h' := h
    unfold Shadow at h'
    rw [show r=saveOut R a b z from rfl,store_eval,if_neg (by omega),if_pos h,saved i h]
  have hsa : WaitNorm.saved R r = WaitNorm.saved R x := by
    unfold WaitNorm.saved
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rw [sh i h]
    · rfl
  have qr : r (qprep R) = y := by
    rw [show r=saveOut R a b z from rfl,store_eval,if_neg (by omega),
      if_neg (by unfold Shadow;omega),if_pos rfl,qa]
  have seed : r (seedprep R) = WaitClock.seed m := by
    rw [show r=saveOut R a b z from rfl,store_eval,if_neg (by omega),
      if_neg (by unfold Shadow;omega),if_neg (by omega),if_pos rfl,sb]
  refine ⟨⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,seed,?_⟩,?_,both R a b z⟩
  · intro i h
    rw [low i (by omega),if_neg (by omega)]
  · change r (reg R.base 6) = r (reg R.base 0)
    simp (config := {decide:=true}) [hr]
  · simp (config := {decide:=true}) [hr]
  · rw [show r=saveOut R a b z from rfl,store_eval,if_pos (Or.inr (Or.inr rfl)),unit]
  · simp (config := {decide:=true}) [hr]
  · simp (config := {decide:=true}) [hr]
  · simp (config := {decide:=true}) [hr]
  · rw [qr];exact bound
  · intro i hi
    rw [sh i hi]
    exact valid i hi
  · rw [qr,H,hsa]
    exact mag

/-- Two ports suffice for correctness of the commit. The relation to a
physical caller is a data-movement requirement, not a query oracle. -/
theorem prepared_output (G t : ℕ) (eps K : ℚ) (x : Vec p) (ds : List Bool)
    (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (valid : ∀ i, Shadow R i → -1 ≤ x i ∧ x i ≤ 1)
    (hl : value ds ∈ Set.Icc (0:ℝ) (1/8)) :
    let m := SeedCounter.rounds p t
    ∃ B y s, (pulse R G eps K x (F4EncodedPopGate.encode ds))^[chargeTicks p t ds.length]
      (.init (inject p (SeedCounter.code t))) = .root s B (.halt y) ∧
      ∀ z : Vec p, z (reg R.base 0)=1 → z a=y → z b=s → (∀ i, Shadow R i → z i=x i) →
        let r := saveOut R a b z
        ReadyNetwork.Prepared R m r ∧
        Magnitude p t (alpha p G m eps K) (H R r G m eps K) (value ds) (r (qprep R)) ∧
        Groups.run [store R a b,resetGroup R] z = ReadyReset.reset R r := by
  intro m
  obtain ⟨B,y,h,hb,hm⟩ := launch R G eps K x t ds he hk valid hl
  exact ⟨B,y,_,h,fun z hz ha hs hh => transfer R a b z x hz ha hs hh valid hb hm⟩

end
end Coconut.Relaxation.StackStart

-- StackReceipt.lean  SHA-256 36ab63b5744c44aaf7f30031250a9997669026bc114c80c86019eb22ff395c83

namespace Coconut.Relaxation.StackStart
open StackLoop StaticScale G2CaptureResidual PositiveQueryCalibration
open ReadySlots FiniteCircuit G5SharpLoadTime DecodePrecisionSchedule
open SampleSlots (reg)
open F4ReciprocalBitStream (valueLE)
open ReferenceRawMoments (idealQuery)
open private F4ReciprocalBitStream.valueLE_append F4ReciprocalBitStream.valueLE_replicate_false
  from Coconut.F4ReciprocalBitStream
open private F1ReturnToNextRequest.value_bits from Coconut.F1ReturnToNextRequest
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

def digits (n : ℕ) := 3+Nat.clog 2 n

/-- The caller's little-endian numerator with high zeros, as opposed to
a supplied real multiplication input. -/
def request (n r : ℕ) := r.bits ++ List.replicate (digits n-r.bits.length) false

theorem as_dyadic (ds : List Bool) :
    value ds = (valueLE ds:ℝ) / 2^ds.length := by
  have d := F4EncodedPopGate.amount_consume 1 ds ⟨0,1,0⟩ (by decide)
  rw [F4HornerReplay.consume_spec] at d
  simpa [value,F4EncodedPopGate.amount] using d.symm

theorem ideal {n r : ℕ} (h : r<n) :
    (request n r).length = digits n ∧ value (request n r) = -idealQuery n r ∧
    value (request n r) ∈ Set.Icc (0:ℝ) (1/8) := by
  have a : r.bits.length ≤ digits n := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact h.trans_le ((Nat.le_pow_clog (by decide : 1<2) n).trans
      (Nat.pow_le_pow_right (by decide) (by unfold digits;omega)))
  have d : (request n r).length = digits n := by
    rw [request,List.length_append,List.length_replicate,Nat.add_sub_of_le a]
  have x : value (request n r) = -idealQuery n r := by
    rw [as_dyadic,d]
    simp only [request,F4ReciprocalBitStream.valueLE_append,F4ReciprocalBitStream.valueLE_replicate_false,Nat.mul_zero,Nat.add_zero,
      F1ReturnToNextRequest.value_bits,idealQuery,digits,ExponentialMomentNodes.queryGrid,Nat.cast_pow,Nat.cast_ofNat,pow_add,neg_div]
    norm_num
  have w := ReferenceRawMoments.idealQuery_interval h
  exact ⟨d,x,by rw [x];exact ⟨by linarith [w.2],by linarith [w.1]⟩⟩

/-- The same three integer records decoded by the existing consumer. -/
theorem frame (p n r : ℕ) :
    F1ReturnToNextRequest.readRequest
      (F1ReturnToNextRequest.requestWord r.bits (digits n) (queryBits p n)) =
        some ⟨r,digits n,queryBits p n,[]⟩ := by
  simpa [F1ReturnToNextRequest.value_bits] using F1ReturnToNextRequest.readRequest_word r.bits (digits n) (queryBits p n) []

theorem receipt (p n : ℕ) (hp : 0<p) :
    let t := queryBits p n
    let Z := rootTerms p n * (rootBits p n+1)
    chargeTicks p t (digits n) + 2 ≤ 20 * Z * (n+2) := by
  intro t Z
  let T := localBits p t
  let M := count p t
  have d : digits n ≤ n+3 := by
    have h : Nat.clog 2 n ≤ n :=
      (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    unfold digits;omega
  have tr : T≤rootBits p n := by unfold T rootBits t;omega
  have rt : t≤T := by unfold T localBits;omega
  have k : 8*p ≤ M := Nat.le_mul_of_pos_right _ (by omega)
  have m : 0<M := by omega
  have h : M ≤ Z := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have z : M*T ≤ Z := Nat.mul_le_mul_left M (by omega : T ≤ rootBits p n+1)
  have j : T ≤ M*T := Nat.le_mul_of_pos_left _ m
  have b : Z ≤ Z*(n+2) := Nat.le_mul_of_pos_right _ (by omega)
  have l := Nat.mul_le_mul_left M (show digits n ≤ 2*(n+2) by omega)
  have u := Nat.mul_le_mul_right (n+2) h
  have e : M*digits n ≤ 2*(Z*(n+2)) :=
    l.trans ((le_of_eq (by ring : M*(2*(n+2))=2*(M*(n+2)))).trans (Nat.mul_le_mul_left _ u))
  have f : digits n ≤ M*digits n := Nat.le_mul_of_pos_left _ m
  have g : stages p t=M+8*p := Nat.mul_succ _ _
  have eq : chargeTicks p t (digits n) + 2 =
      M*T + 2*(M*digits n) + 4*M + (digits n+2) + (T+1+(M+8*p+1)+(t+1))+2 := by
    unfold chargeTicks ticks cost startTicks
    rw [g]
    change M*(T+2*digits n+4)+_+(T+1+_+_)+2=_
    ring
  rw [eq,Nat.mul_assoc]
  omega

/-- Factor A counts actual forwards per instruction including dispatch.
A=1 when pulse fits one forward. The remaining arbitrary charges are
reserved separately; the two final groups are overcounted here. -/
theorem within (P : Program) (p n A : ℕ) (hp : 0<p) (rate : 20*A ≤ P.rate) :
    A*(chargeTicks p (queryBits p n) (digits n)+2) ≤
      ((waitCount p n+1)^2 + rootTerms p n * (rootBits p n+1)) *
        (P.rate*(n+2)^4) + extra P n := by
  apply (Nat.mul_le_mul_left A (receipt p n hp)).trans
  rw [show A*(20*(rootTerms p n*(rootBits p n+1))*(n+2)) =
    rootTerms p n*(rootBits p n+1)*(20*A*(n+2)) by ring]
  exact (Nat.mul_le_mul (Nat.le_add_left _ _)
    (Nat.mul_le_mul rate (Nat.le_self_pow (by decide) _))).trans (Nat.le_add_right _ _)

variable {p : ℕ} (R : ReadySlots.Layout p)

def outQ := NoPELayout.analog R.base.base ⟨28,by have := R.base.base.analog_ge;omega⟩
def outS := NoPELayout.analog R.base.base ⟨29,by have := R.base.base.analog_ge;omega⟩

def ports (x : Vec p) (y s : ℝ) : Vec p := fun i =>
  if i.val=0 then 1 else if i.val=(outQ R).val then y else if i.val=(outS R).val then s else x i

theorem port_eval (x : Vec p) (y s : ℝ) :
    let z := ports R x y s
    z (reg R.base 0)=1 ∧ z (outQ R)=y ∧ z (outS R)=s ∧ ∀ i, Shadow R i → z i=x i := by
  intro z
  have h := bounds R
  have a : (outQ R).val = NoPELayout.analogStart R.base.base+28 := rfl
  have b : (outS R).val = NoPELayout.analogStart R.base.base+29 := rfl
  refine ⟨if_pos rfl,?_,?_,?_⟩
  · unfold z ports;rw [if_neg (by omega),if_pos rfl]
  · unfold z ports;rw [if_neg (by omega),if_neg (by omega),if_pos rfl]
  · intro i hi
    unfold Shadow at hi
    unfold z ports;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

/-- No supplied q, seed or proof that READY already holds. The return
vector is defined, so no implication on potentially aliased ports remains. -/
theorem readyAt (G n r : ℕ) (eps K : ℚ) (x : Vec p) (hr : r<n)
    (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (valid : ∀ i, Shadow R i → -1 ≤ x i ∧ x i ≤ 1) :
    let t := queryBits p n
    let m := waitCount p n
    ∃ B y s, (pulse R G eps K x (F4EncodedPopGate.encode (request n r)))^[chargeTicks p t (digits n)]
      (.init (inject p (SeedCounter.code t))) = .root s B (.halt y) ∧
      let z := ports R x y s
      let v := saveOut R (outQ R) (outS R) z
      ReadyNetwork.Prepared R m v ∧
      Magnitude p t (alpha p G m eps K) (H R v G m eps K) (-idealQuery n r) (v (qprep R)) ∧
      Groups.run [store R (outQ R) (outS R),resetGroup R] z = ReadyReset.reset R v := by
  intro t m
  obtain ⟨d,e,h⟩ := ideal hr
  obtain ⟨B,y,s,hp,u⟩ := prepared_output R (outQ R) (outS R) G t eps K x _ he hk valid h
  rw [d] at hp
  rw [e] at u
  obtain ⟨unit,a,b,shadow⟩ := port_eval R x y s
  exact ⟨B,y,s,hp,u _ unit a b shadow⟩

end
end Coconut.Relaxation.StackStart

-- Compressed.lean  SHA-256 845eb74813921c0286c0f5271998eafab2ca23e3162d8e26ec325ae21c5e010e

namespace Coconut.Relaxation.StackStart.Compact
open StackLoop StaticScale G2CaptureResidual PositiveQueryCalibration
open SeedCounter (code nonempty)
open F4SquareProductGates ReadySlots NoPELayout
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
noncomputable section

variable {p : ℕ} (R : ReadySlots.Layout p)
local notation "N" => R.base.base.shadowCount

def index (i : Fin p) (hi : Shadow R i) : Fin N :=
  ⟨i.val-shadowStart R.base.base,by unfold Shadow analogStart at hi;omega⟩

theorem inv (i : Fin p) (hi : Shadow R i) : shadow R.base.base (index R i hi) = i := by
  apply Fin.ext
  exact Nat.add_sub_of_le hi.1

def view (x : Vec p) : Vec N := fun j => x (shadow R.base.base j)

noncomputable def slice (z : Scan p) : Scan N :=
  ⟨z.left,fun j => z.reg (shadow R.base.base j)⟩

theorem step (z : Scan p) : slice R (scan z) = scan (slice R z) := by
  by_cases live : nonempty z.left = 1 <;> simp [scan,slice,live]

noncomputable def total {n : ℕ} (z : Scan n) := ∑ j, (z.reg j).f

theorem sum (z : Scan p) : collect R z = total (slice R z) := by
  unfold collect total
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => shadow R.base.base j) ?_ ?_ ?_ ?_
  · exact fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,shadow_range R.base.base j⟩
  · exact fun _ _ _ _ eq => shadow_injective R.base.base eq
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact ⟨index R i h,Finset.mem_univ _,inv R i h⟩
  · exact fun _ _ => rfl

def project : PC p → PC N
  | .init w => .init w
  | .copy w v => .copy w v
  | .norm w r s => .norm w r (slice R s)
  | .root seed b z => .root seed b z

/-- p occurs only in constants. The data dimension n is the number of
physical shadow slots, 96 throughout the effective family. -/
def next {n : ℕ} (p : ℕ) (a d : ℚ) (x : Vec n) (word : ℝ) : PC n → PC n
  | .init w => if nonempty w.left = 1 then .init (tick w)
    else .copy w ⟨1,w.outer,0⟩
  | .copy w v => if clip (↑(8*p)*v.times) = 1 then .copy w (mult (8*p) w.outer v)
    else .norm w v.out ⟨w.inner,fun i => squareInit |x i|⟩
  | .norm w rem s => if nonempty s.left = 1 then .norm w rem (scan s)
    else .root w.seed ⟨w.inner,word,a*(4+total s)+d⟩ (.next rem 0)
  | .root seed b z => .root seed b (StackLoop.step a b z)

variable (G : ℕ) (eps K : ℚ) (x : Vec p) (word : ℝ)

theorem commutes (z : PC p) :
    project R (pulse R G eps K x word z) =
    next p (fixedA p G eps K) (fixedD p G eps K) (view R x) word (project R z) := by
  cases z with
  | init w => simp only [pulse,project,next];split_ifs <;> rfl
  | copy w v => simp only [pulse,project,next];split_ifs <;> rfl
  | norm w r s =>
    have e : (slice R s).left = s.left := rfl
    simp only [pulse,project,next,e]
    split_ifs
    · simp only [step]
    · simp only [bank,sum]
  | root => rfl

theorem simulate (k : ℕ) (z : PC p) :
    project R ((pulse R G eps K x word)^[k] z) =
    (next p (fixedA p G eps K) (fixedD p G eps K) (view R x) word)^[k] (project R z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,ih,commutes,Function.iterate_succ_apply]

theorem fixed (q m : ℕ) : (G2WaitCommit.readyShape
    (C7DeployedLayout.Shape.forStates (max 1 q) (le_max_left _ _)) m).shadow = 96 := rfl

end
end Coconut.Relaxation.StackStart.Compact
