import Coconut.NoPEPostload145

/-!
# Size of the deployed NoPE decoder (G.6, 145-page edition)

All counts use the padded rational layers of `Gated.readout_gain`. The inner
program width and the caller bounds are explicit arguments. In particular the
inner reader is never instantiated at the target machine's outer width.
-/

namespace Coconut.G6DecoderSize

open NoPEPostload145 NoPEPostloadRoundedRun
open NoPEPostloadRoundedRun.A7 (Layout)
open NoPEPostload145.TargetInsert (size bank squareShape rows start)
open C7DeployedLayout (Shape requiredWidth rootBound rootBound_le_iff Fits entrySlot)
open MachineCircuit (branches)
open T7FirstLower (Layer)

noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {q m p s d r t u : ℕ}

/-! ## Outer square and the two reserved layouts -/

theorem branch_count (q m : ℕ) : branches q m = q * (m + 1)^2 := by
  rw [pow_two]

theorem lower_bounds (hq : 1 ≤ q) (m : ℕ) :
    1 ≤ branches q m ∧ q ≤ branches q m ∧ m+1 ≤ branches q m := by
  have z := Nat.le_mul_of_pos_right q (show 0 < (m+1)*(m+1) by positivity)
  have e := Nat.le_mul_of_pos_right (m+1) (Nat.succ_pos m)
  exact ⟨hq.trans z, z, e.trans (Nat.le_mul_of_pos_left _ hq)⟩

theorem target_space (hq : 1 ≤ q) (m : ℕ) :
    branches q m ≤ size q m ∧ size q m ≤ 16*branches q m ∧
      bank q m ≤ 45*branches q m := by
  obtain ⟨a,b,c⟩ := lower_bounds hq m
  obtain ⟨w,f⟩ := MachineCircuit.layout_sizes q m
  unfold bank size
  rw [w,f]
  omega

/-- Non-state space in the unextended header. The two extra control
positions and a caller's pre-existing reservation are both charged. -/
def overhead (a : Shape) :=
  24 + max 11 a.controls + a.digital + a.shadow + a.analog + a.reserve

theorem header (q : ℕ) (hq : 1 ≤ q) : overhead (Shape.forStates q hq) = 206 := rfl

def half (d : ℕ) (a : Shape) := rootBound d a * rootBound d a

theorem least_square (d : ℕ) (a : Shape) :
    requiredWidth d a ≤ half d a ∧
    (∀ k : ℕ, requiredWidth d a ≤ k*k → half d a ≤ k*k) ∧
    half d a ≤ 4 * requiredWidth d a := by
  refine ⟨(rootBound_le_iff ..).mp le_rfl, fun k hk => ?_, ?_⟩
  · have h := (rootBound_le_iff d a k).mpr hk
    exact Nat.mul_le_mul h h
  · let n := requiredWidth d a
    have hn : 1 ≤ n := by unfold n requiredWidth; omega
    let k := Nat.sqrt (n-1)
    have h₁ : k*k ≤ n-1 := Nat.sqrt_le _
    have h₂ : k ≤ k*k := by
      rw [←pow_two]
      exact Nat.le_self_pow (by decide) _
    change (k+1)*(k+1) ≤ 4*n
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

/-- The argument `d` is the width of the fixed inner program. -/
def widthFactor (d u : ℕ) := 4 * (2*u + 34 + C7R9Network.width d)

private theorem fit_half (a : Shape) (hq : 1 ≤ q)
    (lo : branches q m ≤ requiredWidth d a)
    (hi : requiredWidth d a ≤ 2*q + 2*u + size q m + 15 + C7R9Network.width d) :
    branches q m ≤ half d a ∧ half d a ≤ widthFactor d u * branches q m := by
  obtain ⟨lb,_,ub⟩ := least_square d a
  obtain ⟨pos,b,_⟩ := lower_bounds hq m
  have f := (target_space hq m).2.1
  have scale := Nat.le_mul_of_pos_right (2*u+16+C7R9Network.width d) pos
  refine ⟨lo.trans lb, ub.trans ?_⟩
  unfold widthFactor
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [show 2*u+34+C7R9Network.width d = 18 + (2*u+16+C7R9Network.width d) by omega,
    Nat.add_mul]
  omega

/-- The additive reservation of `TargetInsert.square`. -/
theorem target_square (d m : ℕ) (a : Shape) (sz : q = a.states)
    (hu : overhead a ≤ u) :
    let A := squareShape a (size q m)
    branches q m ≤ half d A ∧ half d A ≤ widthFactor d u * branches q m := by
  have hq : 1 ≤ q := sz.symm ▸ a.states_ge
  have lo := (target_space hq m).1
  apply fit_half _ hq
  all_goals
    simp only [requiredWidth,squareShape,Shape.workStart,overhead] at hu ⊢
    omega

/-- The smaller reservation of `G2WaitCommit.readySquare`. It takes the
maximum of the requests for the exchange bank and the original header. -/
theorem ready_square (d m : ℕ) (a : Shape) (sz : q = a.states)
    (hu : overhead a ≤ u) :
    let A := G2WaitCommit.readyShape a (MachineCircuit.width q m)
    branches q m ≤ half d A ∧ half d A ≤ widthFactor d u * branches q m := by
  have hq : 1 ≤ q := sz.symm ▸ a.states_ge
  have lo := (target_space hq m).1
  apply fit_half _ hq
  all_goals
    simp only [requiredWidth,G2WaitCommit.readyShape,Shape.workStart,overhead,size] at hu lo ⊢
    omega

/-- This expression for the square is definitionally the one used by
`G5DeployedSetup.Effective.physicalWidth` with its fixed inner padding. -/
theorem effective_square (d m : ℕ) (hq : 1 ≤ q) :
    let a := Shape.forStates (max 1 q) (le_max_left _ _)
    let A := G2WaitCommit.readyShape a (MachineCircuit.width q m)
    branches q m ≤ half d A ∧ half d A ≤ widthFactor d 206 * branches q m :=
  ready_square d m _ (max_eq_right hq).symm (header _ _).le

/-! ## Actual widths before and after padding -/

theorem target_depth (L : Layout p q s) (live sh : Fin (size q m) ↪ Fin p)
    (M : Machine.Program q m) (h : ℕ) :
    (start h (rows L live sh M)).length = h+6 := by
  rw [TargetInsert.start_length, TargetInsert.depth, Circuit.compile_length]
  rfl

theorem slots_le (L : Layout p q s) : q+s ≤ p := by
  let f : Fin q ⊕ Fin s → A7.Slot q s := Sum.elim A7.Slot.control A7.Slot.other
  have hf : Function.Injective f := by
    intro i j h
    cases i <;> cases j <;> simp [f] at h ⊢ <;> assumption
  have e := Fintype.card_le_of_injective (L.slot ∘ f) (L.slot.injective.comp hf)
  simpa using e

variable {ι : Type}

def Two (p : ℕ) (b : Layer ι) : Prop := b.H = 2 ∧ ∀ j, b.width j = p

theorem lower_shape {w : ℕ} (B : AttentionBlock.Parameters p 2 p w) :
    Two p (lower B) ∧ (lower B).r = 2*p+w := by
  refine ⟨⟨rfl,fun _ => rfl⟩,?_⟩
  change Fintype.card (Hidden p w) = _
  simp only [Hidden,Fintype.card_sum,Fintype.card_fin]
  omega

private theorem padded_heads (bs : List (Layer ι)) (h : ∀ b ∈ bs, Two p b) :
    ∀ b ∈ CommonWidth.model bs, Two p b := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact h a ha

private theorem pad_width {w : ℕ} (bs : List (AttentionBlock.Parameters p 2 p w))
    (last : Layer (Fin p ⊕ Fin p)) (hne : 0 < bs.length) :
    CommonWidth.width (bs.map lower ++ [last]) = max (2*p+w) last.r := by
  induction bs with
  | nil => simp at hne
  | cons b bs ih =>
    rw [List.map_cons,List.cons_append]
    change max (lower b).r (CommonWidth.width (bs.map lower ++ [last])) = _
    rw [(lower_shape b).2]
    by_cases h : 0 < bs.length
    · rw [ih h, ← max_assoc, max_self]
    · have e : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [e,CommonWidth.width]

theorem padded {w : ℕ} (bs : List (AttentionBlock.Parameters p 2 p w))
    (last : Layer (Fin p ⊕ Fin p)) (hne : 0 < bs.length) (ht : Two p last) :
    let bs' := bs.map lower ++ [last]
    let model := CommonWidth.model bs'
    model.length = bs.length+1 ∧
    CommonWidth.width bs' = max (2*p+w) last.r ∧
    (∀ b ∈ model, Two p b ∧ b.r = max (2*p+w) last.r) := by
  intro bs' model
  obtain ⟨length,width⟩ := CommonWidth.common bs'
  have eq := pad_width bs last hne
  have all : ∀ b ∈ bs', Two p b := by
    intro b hb
    rcases List.mem_append.mp hb with pre | post
    · obtain ⟨B,_,rfl⟩ := List.mem_map.mp pre
      exact (lower_shape B).1
    · exact (List.mem_singleton.mp post).symm ▸ ht
  refine ⟨length.trans ?_,eq,fun b hb => ⟨padded_heads bs' all b hb,(width b hb).trans eq⟩⟩
  simp [bs']

/-! ## Dense entries of the actual layer type -/

/-- Every head contributes its three affine maps. The output projection,
the two FFN matrices and all their biases are counted even when zero. -/
noncomputable def layerEntries [Fintype ι] (b : Layer ι) : ℕ :=
  let d₀ := Fintype.card ι
  let k := ∑ j, b.width j
  3*(k*d₀+k) + (d₀*k+d₀) + (b.r*d₀+b.r) + (d₀*b.r+d₀)

/-- BOS, both bit values and EOS have full embedding vectors. -/
noncomputable def entries [Fintype ι] (_T : T7FirstLower.Reached.Alphabet ι) (bs : List (Layer ι)) : ℕ :=
  (2+Fintype.card Bool)*Fintype.card ι + (bs.map layerEntries).sum

def layerCount (d₀ f : ℕ) := 4*d₀^2 + 2*d₀*f + 5*d₀ + f

def count (l d₀ f : ℕ) := 4*d₀ + l*layerCount d₀ f

theorem layer_eq (b : Layer (Fin p ⊕ Fin p)) (ht : Two p b) :
    layerEntries b = layerCount (2*p) b.r := by
  have hw : b.width = fun _ => p := funext ht.2
  simp only [layerEntries,hw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Fintype.card_sum,smul_eq_mul,ht.1,layerCount]
  ring

theorem entries_eq {f : ℕ} (T : T7FirstLower.Reached.Alphabet (Fin p ⊕ Fin p))
    (bs : List (Layer (Fin p ⊕ Fin p))) (all : ∀ b ∈ bs, Two p b ∧ b.r = f) :
    entries T bs = count bs.length (2*p) f := by
  have each : (bs.map layerEntries).sum = bs.length * layerCount (2*p) f := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      obtain ⟨ht,hr⟩ := all b List.mem_cons_self
      rw [List.map_cons,List.sum_cons,layer_eq b ht,hr,
        ih (fun z hz => all z (List.mem_cons_of_mem _ hz)),List.length_cons,Nat.add_mul,
        Nat.one_mul,Nat.add_comm]
  simp only [entries,count,each,Fintype.card_bool,Fintype.card_sum,Fintype.card_fin]
  ring

/-- An optional separate epsilon per layer and an affine readout are
also covered by this larger bound. -/
def total (l d₀ f : ℕ) := count l d₀ f + l + d₀ + 1

theorem total_mono {l₁ l₂ d₁ d₂ f₁ f₂ : ℕ} (hl : l₁ ≤ l₂) (hd : d₁ ≤ d₂) (hf : f₁ ≤ f₂) :
    total l₁ d₁ f₁ ≤ total l₂ d₂ f₂ := by
  unfold total count layerCount
  gcongr

theorem quadratic (l a b : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    total l (a*c) (b*c) ≤ total l a b * c^2 := by
  have e : c ≤ c^2 := Nat.le_self_pow (by decide) _
  have lin := Nat.mul_le_mul_left (5*a+l*(5*a+b)) e
  have con := Nat.mul_le_mul_left (l+1) (hc.trans e)
  unfold total count layerCount
  nlinarith only [lin,con]

/-! ## Inventory of the actual rational implementation -/

def feed (p q s w : ℕ) := max (2*p+(2+w)) (4*p+2*(q+s)+6)

/-- The shape, biases and cost are all properties of the same model.
The parameter count includes the entire dense representation. -/
structure Inventory (eps : ℚ) (l f : ℕ)
    (T : T7FirstLower.Reached.Alphabet (Fin p ⊕ Fin p))
    (bs : List (Layer (Fin p ⊕ Fin p))) : Prop where
  length : bs.length = l
  positive : 0 < p
  standard : NoPEStandardWindowRun.Shape bs eps (2*p)
  heads : ∀ b ∈ bs, Two p b ∧ b.r = f
  bias : ∀ b ∈ bs, b.bO = 0
  dense : entries T bs = count l (2*p) f

variable {L : Layout p q s} {D : SampleSlots.Layout p} {P : NativeTarget.Layout q m p}

theorem clocked {M : Machine.Program q m} (body : Body L P M)
    (D : SampleSlots.Layout p) (pc : Fin s) (q₀ : Fin q) (A : Finset (Fin q))
    (hp : 0<p) (eps K scalar : ℚ) (heps : 0<eps) (Kout : ℚ) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K Kout
    let base := bs.map lower ++ [last]
    let f := feed p q s body.width
    CommonWidth.width base = f ∧
      Inventory eps (body.rows.length+5) f (rawAlphabet D.base) (CommonWidth.model base) := by
  intro bs last base f
  have depth : bs.length+1 = body.rows.length+5 := timed_depth D body hp eps K scalar heps
  have lastHeads : Two p last := ⟨rfl,fun _ => rfl⟩
  have lastWidth : last.r = 4*p+2*(q+s)+6 :=
    (dual_width L pc q₀ body.commit A (baseBlock D eps K heps) K Kout).1
  obtain ⟨length,width,heads⟩ := padded bs last (by omega) lastHeads
  rw [lastWidth] at width heads
  rw [depth] at length
  refine ⟨width,length,hp,CommonWidth.shape (dual_shape_gain body D pc q₀ A hp eps K
    scalar heps Kout),heads,common_bias_gain body D pc q₀ A hp eps K scalar heps Kout,?_⟩
  exact (entries_eq _ _ heads).trans (congrArg (fun n => count n (2*p) f) length)

/-- Uniform caller bounds. The `r` and `d` arguments, the prefix length,
and the total ordinary group bound are fixed before the target is varied.
The caller FFN may use linearly many neurons. -/
def feedFactor (d r u b : ℕ) :=
  6 * widthFactor d u + 52 + G2DeployedParameters.hidden d r 0 + b

def deployedFeed (p q m s d r t : ℕ) :=
  feed p q s (G2WaitCommit.span p (bank q m) d r t)

theorem feed_positive (p q m s d r t : ℕ) : 0 < deployedFeed p q m s d r t := by
  unfold deployedFeed feed
  omega

theorem feed_bound (L : Layout p q s) (hq : 1 ≤ q) (r : ℕ)
    (hp : p ≤ widthFactor d u * branches q m) {b : ℕ} (ht : t ≤ b * branches q m) :
    deployedFeed p q m s d r t ≤ feedFactor d r u b * branches q m := by
  have e := slots_le L
  have z := (target_space hq m).2.2
  have hc := (lower_bounds hq m).1
  have k := Nat.le_mul_of_pos_right (7 + G2DeployedParameters.hidden d r 0) hc
  rw [feedFactor,show 6*widthFactor d u + 52 + G2DeployedParameters.hidden d r 0 + b =
    6*widthFactor d u + (45 + (7 + G2DeployedParameters.hidden d r 0)) + b by omega,
    Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.add_mul 45]
  unfold deployedFeed feed G2WaitCommit.span
  rw [show G2DeployedParameters.hidden d r t =
    G2DeployedParameters.hidden d r 0 + t by simp [G2DeployedParameters.hidden, Nat.add_assoc]]
  apply max_le <;> omega

def entryFactor (d r u b nb : ℕ) :=
  total (nb+5) (2*widthFactor d u) (feedFactor d r u b)

theorem Inventory.bound {eps : ℚ}
    {T : T7FirstLower.Reached.Alphabet (Fin p ⊕ Fin p)}
    {bs : List (Layer (Fin p ⊕ Fin p))} {g f b nb : ℕ}
    (I : Inventory eps (g+5) f T bs) (hq : 1 ≤ q)
    (hp : p ≤ widthFactor d u * branches q m)
    (hf : f ≤ feedFactor d r u b * branches q m) (hg : g ≤ nb) :
    entries T bs + bs.length + 2*p + 1 ≤ entryFactor d r u b nb * branches q m ^ 2 := by
  have w := Nat.mul_le_mul_left 2 hp
  rw [← Nat.mul_assoc] at w
  rw [I.dense,I.length]
  exact (total_mono (Nat.add_le_add_right hg 5) w hf).trans
    (quadratic _ _ _ (lower_bounds hq m).1)

/-! ## The very list passed to the standard window run in Appendix K -/

open NoPEPostload145.TargetInsert (area live)
open G2WaitCommit (Room frontRows)
open G2DeployedParameters (gain groups)
open C7SameNetworkBoot (constant)

section Deployed
variable {pc : Fin s}
    (h : ℕ) (fit : Fits d D.base) (pr : C7R9Network.Program d r t)
    (room : Room d (size q m) D.base)
    (slots : DeployedSlots D.base L pc)
    (ll : L.slot .left = entrySlot D.base 22)
    (rr : L.slot .right = entrySlot D.base 23)
    (M : Machine.Program q m)
    (q₀ : Fin q) (A : Finset (Fin q))
    (eps : ℚ) (he : 0 < eps) (fs : List (List Bool)) (Kout : ℚ)
local notation "src" => live (D:=D) (m:=m) room slots ll rr
local notation "ts" => start h (rows L src (area room) M)
local notation "bg" => Gated.body h fit pr room slots ll rr M

/-- Count the target groups independently of the source machine.
The sum also includes the ordinary groups of the real installed program. -/
theorem ordinary :
    (bg).rows.length = h+6+groups pr ∧
      (bg).rows.length = h+6+(1+(C7R9Network.original pr).length+pr.next.length) := by
  have e := (Gated.deployed h fit pr room slots ll rr M).2.2.2
  rw [target_depth] at e
  exact ⟨e,e⟩

/-- No time bound, exit hypothesis or assumption about the output vector
is needed to count this model. In particular no word has yet been chosen. -/
theorem deployed (hp : 0 < p) :
    let K : ℚ := gain eps
    let gs := frontRows ts fit pr room
    let bs := C7DeployedLayout.network D.base gs eps K he fs
    let last := dualLayer L pc q₀ (bg).commit A (baseBlock D eps K he) K Kout
    let base := bs.map lower ++ [last]
    let model := CommonWidth.model base
    let f := deployedFeed p q m s d r t
    CommonWidth.width base = f ∧
      Inventory eps (h+6+groups pr+5) f (rawAlphabet D.base) model := by
  intro K gs bs last base model f
  have z := clocked bg D pc q₀ A hp eps K (constant fs) he Kout
  rw [(ordinary h fit pr room slots ll rr M).1] at z
  exact z

/-- Quantitative G.6 for a fixed inner program and fixed upper bounds
on the header, linear caller width and ordinary group count. The caller
is charged at its real installed width even if the padding added zeros. -/
theorem decoder_size {b nb : ℕ}
    (hp : 0 < p) (hw : p ≤ widthFactor d u * branches q m)
    (ht : t ≤ b * branches q m) (hg : h+6+groups pr ≤ nb) :
    let K : ℚ := gain eps
    let gs := frontRows ts fit pr room
    let bs := C7DeployedLayout.network D.base gs eps K he fs
    let last := dualLayer L pc q₀ (bg).commit A (baseBlock D eps K he) K Kout
    let base := bs.map lower ++ [last]
    let model := CommonWidth.model base
    let f := CommonWidth.width base
    let T := rawAlphabet D.base
    Inventory eps (h+6+groups pr+5) f T model ∧
      model.length ≤ nb+5 ∧ 0 < f ∧ f ≤ feedFactor d r u b * branches q m ∧
      entries T model + model.length + 2*p + 1 ≤ entryFactor d r u b nb * branches q m ^ 2 := by
  intro K gs bs last base model f T
  have hq : 1 ≤ q := (Nat.zero_le q₀.val).trans_lt q₀.isLt
  obtain ⟨eq,I⟩ := deployed h fit pr room slots ll rr M q₀ A eps he fs Kout hp
  have hf := feed_bound L hq r hw ht
  unfold f
  rw [show CommonWidth.width base = deployedFeed p q m s d r t from eq]
  exact ⟨I,I.length.le.trans (Nat.add_le_add_right hg 5),
    feed_positive ..,hf,I.bound hq hw hf hg⟩

/-- Specialization to the actual small square used by the effective
parameter selection. The equalities for the installed depth are separated
so that the native table and the chosen continuation can be counted by
their respective compilation lemmas. -/
theorem ready_decoder {b reserve successor : ℕ}
    (hw : p = half d (G2WaitCommit.readyShape
      (Shape.forStates (max 1 q) (le_max_left _ _)) (MachineCircuit.width q m)))
    (ht : t ≤ b * branches q m) (h₀ : h+6 = reserve)
    (native : groups pr = 185 + pr.next.length)
    (caller : pr.next.length = max 10 successor) :
    let K : ℚ := gain eps
    let gs := frontRows ts fit pr room
    let bs := C7DeployedLayout.network D.base gs eps K he fs
    let last := dualLayer L pc q₀ (bg).commit A (baseBlock D eps K he) K Kout
    let base := bs.map lower ++ [last]
    let model := CommonWidth.model base
    let f := CommonWidth.width base
    let T := rawAlphabet D.base
    let nb := reserve + (185 + max 10 successor)
    branches q m ≤ p ∧ p ≤ widthFactor d 206 * branches q m ∧
      Inventory eps (nb+5) f T model ∧
      0 < f ∧ f ≤ feedFactor d r 206 b * branches q m ∧
      entries T model + model.length + 2*p + 1 ≤ entryFactor d r 206 b nb * branches q m ^ 2 := by
  intro K gs bs last base model f T nb
  have hq : 1 ≤ q := (Nat.zero_le q₀.val).trans_lt q₀.isLt
  obtain ⟨lo,hi⟩ := effective_square d m hq
  have l := lo.trans hw.ge
  have w := hw.le.trans hi
  have pos := (lower_bounds hq m).1.trans l
  have dep : h+6+groups pr = nb := by rw [h₀,native,caller]
  obtain ⟨I,_,hf,sf,cost⟩ := decoder_size h fit pr room slots ll rr M q₀ A eps he fs Kout
    pos w ht dep.le
  refine ⟨l,w,?_,hf,sf,cost⟩
  rw [← dep]
  exact I

end Deployed

end
end Coconut.G6DecoderSize
