import Coconut.G2DeployedParameters
import Coconut.NoPEExactPathBridge

set_option backward.isDefEq.respectTransparency false

/-!
# Transport to the last FFN during NoPE loading

For C.1, A.7, F.9 and G.2 of the 145-page manuscript. The matrix used by
`proposed` is the actual last group's A. Its argument is the first LayerNorm
output in that block, using this position's input and its own KV history.

`from_empty_kv_machine` chooses a layout for any finite target. `from_empty_kv`
works at an existing fitting layout. The clocked table with the budget
wrapper is fixed before the input. `Through` covers every prompt position
and a half-open interval of feedback passes. `Loading` covers release and
then empty cleanup or the installation of the budget and initial round.
`from_budget_kv` also treats the original unwrapped budget program.

For a longer program, use the fixed-caller execution from
`G2DeployedParameters.from_empty_kv_with`. Ordinary passes can use
`extend_loading`. For reads with the capture flag active, `extend_active`
and `extend_from_caller` check an instruction on the actual two-reader
output. These extensions require a certificate for each further step.
They make no assertion about the handoff instruction that writes the
target state. Applying H, replacing the terminal block, and analyzing
rounding are separate steps.
-/

/-! ## Splitting the deployed table -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout
open C7R9Network (Program width)
open G2DeployedParameters (hidden clocks groups widen rows)
open Groups (Group)

variable {d r s : ℕ} (pr : Program d r s)

private theorem rows_nonempty : C7R9Network.rows pr ≠ [] := by
  intro eq
  have h := G2DeployedParameters.row_count pr
  rw [eq,List.length_nil] at h
  omega

def baseOrdinary : List (Group (width d) (hidden d r s)) := (C7R9Network.rows pr).dropLast
def baseCommit : Group (width d) (hidden d r s) := (C7R9Network.rows pr).getLast (rows_nonempty pr)

theorem base_rows_eq : C7R9Network.rows pr = baseOrdinary pr ++ [baseCommit pr] :=
  (List.dropLast_concat_getLast (rows_nonempty pr)).symm

theorem baseOrdinary_length : (baseOrdinary pr).length = groups pr := by
  have h := G2DeployedParameters.row_count pr
  rw [base_rows_eq,List.length_append] at h
  simp only [List.length_cons,List.length_nil] at h
  omega

theorem baseCommit_D : (baseCommit pr).D=0 := by
  obtain ⟨earlier,c,split,_,linear⟩ := G2DeployedParameters.split_rows pr
  have last {α : Type} (xs ys : List α) (g : α) (ne : xs≠[]) (eq : xs=ys++[g]) :
      xs.getLast ne = g := by
    subst xs
    simp
  have eq : baseCommit pr=c := last _ earlier c (rows_nonempty pr) split
  rw [eq]; exact linear

variable {p : ℕ} {L : NoPELayout.Layout p}
def rawOrdinary (fit : Fits d L) (pr : Program d r s) : List (Group p (hidden d r s)) :=
  compile (move fit) (baseOrdinary pr)

def rawCommit (fit : Fits d L) (pr : Program d r s) : Group p (hidden d r s) :=
  compileGroup (move fit) (baseCommit pr)

def ordinary (fit : Fits d L) (pr : Program d r s) : List (Group p (2+hidden d r s)) :=
  (rawOrdinary fit pr).map widen

def commit (fit : Fits d L) (pr : Program d r s) : Group p (2+hidden d r s) :=
  widen (rawCommit fit pr)

def prefixRows (fit : Fits d L) (pr : Program d r s) :=
  clocks L (hidden d r s) ++ ordinary fit pr

theorem raw_rows_eq (fit : Fits d L) (pr : Program d r s) :
    deployedRows fit pr = rawOrdinary fit pr ++ [rawCommit fit pr] := by
  rw [deployedRows,base_rows_eq]
  simp [rawOrdinary,rawCommit,compile]

theorem rows_eq (fit : Fits d L) (pr : Program d r s) :
    rows fit pr = prefixRows fit pr ++ [commit fit pr] := by
  simp [rows,raw_rows_eq,prefixRows,ordinary,commit,List.append_assoc]

theorem ordinary_length (fit : Fits d L) (pr : Program d r s) :
    (ordinary fit pr).length=groups pr := by
  rw [ordinary,List.length_map,rawOrdinary,compile_length,baseOrdinary_length]

theorem commit_A (fit : Fits d L) (pr : Program d r s) : (commit fit pr).A=(rawCommit fit pr).A := rfl

theorem rawCommit_D (fit : Fits d L) (pr : Program d r s) : (rawCommit fit pr).D=0 := by
  funext i
  change (if h : ∃ j, move fit j=i then (baseCommit pr).D h.choose else 0) = _
  split
  · rw [baseCommit_D]; rfl
  · rfl

theorem commit_D (fit : Fits d L) (pr : Program d r s) : (commit fit pr).D=0 := by
  funext i j
  change Fin.append (0 : Fin 2 → ℚ) ((rawCommit fit pr).D i) j = 0
  rw [rawCommit_D]
  exact Fin.addCases (fun _ => Fin.append_left ..) (fun _ => Fin.append_right ..) j

theorem network_eq (fit : Fits d L) (pr : Program d r s) (eps K : ℚ) (hp : 0<eps)
    (fs : List (List Bool)) :
    network L (rows fit pr) eps K hp fs = network L (prefixRows fit pr) eps K hp fs ++
      [C7R3ReaderPrefix.compute L eps K hp (commit fit pr)] := by
  simp [network,C7R3ReaderPrefix.net,rows_eq]

end
end Coconut.G2TerminalTransport

/-! ## Addresses in the target layout -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout
variable {p d : ℕ} {L : NoPELayout.Layout p}

/-- Before a target is installed, all target-state and acceptance coordinates are silent. -/
def Silent {p : ℕ} (L : NoPELayout.Layout p) (x : Vec p) : Prop :=
  0 ≤ x (Initialization.slot L.base 0) ∧
    (∀ i, x (targetAt L i)=0) ∧
    x (entrySlot L 21)=0

theorem silent_scale {x : Vec p} (a : ℝ) (ha : 0≤a) (h : Silent L x) :
    Silent L (a • x) := by
  refine ⟨mul_nonneg ha h.1,fun i => ?_,?_⟩
  · simp [Pi.smul_apply,smul_eq_mul,h.2.1 i]
  · simp [Pi.smul_apply,smul_eq_mul,h.2.2]

theorem slot_values (L : NoPELayout.Layout p) :
    (Initialization.slot L.base 0).val=0 ∧
    (∀ i, (targetAt L i).val=24+i.val) ∧
    (entrySlot L 21).val=21 ∧ (entrySlot L 22).val=22 ∧ (entrySlot L 23).val=23 :=
  ⟨rfl,fun _ => rfl,rfl,rfl,rfl⟩

theorem moved_carrier (fit : Fits d L) :
    move fit (C7R9FullLayout.lift d (Initialization.slot (C7SameNetworkBoot.layout d).base 0)) =
    Initialization.slot L.base 0 :=
  Fin.ext (move_fixed fit 0)

theorem moved_accept (fit : Fits d L) :
    move fit (C7R9FullLayout.accept d)=entrySlot L 21 := Fin.ext (move_fixed fit 21)

theorem moved_target_left (fit : Fits d L) :
    move fit (C7R9FullLayout.targetLeft d)=entrySlot L 22 := Fin.ext (move_fixed fit 22)

theorem moved_target_right (fit : Fits d L) :
    move fit (C7R9FullLayout.targetRight d)=entrySlot L 23 := Fin.ext (move_fixed fit 23)

theorem moved_first_target (fit : Fits d L) :
    move fit (C7R9FullLayout.targetState d 0)=targetAt L ⟨0,fit.states⟩ :=
  Fin.ext (move_fixed fit 24)

/-- The single reference state is at 24. Any additional deployed target state
precedes the relocated loader controls and is outside the entire reference image. -/
theorem extra_target_off (fit : Fits d L) (i : Fin L.base.states) (hi : i.val≠0) :
    ¬∃ j, move fit j=targetAt L i := by
  rintro ⟨j,h⟩
  have e := congrArg Fin.val h
  rw [move_val] at e
  change address L j.val=24+i.val at e
  unfold address NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
    NoPELayout.digitalStart Initialization.constant at e
  simp only at e
  split_ifs at e <;> omega

theorem silent_stored (fit : Fits d L) (x : Vec (C7R9Tap.base d)) (z : ℝ)
    (hu : 0 ≤ x (Initialization.slot (C7SameNetworkBoot.layout d).base 0))
    (ha : x (C7R9ReadyLayout.accept d)=0) (ht : x (C7R9ReadyLayout.targetState d 0)=0) :
    Silent L (push (move fit) (C7R9Network.stored d x z)) := by
  have read (j : Fin (C7R9Tap.base d)) :
      push (move fit) (C7R9Network.stored d x z)
        (move fit (C7R9FullLayout.lift d j))=x j :=
    (push_image ..).trans (C7R9Network.lower x z j)
  refine ⟨?_,?_,?_⟩
  · rw [←moved_carrier fit,read]
    exact hu
  · intro i
    by_cases h : i.val=0
    · have eq : i=⟨0,fit.states⟩ := Fin.ext h
      rw [eq,←moved_first_target fit]
      exact (read (C7R9ReadyLayout.targetState d 0)).trans ht
    · exact push_off _ _ _ (extra_target_off fit i h)
  · rw [←moved_accept fit]
    exact (read (C7R9ReadyLayout.accept d)).trans ha

theorem silent_encoded (fit : Fits d L) (u : Fin d) (x : Vec d) (z : ℝ) (hu : x u=1) :
    Silent L (push (move fit) (C7R9Network.stored d (C7R8RestoredReader.encoded u x) z)) := by
  have low (i : Fin 25) : C7R8RestoredReader.encoded u x (C7R9ReadyLayout.fixedSlot d i) =
      if i.val=0 ∨ i.val=6 then x u else 0 :=
    C7R8RestoredReader.encoded_low u x
      ⟨i.val, by have := C7SameNetworkBoot.readerWidth_room d; omega⟩
  apply silent_stored fit _ z
  · change 0 ≤ C7R8RestoredReader.encoded u x (C7R9ReadyLayout.fixedSlot d 0)
    rw [low,hu]
    norm_num
  · exact (low 21).trans (if_neg (by decide))
  · exact (low 24).trans (if_neg (by decide))

theorem silent_packet (fit : Fits d L) (v : Vec 13) (hu : v 10=1) :
    Silent L (push (move fit) (C7R9FullLayout.frame d v)) := by
  apply silent_stored fit (C7R9ReadyLayout.packet d v) 0 _ rfl rfl
  change 0 ≤ v 10
  rw [hu]
  norm_num

end
end Coconut.G2TerminalTransport

/-! ## The uncleaned linear proposal -/

namespace Coconut.G2TerminalTransport
noncomputable section

open Groups (Group)

variable {p r : ℕ}

/-- Apply the terminal source matrix to the signed half-difference of the
actual physical vector at the first LayerNorm output. -/
def proposed {p : ℕ} (J : Matrix (Fin p) (Fin p) ℚ) (z : Phys p) : Vec p :=
  qmul J (fun i => (z (.inl i) - z (.inr i))/2)

theorem proposed_pair (J : Matrix (Fin p) (Fin p) ℚ) (a : ℝ) (v : Vec p) :
    proposed J (a • pair v) = a • qmul J v := by
  rw [← qmul_smul]
  apply congrArg (qmul J)
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,pair_inl,pair_inr]
  ring

theorem eval_linear (g : Group p r) (hD : g.D=0) (v : Vec p) : Groups.eval g v = qmul g.A v := by
  funext i
  simp [Groups.eval,source,hD,qmul]

/-- The precise normalization scale, before the terminal FFN and its final LN. -/
theorem proposed_ln_pair (hp : 0<p) (eps : ℚ) (g : Group p r) (hD : g.D=0) (a : ℝ) (v : Vec p) :
    proposed g.A (layerNorm eps (a • pair v)) = scale eps a v • Groups.eval g v := by
  rw [layerNorm_pair hp,proposed_pair,eval_linear g hD]

theorem proposed_scaled (hp : 0<p) (eps : ℚ) (heps : 0<eps) (g : Group p r) (hD : g.D=0)
    (x : Phys p) (v : Vec p) (a : ℝ) (ha : 0<a) (hx : x=a • pair v) :
    ∃ b : ℝ, 0<b ∧ proposed g.A (layerNorm eps x)=b • Groups.eval g v :=
  ⟨scale eps a v, scale_pos heps ha v, hx ▸ proposed_ln_pair hp eps g hD a v⟩

/-- This equality holds for arbitrary head outputs, including the actual
attention values obtained by appending to both KV histories. -/
theorem compute_mix (L : NoPELayout.Layout p) (eps K : ℚ) (heps : 0<eps) (g : Group p r)
    (heads : Fin 2 → Vec p) :
    AttentionBlock.mix (C7R3ReaderPrefix.compute L eps K heps g) heads=0 := by
  funext i
  simp [AttentionBlock.mix,C7R3ReaderPrefix.compute,qmul]

theorem proposed_run (hp : 0<p) (eps : ℚ) (heps : 0<eps) (gs : List (Group p r)) (g : Group p r)
    (hD : g.D=0) (v : Vec p) (x : Phys p) (reached : ∃ a : ℝ, 0<a ∧ x=a • pair (Groups.run gs v)) :
    ∃ b : ℝ, 0<b ∧ proposed g.A (layerNorm eps x) = b • Groups.run (gs++[g]) v := by
  obtain ⟨a,ha,hx⟩ := reached
  rw [Groups.run_append]
  exact proposed_scaled hp eps heps g hD x (Groups.run gs v) a ha hx

theorem proposed_compute (L : NoPELayout.Layout p) (eps K : ℚ) (heps : 0<eps)
    (gs : List (Group p r)) (g : Group p r) (hD : g.D=0)
    (v : Vec p) (x : Phys p) (heads : Fin 2 → Vec p)
    (reached : ∃ a : ℝ, 0<a ∧ x=a • pair (Groups.run gs v)) :
    let block := C7R3ReaderPrefix.compute L eps K heps g
    let z := layerNorm block.eps (x + AttentionBlock.mix block heads)
    ∃ b : ℝ, 0<b ∧ proposed g.A z = b • Groups.run (gs++[g]) v := by
  dsimp only
  rw [compute_mix,add_zero]
  exact proposed_run (by have := L.base.room; omega) eps heps gs g hD v x reached

end
end Coconut.G2TerminalTransport

/-! ## BOOT at every raw position -/

namespace Coconut.G2TerminalTransport
noncomputable section

open C7FixedTrialToRecords C7R9Network C7SameNetworkBoot
open C7R9Tap (base enabled)
open EncodedParserFeedbackRun (carrierIndex)
open C7R8RestoredReader (encoded)
open FiniteCircuit (dot)
open private C7R8RestoredReader.row_start from Coconut.C7FixedTrialToRecords

set_option maxRecDepth 7500
set_option maxHeartbeats 600000

variable {q h s : ℕ} (P : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
    (next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s))

local notation "d" => C7R4CommonRead.w m q+4
local notation "net" => C7R9Handoff.program P work m next

/-- The actual BOOT rows on an arbitrary raw reader scalar produce a carrier-one
encoded program state. This applies at the first input position as well as at EOS. The same
six-field interface is used for later parser cuts. These BOOT rows work at any field count. -/
theorem boot_encoded (z : ℝ) (fs : List (List Bool)) :
    ∃ v : Vec d, v (net).unit=1 ∧
      Groups.run (C7R9Network.rows net) (BootTransition.profile (reader d) (constant fs) z false) =
        stored d (encoded (net).unit v) 0 := by
  let v : Vec d := padded (Entry.bank z fs 0)
  let x := C7R9Outer.narrow (base d) (constant fs) z
  have unit : (net).unit.val = carrierIndex.val := rfl
  have val : v (net).unit = 1 := by
    have hlt : (net).unit.val < _ := unit.symm ▸ carrierIndex.isLt
    change (if h : (net).unit.val < _ then Entry.bank z fs 0 ⟨(net).unit.val,h⟩ else 0) = 1
    rw [dif_pos hlt]
    exact (congrArg (Entry.bank z fs 0) (Fin.ext unit)).trans (RawShort.bank_unit z fs 0)
  refine ⟨v,val,?_⟩
  have off : dot (enabled d) x=0 := by
    apply C7R9Tap.disabled
    intro j hj
    apply C7R9Outer.narrow_zero
    change 25+j.val ∉ [0,6,7,25,34]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have quiet : dot (net).pulse x=0 := by
    apply C7R9Handoff.high P work m next
    intro j
    apply C7R9Outer.narrow_zero
    change readerWidth d+j.val ∉ [0,6,7,25,34]
    have room := C7R9ReadyLayout.reader_room d
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have first : Groups.run (original net) x = encoded (net).unit v := by
    rw [original,Groups.run,show Groups.eval _ x = _ from
      C7R9Outer.swap_boot d _ (constant fs) z,C7R8RestoredReader.row_start]
  have init : BootTransition.profile (reader d) (constant fs) z false = stored d x 0 :=
    (C7R9Outer.profile_eq (base d) (C7R9Outer.room d) _ _).trans (no_scratch x).symm
  rw [init,C7R9Network.rows,stored,C7R9Join.cold _ _ _ _ _ _ _ _ off,first,quiet]
  rfl

end
end Coconut.G2TerminalTransport

/-! ## Causality at a raw position -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7SameNetworkBoot (constant)
open C7DeployedLayout (network word)
open AttentionPrefix (extend)
open BootTransition (profile)

theorem raw_row {p r n : ℕ} (L : NoPELayout.Layout p) (gs : List (Groups.Group p r))
    (eps K : ℚ) (hp : 0<eps) (hK : 0<K) (fs : List (List Bool))
    (raw : Fin n → Bool) (i : Fin (n+2)) :
    ∃ a : ℝ, 0<a ∧
      CausalNetwork.full (network L gs eps K hp fs) (extend (word L raw)) i.val =
        a • pair (Groups.run gs (profile L (constant fs) (BosRead.fingerprint i.val) false)) := by
  let intoWord (j : Fin (i.val+1)) : Fin (n+2) := ⟨j.val,by have := i.isLt; have := j.isLt; omega⟩
  let token (j : Fin (i.val+1)) := BootSampleInput.prompt raw (intoWord j)
  let x (j : Fin (i.val+1)) := BosProtocol.embed L.base.reader.base (token j)
  have bos (j : Fin (i.val+1)) : token j = .bos ↔ j.val=0 := BootSampleInput.prompt_bos raw (intoWord j)
  obtain ⟨a,ha,reading⟩ := C7R3ReaderPrefix.raw_prefill L eps K (constant fs) hp hK gs 0 token bos
  rw [Prefill.prefill_hidden,CausalNetwork.prefix_eq_full] at reading
  have prefix_eq : CausalNetwork.full (network L gs eps K hp fs) (extend (word L raw)) i.val =
      CausalNetwork.full (network L gs eps K hp fs) (extend x) i.val := by
    apply CausalNetwork.full_causal
    intro j hj
    have short : j < i.val+1 := by omega
    have long : j < n+2 := lt_of_le_of_lt hj i.isLt
    simp only [extend,dif_pos long,dif_pos short]
    rfl
  exact ⟨a,ha,prefix_eq.trans reading⟩

end
end Coconut.G2TerminalTransport

/-! ## The actual input to the final FFN -/

namespace Coconut.G2TerminalTransport
noncomputable section
open CausalNetwork C7SameNetworkBoot C7DeployedLayout
open NoPEExactPathBridge (terminalMid firstLN)
open F4FixedFeedbackSchedule.AppendPrefix (splitCaches)
open Groups (Group)
set_option maxRecDepth 6000
set_option maxHeartbeats 720000
set_option quotPrecheck false

variable {p r t n : ℕ}

/-- The cache passed to each block is the actual component of this pass.
In particular the last block sees the prefix output before either of
its normalizations. -/
theorem terminal_split (last : AttentionBlock.Parameters p 2 p r)
    (bs : Network p 2 p r) (cs : Caches (bs++[last]) t) (x : Phys p) :
    terminalMid last bs cs x =
      firstLN last (splitCaches [last] bs cs).2.1 (pass bs (splitCaches [last] bs cs).1 x).1 := by
  induction bs generalizing x with
  | nil => rfl
  | cons B bs ih => exact ih cs.2 (AttentionBlock.step B cs.1 x).1

variable (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "front" => network L gs eps K hp fs
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "tokens" => word L raw
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed tokens)

/-- Prompt index i reads the token at i after prefilling exactly i tokens. -/
def promptZ (i : Fin (n+2)) : Phys p :=
  let previous := Prefill.prefill bs seed (fun j : Fin i.val => tokens (j.castLE i.isLt.le))
  terminalMid last front previous.caches (tokens i)

/-- Feedback index j starts at the end of prefill. Its input and caches
are taken together from the complete state after j feedback passes. -/
def feedbackZ (j : ℕ) : Phys p := terminalMid last front (state j).caches (state j).hidden

theorem prompt_eq_history (i : Fin (n+2)) :
    let x := AttentionPrefix.extend tokens
    promptZ L gs g eps K hp fs seed raw i =
      terminalMid last front (history bs x i.val) (x i.val) := by
  intro x
  have eq : history bs (AttentionPrefix.extend (fun j : Fin i.val => tokens (j.castLE i.isLt.le))) i.val =
      history bs x i.val := by
    apply history_causal
    intro j hj
    simp [x,AttentionPrefix.extend,hj,lt_trans hj i.isLt]
  have at_i : x i.val = tokens i := by simp [x]
  unfold promptZ
  dsimp only
  rw [Prefill.prefill_caches,eq,at_i]

theorem prompt_value (hK : 0<K) (hD : g.D=0) (i : Fin (n+2)) :
    ∃ a : ℝ, 0<a ∧ proposed g.A (promptZ L gs g eps K hp fs seed raw i) =
      a • Groups.run (gs++[g])
        (BootTransition.profile L (constant fs) (BosRead.fingerprint i.val) false) := by
  rw [prompt_eq_history,NoPEExactPathBridge.terminalMid_history]
  unfold firstLN
  exact proposed_compute L eps K hp gs g hD _ _ _ (raw_row L gs eps K hp hK fs raw i)

private def twins (tail : Network p 2 p r) (j : ℕ) : Prop :=
  let net := BosRead.parameters L.base.reader.base eps K hp ::
    ReaderPadding.initial L.base eps K (constant fs) hp :: tail
  let cs := (Prefill.continueRun net (Prefill.prefill net seed tokens) j).caches
  cs.1 0=cs.1 1 ∧ cs.2.1 0=cs.2.1 1

theorem prefix_heads (j : ℕ) :
    C7R3ReaderPrefix.EqualHeads (L:=L) (eps:=eps) (K:=K) (c:=constant fs) (hp:=hp) (gs:=gs)
      (splitCaches [last] front (state j).caches).1 := by
  have h : twins L eps K hp fs seed raw ((gs++[g]).map (C7R3ReaderPrefix.compute L eps K hp)) j :=
    C7R3ReaderPrefix.real_heads L eps K (constant fs) hp (gs++[g]) seed tokens j
  rw [List.map_append] at h
  exact h

theorem feedback_value (hK : 0<K) (hD : g.D=0) (j : ℕ) (v : Vec p)
    (hv : ∃ a : ℝ, 0<a ∧ (state j).hidden=a • pair v)
    (hr : Initialization.Ready L.base v) (hi : v (Initialization.slot L.base 9)=0) :
    ∃ a : ℝ, 0<a ∧ proposed g.A (feedbackZ L gs g eps K hp fs seed raw j) =
      a • Groups.run (gs++[g]) v := by
  rw [feedbackZ,terminal_split]
  unfold firstLN
  apply proposed_compute L eps K hp gs g hD v
  obtain ⟨a,pos,eq⟩ := hv
  rw [eq]
  exact C7R3ReaderPrefix.idle_tail L eps K (constant fs) hp hK gs _
    (prefix_heads L gs g eps K hp fs seed raw j) v hr hi pos

end
end Coconut.G2TerminalTransport

/-! ## Transport on the physical trajectory -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout G2DeployedParameters C7SameNetworkBoot
open C7R9Network (Program width)
open C7R9Tap (base)
set_option maxRecDepth 7500
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p d r s n : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L) (pr : Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)

local notation "gs" => prefixRows fit pr
local notation "g" => commit fit pr
local notation "go" => run L (rows fit pr) eps K hp fs seed raw
local notation "input" => promptZ L gs g eps K hp fs seed raw
local notation "loop" => feedbackZ L gs g eps K hp fs seed raw

def AtPrompt (i : Fin (n+2)) : Prop := Silent L (proposed (g).A (input i))
def AtFeedback (j : ℕ) : Prop := Silent L (proposed (g).A (loop j))

/-- End time k counts complete feedback passes. In particular k = 0
already includes BOS, all data tokens and EOS. -/
structure Through (k : ℕ) : Prop where
  split : network L (rows fit pr) eps K hp fs =
    network L gs eps K hp fs ++ [C7R3ReaderPrefix.compute L eps K hp g]
  history : History L (rows fit pr) eps K hp fs seed raw
  prompt : ∀ i, AtPrompt fit pr eps K hp fs seed raw i
  feedback : ∀ j<k, AtFeedback fit pr eps K hp fs seed raw j

theorem Through.restrict {k t : ℕ} (w : Through fit pr eps K hp fs seed raw k) (h : t≤k) :
    Through fit pr eps K hp fs seed raw t :=
  ⟨w.split,w.history,w.prompt,fun j hj => w.feedback j (lt_of_lt_of_le hj h)⟩

/-- For this deployed circuit the actual pre-FFN proposal is a positive
multiple of the complete logical update, before the gain and final LN. -/
theorem transport (hK : 0<K) (j : ℕ) (x : Vec p)
    (hx : ∃ a : ℝ, 0<a ∧ (go j).hidden=a • pair x)
    (hr : Initialization.Ready L.base x) (hi : x (Initialization.slot L.base 9)=0) :
    ∃ b : ℝ, 0<b ∧ proposed (g).A (loop j) = b • Groups.run (rows fit pr) x := by
  unfold run at hx
  rw [network_eq] at hx
  have eq := feedback_value L gs g eps K hp fs seed raw hK (commit_D fit pr) j x hx hr hi
  rw [← rows_eq fit pr] at eq
  exact eq

private theorem scales {u v : Vec p} {y : Phys p} (hx : ∃ a : ℝ, 0<a ∧ y=a • pair u)
    (hy : ∃ b : ℝ, 0<b ∧ y=b • pair v) :
    ∃ c : ℝ, 0<c ∧ u=c • v := by
  obtain ⟨a,ha,left⟩ := hx
  obtain ⟨b,hb,right⟩ := hy
  refine ⟨b/a,div_pos hb ha,?_⟩
  funext i
  have eq := congrFun (left.symm.trans right) (.inl i)
  simp only [Pi.smul_apply,smul_eq_mul,pair_inl] at eq ⊢
  field_simp [ha.ne']
  linarith

/-- The output witness can use a different positive unit from the one
at the last FFN. No numerical comparison between the two is required. -/
theorem transport_frame (hK : 0<K) (j : ℕ) {x y : Vec (width d)}
    (hx : ∃ a : ℝ, 0<a ∧ (go j).hidden=a • pair (push (move fit) x))
    (hr : Quiet d x)
    (hy : ∃ a : ℝ, 0<a ∧ (go (j+1)).hidden=a • pair (push (move fit) y)) :
    ∃ b : ℝ, 0<b ∧ proposed (g).A (loop j)=b • push (move fit) y := by
  obtain ⟨ready,off⟩ := idle fit x hr.1 hr.2
  obtain ⟨a,ha,act⟩ := transport fit pr eps K hp fs seed raw hK j _ hx ready off
  have step := physical_step L (rows fit pr) eps K hp fs seed raw hK j _ hx ready off
  obtain ⟨b,hb,eq⟩ := scales step hy
  exact ⟨a*b,mul_pos ha hb,by rw [act,eq,smul_smul]⟩

theorem feedback_silent (hK : 0<K) (j : ℕ) {x y : Vec (width d)}
    (hx : ∃ a : ℝ, 0<a ∧ (go j).hidden=a • pair (push (move fit) x))
    (hr : Quiet d x)
    (hy : ∃ a : ℝ, 0<a ∧ (go (j+1)).hidden=a • pair (push (move fit) y))
    (silent : Silent L (push (move fit) y)) :
    AtFeedback fit pr eps K hp fs seed raw j := by
  obtain ⟨b,hb,eq⟩ := transport_frame fit pr eps K hp fs seed raw hK j hx hr hy
  unfold AtFeedback
  rw [eq]
  exact silent_scale b hb.le silent

end
end Coconut.G2TerminalTransport

/-! ## The two budget programs -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7FixedTrialToRecords C7R9ReadyLayout PostC7BudgetSetup
open G2DeployedParameters (LowIdle)
open C7R9Tap (base)
open Groups (Group)
open FiniteCircuit

/-- The carrier and target boundary slots used by the terminal readout. -/
def BankStatus (d : ℕ) (x : Vec (base d)) : Prop :=
  x (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 ∧
    x (accept d)=0 ∧ x (targetState d 0)=0 ∧ LowIdle d x

private theorem packet_bank (d : ℕ) (v : Vec 13) (one : v 10=1) : BankStatus d (packet d v) :=
  ⟨one,rfl,rfl,G2DeployedParameters.low_packet d v⟩

private theorem status_of_low (d : ℕ) {x y : Vec (base d)} (old : BankStatus d x)
    (equal : ∀ i : Fin (base d), i.val<25 → y i=x i) : BankStatus d y := by
  refine ⟨(equal _ (by decide : (0:ℕ)<25)).trans old.1,
    (equal _ (by decide : (21:ℕ)<25)).trans old.2.1,
    (equal _ (by decide : (24:ℕ)<25)).trans old.2.2.1,?_⟩
  intro i lo hi
  exact (equal _ (show i.val<25 by omega)).trans (old.2.2.2 i lo hi)

/-- The sensor and transfer use the tape image at 205 or higher. At each of
the first 25 positions their complete sweep has identity action on arbitrary data. -/
theorem suffix_low {p : ℕ} (L : BudgetTape.Place p) (x : Vec p) (i : Fin p) (hi : i.val<25) :
    Groups.run (BudgetTape.suffix L) x i=x i := by
  have outside := BudgetTape.no_overlap L i (by omega)
  rw [(BudgetTape.suffix_run L x).2 i outside]
  let y := Groups.eval (BudgetTape.sensor L) x
  have low35 : (L.hdr 35).val=35 := L.low _
  have ne : i≠L.hdr 35 := by intro e; rw [e,low35] at hi; omega
  have same : y i=x i := BudgetTape.sensor_off L x i ne
  change dot (BudgetTape.jumpA L i) y + dot (basis i) (fun j => relu (dot ((BudgetTape.startGroup L).C j) y)) = _
  rw [dot_basis]
  simp [BudgetTape.jumpA,BudgetTape.startGroup,show i.val≠32 by omega,show i.val≠26 by omega,
    show ¬(33 ≤ i.val ∧ i.val≤56) by omega,show ¬(34 ≤ i.val ∧ i.val≤56) by omega,Function.extend,outside,relu,same]

private theorem setup_low (d : ℕ) (room : BudgetTape.Room d) (x : Vec (base d))
    (i : Fin (base d)) (hi : i.val<25) :
    Groups.run (BudgetTape.setupRows d room) x i=x i := by
  rw [BudgetTape.setupRows,Groups.run,Round2Clock.pad_eval,suffix_low _ _ _ hi]
  change dot (basis i) x + dot ((BudgetTape.commitGroup d room).D i) _ = _
  simp [BudgetTape.commitGroup,show ¬(i.val=31 ∨ i.val=58) by omega,
    show i.val≠32 by omega,show i.val≠60 by omega]

theorem outer_low25 (d : ℕ) (a : BudgetTape.SafeRoom d) (x : Vec (base d)) (i : Fin (base d))
    (hi : i.val<25) : BudgetTape.outer d a x i=x i := by
  rw [BudgetTape.outer_low d a x i (by omega),if_neg (by omega),if_neg (by omega)]

/-- The shield's decoder, the setup engine and the final encoder preserve the
same low coordinates individually. The conclusion applies to every sweep. -/
theorem caller_low25 (d : ℕ) (a : BudgetTape.SafeRoom d) (x : Vec (base d)) (i : Fin (base d))
    (hi : i.val<25) : Groups.run (BudgetTape.callerRows d a) x i = x i := by
  rw [BudgetTape.callerRows,Groups.run,Groups.run_append]
  change BudgetTape.outer d a (Groups.run _ (Groups.eval _ x)) i = x i
  rw [outer_low25 _ _ _ _ hi,setup_low _ _ _ _ hi]
  have far (j : Fin 3) : i ≠ BudgetTape.tag d a j := by
    intro e
    have eq : i.val=206+BudgetTape.W+j.val := congrArg Fin.val e
    omega
  change dot ((BudgetTape.decPC d a).A i) x + dot ((BudgetTape.decPC d a).D i) _ = _
  simp [BudgetTape.decPC,show i.val≠26 by omega,show i.val≠31 by omega,
    show i.val≠32 by omega,show i.val≠33 by omega,far]

private theorem bank_trajectory {d r : ℕ} (rows : List (Group (base d) r))
    (v : Vec 13) (one : v 10=1)
    (step : ∀ x i, i.val<25 → Groups.run rows x i=x i) (j : ℕ) :
    BankStatus d (Coupled.logical rows (packet d v) j) := by
  induction j with
  | zero => exact packet_bank d v one
  | succ j ih => exact status_of_low d ih (step _)

theorem suffix_bank (d : ℕ) (room : BudgetTape.Room d) (v : Vec 13) (one : v 10=1) (j : ℕ) :
    BankStatus d (Coupled.logical (BudgetTape.suffix (BudgetTape.place d room)) (packet d v) j) :=
  bank_trajectory _ v one (suffix_low _) j

theorem caller_bank (d : ℕ) (a : BudgetTape.SafeRoom d) (v : Vec 13) (one : v 10=1) (j : ℕ) :
    BankStatus d (Coupled.logical (BudgetTape.callerRows d a) (packet d v) j) :=
  bank_trajectory _ v one (caller_low25 d a) j

theorem cleared_bank (d : ℕ) (v : Vec 13) (one : v 10=1) : BankStatus d (BudgetTape.cleared d v) := by
  apply status_of_low d (packet_bank d v one)
  intro i hi
  simp [BudgetTape.cleared,show i.val≠26 by omega,show ¬33 ≤ i.val by omega]

theorem outer_cleared_bank (d : ℕ) (a : BudgetTape.SafeRoom d) (v : Vec 13) (one : v 10=1) :
    BankStatus d (BudgetTape.outer d a (BudgetTape.cleared d v)) :=
  status_of_low d (cleared_bank d v one) (outer_low25 d a _)

end
end Coconut.G2TerminalTransport

/-! ## Protected instructions in the caller -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7FixedTrialToRecords C7R9ReadyLayout PostC7BudgetSetup FiniteCircuit
open C7R9Tap (base)
open Groups (Group)

def Protected (d : ℕ) (i : Fin (base d)) : Prop :=
  i.val=0 ∨ (10 ≤ i.val ∧ i.val≤14) ∨ i.val=21 ∨ i.val=24

/-- A row certificate directly on the two output coefficient matrices. -/
def Static (d : ℕ) {r : ℕ} (gs : List (Group (base d) r)) : Prop :=
  ∀ g ∈ gs, ∀ i, Protected d i → g.A i=basis i ∧ g.D i=0

/-- A library routine may alternatively certify its entire input domain. -/
def Preserves (d : ℕ) {r : ℕ} (gs : List (Group (base d) r)) : Prop :=
  ∀ (x : Vec (base d)) i, Protected d i → Groups.run gs x i=x i

theorem static_preserves {d r : ℕ} {gs : List (Group (base d) r)}
    (h : Static d gs) : Preserves d gs := by
  induction gs with
  | nil => exact fun _ _ _ => rfl
  | cons g gs ih =>
    have tail := ih (fun a ha i hi => h a (List.mem_cons_of_mem _ ha) i hi)
    intro x i hi
    rw [Groups.run,tail _ i hi]
    obtain ⟨A,D⟩ := h g List.mem_cons_self i hi
    change dot (g.A i) x + dot (g.D i) _ = _
    rw [A,D,dot_basis,dot_zero,add_zero]

theorem preserves_append {d r : ℕ} {g h : List (Group (base d) r)}
    (hg : Preserves d g) (hh : Preserves d h) : Preserves d (g++h) := by
  intro x i hi
  rw [Groups.run_append,hh _ i hi,hg _ i hi]

/-- A fixed implementation agrees on the actual incoming vector with a
certified row program. The witness may have a different neuron count. -/
def Step (d : ℕ) (x y : Vec (base d)) : Prop :=
  ∃ (r : ℕ) (gs : List (Group (base d) r)), Preserves d gs ∧ y=Groups.run gs x

theorem step_of_static {d r : ℕ} (gs : List (Group (base d) r)) (h : Static d gs)
    (x y : Vec (base d)) (execution : y=Groups.run gs x) : Step d x y :=
  ⟨r,gs,static_preserves h,execution⟩

theorem Step.status {d : ℕ} {x y : Vec (base d)} (h : Step d x y) (hx : BankStatus d x) :
    BankStatus d y := by
  obtain ⟨_,gs,keep,rfl⟩ := h
  refine ⟨(keep x _ (Or.inl rfl)).trans hx.1,
    (keep x _ (Or.inr (Or.inr (Or.inl rfl)))).trans hx.2.1,
    (keep x _ (Or.inr (Or.inr (Or.inr rfl)))).trans hx.2.2.1,?_⟩
  intro i lo hi
  exact (keep x _ (Or.inr (Or.inl ⟨lo,hi⟩))).trans (hx.2.2.2 i lo hi)

/-- Consecutive segments may be certified by different component row tables. -/
def Certified (d : ℕ) (f : ℕ → Vec (base d)) (start count : ℕ) : Prop :=
  ∀ j<count, Step d (f (start+j)) (f (start+j+1))

theorem certified_append {d : ℕ} {f : ℕ → Vec (base d)} {t k l : ℕ}
    (left : Certified d f t k) (right : Certified d f (t+k) l) : Certified d f t (k+l) := by
  intro i hi
  by_cases h : i<k
  · exact left i h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    simpa only [Nat.add_assoc t k j] using right j (by omega)

theorem legal_prefix (d : ℕ) {r : ℕ} (next : List (Group (base d) r)) (v : Vec 13)
    (one : v 10=1) (k : ℕ)
    (evidence : ∀ j<k, Step d (Coupled.logical next (packet d v) j)
      (Coupled.logical next (packet d v) (j+1))) :
    ∀ j≤k, BankStatus d (Coupled.logical next (packet d v) j) := by
  intro j hj
  induction j with
  | zero => exact ⟨one,rfl,rfl,G2DeployedParameters.low_packet d v⟩
  | succ j ih => exact (evidence j (by omega)).status (ih (by omega))

private theorem below {d : ℕ} {i : Fin (base d)} (h : Protected d i) : i.val<25 := by
  unfold Protected at h
  omega

theorem suffix_preserves (d : ℕ) (room : BudgetTape.Room d) :
    Preserves d (BudgetTape.suffix (BudgetTape.place d room)) :=
  fun x i hi => suffix_low _ x i (below hi)

theorem caller_preserves (d : ℕ) (a : BudgetTape.SafeRoom d) :
    Preserves d (BudgetTape.callerRows d a) :=
  fun x i hi => caller_low25 d a x i (below hi)

end
end Coconut.G2TerminalTransport

/-! ## From prefill to the released packet -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "stage" => C7R9Bridge.stage P work m n fs
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "sample" => Fin.append (Coupled.logical gs v₀ (t+1)) out
local notation "ex" => Execution P work m next fit eps K hp fs old seed raw hf C t b c v z
local notation "upto" => Through fit net eps K hp fs seed raw
local notation "X" => Coupled.logical next (packet d vals)

/-- Unlike an EOS-only assertion this covers the actual proposal at
every raw position, including BOS and the empty word. -/
theorem all_prompt (hK : 0<K) (i : Fin (n+2)) :
    AtPrompt fit net eps K hp fs seed raw i := by
  obtain ⟨x,unit,init⟩ := boot_encoded P work m next (BosRead.fingerprint i.val) fs
  obtain ⟨a,pos,eq⟩ := prompt_value L (prefixRows fit net) (commit fit net) eps K hp fs
    seed raw hK (commit_D fit net) i
  rw [← rows_eq fit net,rows_boot,init] at eq
  unfold AtPrompt
  rw [eq]
  exact silent_scale a pos.le (silent_encoded fit _ _ _ unit)

/-- Count a pass by its output. The pass with feedback input t latches the
two payloads. The pass with input t+1 releases the caller packet. -/
theorem released (hK : 0<K) (e : ex) : upto (t+2) := by
  refine ⟨network_eq fit net eps K hp fs,e.history,all_prompt hK,?_⟩
  intro j hj
  by_cases lt : j<t
  · exact feedback_silent fit net eps K hp fs seed raw hK j (e.prior j lt.le).2
      (quiet_encoded _ _ _) (e.prior (j+1) lt).2
      (silent_encoded fit u (stage (j+1)) 0 (C7R9Bridge.carrier P work m fs hf _))
  rcases (show j=t ∨ j=t+1 by omega) with eq|eq <;> subst j
  · have one : (sample) u=1 :=
      (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one P work m fs hf _)
    exact feedback_silent fit net eps K hp fs seed raw hK _ (e.prior _ le_rfl).2
      (quiet_encoded _ _ _) e.readFrame.2 (silent_encoded fit u sample 1 one)
  · exact feedback_silent fit net eps K hp fs seed raw hK _ e.readFrame.2
      (quiet_encoded _ _ _) e.released.2 (silent_packet fit vals rfl)

/-- Project each legal caller pass from the original release. No cache is
reinitialized when moving from one program region to the next. -/
private theorem lift_bank (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j<k, Live d (X j)) (bank : ∀ j≤k, BankStatus d (X j)) :
    upto (t+2+k) := by
  have prior := released hK e
  have both (j : ℕ) (hj : j≤k) := e.follow_idle hK j
    (fun i hi => live i (hi.trans_le hj))
    (fun i hi => (bank i (hi.le.trans hj)).2.2.2)
  refine ⟨prior.split,prior.history,prior.prompt,?_⟩
  intro j hj
  by_cases early : j<t+2
  · exact prior.feedback j early
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp early)
  have hi : i<k := by omega
  have ready := live i hi
  obtain ⟨unit,zero,target,_⟩ := bank (i+1) hi
  exact feedback_silent fit net eps K hp fs seed raw hK (t+2+i) (both i hi.le).2
    (quiet_stored d _ 0 ready.ready ready.idle) (both (i+1) hi).2
    (silent_stored fit (X (i+1)) 0 (by rw [unit]; norm_num) zero target)

/-- On each step the active routine is identified on the whole actual
input. Its matrix certificate or global action can be checked separately.
Neither the terminal proposal nor a physical reachability claim is a premise. -/
theorem extend_loading (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j<k, Live d (X j))
    (legal : ∀ j<k, Step d (X j) (X (j+1))) :
    upto (t+2+k) :=
  lift_bank hK e k live (legal_prefix d next vals rfl k legal)

/-- In particular, a library routine with fixed protected rows may run for
any live prefix. This permits the data and machine stacks to change. -/
theorem extend_table (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j<k, Live d (X j)) (keep : Preserves d next) :
    upto (t+2+k) :=
  extend_loading hK e k live (fun _ _ => ⟨s,next,keep,rfl⟩)

/-- Join two successive certified regions on one fixed program, with
no change of clock or KV history at the boundary. -/
theorem extend_segments (hK : 0<K) (e : ex) (k l : ℕ)
    (live : ∀ j<k+l, Live d (X j))
    (left : Certified d X 0 k) (right : Certified d X k l) :
    upto (t+2+(k+l)) := by
  have full := certified_append left (show Certified d X (0+k) l by simpa only [Nat.zero_add] using right)
  apply extend_loading hK e (k+l) live
  intro j hj
  simpa only [Nat.zero_add] using full j hj

end
end Coconut.G2TerminalTransport

/-! ## Allowing inclusive reads -/

namespace Coconut.G2TerminalTransport
noncomputable section
open CausalNetwork C7SameNetworkBoot C7DeployedLayout
open NoPEExactPathBridge (terminalMid firstLN)
open F4FixedFeedbackSchedule.AppendPrefix (splitCaches pass_append)
open Groups (Group)
open private C7R3ReaderPrefix.tail_pass C7R3ReaderPrefix.finish from Coconut.C7FixedTrialToRecords
set_option maxRecDepth 7500
set_option maxHeartbeats 750000
set_option quotPrecheck false

variable {p r n : ℕ}
    (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "front" => network L gs eps K hp fs
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "tokens" => word L raw
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed tokens)
local notation "cache" => (fun j => (splitCaches [last] front (state j).caches).1)

theorem feedback_eq_history (j : ℕ) :
    let x := Prefill.combined bs seed tokens
    feedbackZ L gs g eps K hp fs seed raw j =
      terminalMid last front (CausalNetwork.history bs x (n+2+j)) (x (n+2+j)) := by
  dsimp only [feedbackZ]
  rw [Prefill.continue_caches,Prefill.combined_generated]

/-- This is the second reader's actual output. In particular, the capture
flag and both head observations can change during a certified region. -/
def afterRead (j : ℕ) : Phys p :=
  (AttentionBlock.step (ReaderPadding.initial (r:=r) L.base eps K (constant fs) hp) (cache j).2.1
    (AttentionBlock.step (BosRead.parameters (r:=r) L.base.reader.base eps K hp)
      (cache j).1 (state j).hidden).1).1

private theorem before_linear (j : ℕ) :
    (pass front (cache j) (state j).hidden).1 =
      Groups.runBlocks eps K gs (afterRead L gs g eps K hp fs seed raw j) :=
  C7R3ReaderPrefix.tail_pass L eps K hp gs (cache j).2.2 _

/-- Both the actual input to the final FFN and the fed-back hidden state
use the same inclusive read. There is no idle-clock or idle-query premise. -/
theorem inclusive_value (hK : 0<K) (hD : g.D=0) (j : ℕ) (v : Vec p)
    (read : afterRead L gs g eps K hp fs seed raw j = pair v) :
    let next := Groups.run (gs++[g]) v
    (∃ a : ℝ, 0<a ∧ proposed g.A (feedbackZ L gs g eps K hp fs seed raw j)=a • next) ∧
    (∃ b : ℝ, 0<b ∧ (state (j+1)).hidden=b • pair next) := by
  have pos : 0<p := by have := L.base.room; omega
  have one : (0:ℝ)<1 := zero_lt_one
  have first := before_linear L gs g eps K hp fs seed raw j
  rw [read,← one_smul ℝ (pair v),Groups.runBlocks_pair pos eps K hp hK gs one] at first
  have a := Groups.runScale_pos eps K hp hK gs one v
  dsimp only
  constructor
  · rw [feedbackZ,terminal_split]
    unfold firstLN
    exact proposed_compute L eps K hp gs g hD v _ _ ⟨_,a,first⟩
  · have full : (state (j+1)).hidden =
        (pass [last] (splitCaches [last] front (state j).caches).2
          (pass front (cache j) (state j).hidden).1).1 :=
      (pass_append front [last] (state j).caches (state j).hidden).1
    rw [first] at full
    refine ⟨_,Groups.runScale_pos eps K hp hK [g] a (Groups.run gs v),?_⟩
    rw [Groups.run_append,←Groups.runBlocks_pair pos eps K hp hK [g] a,full]
    exact C7R3ReaderPrefix.finish L eps K hp g _ _

end
end Coconut.G2TerminalTransport

/-! ## Guarded rows on the full layout -/

namespace Coconut.G2TerminalTransport
open C7DeployedLayout FiniteCircuit
variable {p r : ℕ} {L : NoPELayout.Layout p}

/-- These are precisely the row indices used by the initializer and the
target-silence condition. Both parts of each residual update are fixed here. -/
def Guarded (L : NoPELayout.Layout p) {r : ℕ} (rows : List (Groups.Group p r)) : Prop :=
  ∀ g ∈ rows, ∀ i : Fin p, (i.val ≤ 6 ∨ i = entrySlot L 21 ∨ ∃ j, i = targetAt L j) →
    g.A i = basis i ∧ g.D i = 0

theorem guarded_value {rows : List (Groups.Group p r)} (h : Guarded L rows) (x : Vec p)
    (i : Fin p) (hi : i.val ≤ 6 ∨ i = entrySlot L 21 ∨ ∃ j, i = targetAt L j) :
    Groups.run rows x i = x i := by
  induction rows generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have tail : Guarded L gs := fun f hf j hj => h f (List.mem_cons_of_mem _ hf) j hj
    change Groups.run gs (Groups.eval g x) i = _
    rw [ih tail]
    obtain ⟨ha,hd⟩ := h g List.mem_cons_self i hi
    change dot (g.A i) x + dot (g.D i) _ = _
    rw [ha,hd,dot_basis,dot_zero,add_zero]

theorem guarded_step {rows : List (Groups.Group p r)} (h : Guarded L rows) {x : Vec p}
    (hr : Initialization.Ready L.base x) (hs : Silent L x) :
    Initialization.Ready L.base (Groups.run rows x) ∧ Silent L (Groups.run rows x) := by
  have at0 := guarded_value h x (Initialization.slot L.base 0) (Or.inl (by decide : (0:ℕ)≤6))
  have at6 := guarded_value h x (Initialization.slot L.base 6) (Or.inl (by decide : (6:ℕ)≤6))
  refine ⟨⟨fun i hi => (guarded_value h x i (Or.inl (by omega))).trans (hr.1 i hi),
    at6.trans (hr.2.trans at0.symm)⟩,?_,?_,?_⟩
  · rw [at0]; exact hs.1
  · exact fun j => (guarded_value h x _ (Or.inr (Or.inr ⟨j,rfl⟩))).trans (hs.2.1 j)
  · exact (guarded_value h x _ (Or.inr (Or.inl rfl))).trans hs.2.2

theorem reader_add {x : Vec p} (hs : Silent L x) (a : Fin 2 → Vec p) :
    Silent L (x + EosRead.observations L.base.reader a) := by
  have atReader (i : Fin p) (h15 : i.val≠15) (h16 : i.val≠16) :
      (x + EosRead.observations L.base.reader a) i=x i := by
    have n15 : i ≠ EosRead.slot L.base.reader 15 := fun e => h15 (congrArg Fin.val e)
    have n16 : i ≠ EosRead.slot L.base.reader 16 := fun e => h16 (congrArg Fin.val e)
    simp [EosRead.observations,BosRead.unit,n15,n16]
  have at0 := atReader (Initialization.slot L.base 0) (by decide : (0:ℕ)≠15) (by decide : (0:ℕ)≠16)
  refine ⟨?_,?_,?_⟩
  · rw [at0]; exact hs.1
  · intro j
    rw [atReader _ (by change 24+j.val ≠ 15; omega) (by change 24+j.val ≠ 16; omega)]
    exact hs.2.1 j
  · exact (atReader _ (by decide : (21:ℕ)≠15) (by decide : (21:ℕ)≠16)).trans hs.2.2

end Coconut.G2TerminalTransport

/-! ## The active reader and the selected instruction -/

namespace Coconut.G2TerminalTransport
noncomputable section
open CausalNetwork C7SameNetworkBoot C7DeployedLayout
open F4FixedFeedbackSchedule.AppendPrefix (splitCaches)
open Groups (Group)
set_option maxRecDepth 7500
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p r n : ℕ}
    (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "front" => network L gs eps K hp fs
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed (word L raw))
local notation "cache" => (fun j => (splitCaches [last] front (state j).caches).1)

/-- Physical induction invariant at a boundary between consecutive passes. -/
def Initialized {p : ℕ} (L : NoPELayout.Layout p) (w : Phys p) : Prop :=
  ∃ v, w=pair v ∧ Initialization.Ready L.base v ∧ Silent L v

theorem initialized_scale {w : Phys p} {x : Vec p} {a : ℝ} (ha : 0<a)
    (eq : w=a • pair x) (hr : Initialization.Ready L.base x) (hs : Silent L x) :
    Initialized L w :=
  ⟨a • x,by rw [eq,pair_smul],Initialization.ready_smul L.base _ _ hr,silent_scale _ ha.le hs⟩

theorem read_active (hK : 0<K) (j : ℕ) (h : Initialized L (state j).hidden) :
    Initialized L (afterRead L gs g eps K hp fs seed raw j) := by
  obtain ⟨x,eq,hr,hs⟩ := h
  have heads := prefix_heads L gs g eps K hp fs seed raw j
  let u := BosProtocol.gainScale eps K 1 x • x
  have hu : Initialization.Ready L.base u := Initialization.ready_smul L.base _ x hr
  have su : Silent L u := silent_scale _ (BosProtocol.gainScale_pos hp hK zero_lt_one x).le hs
  let B := Initialization.parameters L.base eps K (constant fs) hp
  let a := fun i => attention (B.heads i) ((cache j).2.1 i) (pair u)
  unfold afterRead
  rw [eq,ReaderPadding.bos_step_extra (s:=0),ReadoutFeedback.first_ready _ _ _ hp hK _ heads.1.symm x hr,
    ← pair_smul, ReaderPadding.initial_step_zero]
  change Initialized L (AttentionBlock.finish B (pair u) a)
  rw [InitProtocol.finish_initialized L.base eps K (constant fs) hp hK u hu a]
  exact initialized_scale L (nextScale_pos hp hK _ _ _ zero_lt_one _) rfl
    (InitProtocol.ready_add_observations L.base _ hu a) (reader_add su a)

/-- Identify the active instruction by equality of the complete computed
vector on the actual reader output. Its rows must have the indicated
coefficients independently of this input. -/
def Selected (j : ℕ) : Prop :=
  ∀ x, afterRead L gs g eps K hp fs seed raw j=pair x →
    ∃ (w : ℕ) (code : List (Group p w)), Guarded L code ∧
      Groups.run (gs++[g]) x=Groups.run code x

theorem selected_pass (hK : 0<K) (hD : g.D=0) (j : ℕ)
    (h : Initialized L (state j).hidden) (step : Selected L gs g eps K hp fs seed raw j) :
    Silent L (proposed g.A (feedbackZ L gs g eps K hp fs seed raw j)) ∧
    Initialized L (state (j+1)).hidden := by
  obtain ⟨x,read,hr,hs⟩ := read_active L gs g eps K hp fs seed raw hK j h
  obtain ⟨_,code,guarded,act⟩ := step x read
  obtain ⟨ready,quiet⟩ := guarded_step guarded hr hs
  obtain ⟨⟨a,ha,out⟩,b,hb,next⟩ := inclusive_value L gs g eps K hp fs seed raw hK hD j x read
  rw [act] at out next
  exact ⟨by rw [out]; exact silent_scale _ ha.le quiet,initialized_scale L hb next ready quiet⟩

end
end Coconut.G2TerminalTransport

/-! ## Continuing on the same network -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => data n fs hf b v (c::z)
local notation "ex" => Execution P work m next fit eps K hp fs old seed raw hf C t b c v z
local notation "upto" => Through fit net eps K hp fs seed raw
local notation "X" => Coupled.logical next (packet d vals)

local notation "front" => prefixRows fit net
local notation "last" => commit fit net
local notation "step" => Selected L front last eps K hp fs seed raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw

private theorem active_after (hK : 0<K) (offset : ℕ)
    (prefixProof : upto offset) (init : Initialized L (go offset).hidden) (k : ℕ)
    (actions : ∀ i<k, step (offset+i)) :
    upto (offset+k) ∧ Initialized L (go (offset+k)).hidden := by
  induction k with
  | zero => exact ⟨prefixProof,init⟩
  | succ k ih =>
    obtain ⟨pre,before⟩ := ih (fun i hi => actions i (by omega))
    unfold run at before ⊢
    rw [network_eq] at before ⊢
    obtain ⟨thisPass,after⟩ := selected_pass L front last eps K hp fs seed raw hK
      (commit_D fit net) _ before (actions k (by omega))
    refine ⟨⟨pre.split,pre.history,pre.prompt,?_⟩,after⟩
    intro j hj
    by_cases h : j<offset+k
    · exact pre.feedback j h
    · have eq : j=offset+k := by omega
      subst j
      exact thisPass

/-- Extend from the released packet across actual read, wait or calculation
passes. The only program condition after release concerns the coefficients
and full action of the selected instruction. No validity of a future read
value, idle flag or control trajectory is required. -/
theorem extend_active (hK : 0<K) (e : ex) (k : ℕ)
    (actions : ∀ i<k, step (t+2+i)) :
    upto (t+2+k) ∧ Initialized L (go (t+2+k)).hidden := by
  have init : Initialized L (go (t+2)).hidden := by
    obtain ⟨a,ha,eq⟩ := e.released.2
    have entry := C7R9Handoff.live_entry d vals rfl (C7R9Tap.entry d n fs hf b v (c::z))
    have ready := quiet_stored d (packet d vals) 0 entry.ready entry.idle
    exact initialized_scale L ha eq (idle fit _ ready.1 ready.2).1 (silent_packet fit vals rfl)
  exact active_after hK (t+2) (released hK e) init k actions

/-- Carry the certified caller path into an active suffix. Liveness is
required only through the boundary. It is not a premise for the later
reader or clock passes. -/
theorem extend_from_caller (hK : 0<K) (e : ex) (i : ℕ)
    (live : ∀ j ≤ i, Live d (X j)) (legal : ∀ j < i, Step d (X j) (X (j+1)))
    (k : ℕ) (actions : ∀ j<k, step (t+2+i+j)) :
    upto (t+2+i+k) ∧ Initialized L (go (t+2+i+k)).hidden := by
  have bank := legal_prefix d next vals rfl i legal
  have hl := live i le_rfl
  obtain ⟨a,ha,eq⟩ := (e.follow_idle hK i (fun j hj => live j hj.le)
    (fun j hj => (bank j hj.le).2.2.2)).2
  have ready := quiet_stored d (X i) 0 hl.ready hl.idle
  obtain ⟨one,zero,off,_⟩ := bank i le_rfl
  have silent := silent_stored fit (X i) 0 (by rw [one]; norm_num) zero off
  exact active_after hK (t+2+i) (extend_loading hK e i (fun j hj => live j hj.le) legal)
    (initialized_scale L ha eq (idle fit _ ready.1 ready.2).1 silent) k actions

end
end Coconut.G2TerminalTransport

/-! ## The original budget write -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7FixedTrialToRecords C7DeployedLayout G2DeployedParameters PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open C7R9Network (width Live)
set_option quotPrecheck false
set_option maxRecDepth 9000
set_option maxHeartbeats 1700000

section Word
variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (room : BudgetTape.Room (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (initial : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
    (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "rs" => BudgetTape.suffix (BudgetTape.place d room)
local notation "net" => C7R9Handoff.program D work m rs
local notation "upto" => Through fit net eps K hp P.payloads seed raw
local notation "seen" => BudgetRead D work m room fit eps K hp P initial seed raw t b c v z

/-- Target and acceptance entries stay zero on the budget path through the
same write whose value and register observations are recorded in `BudgetRead`. -/
structure BudgetTransport : Prop where
  release : upto (t+2)
  empty : n=0 → upto (t+3)
  nonempty : 0<n → ∃ k y, seen k y ∧ upto (t+2+(k+1))

variable {D work m room fit eps K hp P initial seed raw t b c v z}

theorem word_transport {C : ℕ} (hK : 0<K)
    (w : WordRun D work m room fit eps K hp P initial seed raw t b c v z C) :
    BudgetTransport D work m room fit eps K hp P initial seed raw t b c v z := by
  refine ⟨released hK w.execution,?_,?_⟩
  · intro _
    apply extend_table hK w.execution 1 _ (suffix_preserves d room)
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    exact C7R9Handoff.live_entry d _ rfl (C7R9Tap.entry d n P.payloads rfl b v (c::z))
  · intro hn
    obtain ⟨k,y,read⟩ := w.nonempty hn
    exact ⟨k,y,read,extend_table hK w.execution (k+1)
      (fun j hj => read.reference.2.2.2.1 j hj.le) (suffix_preserves d room)⟩
end Word

section Dispatch
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

def BudgetAtLayout (m : ℕ) (room : BudgetTape.Room (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs) : Prop :=
  let rs := BudgetTape.suffix (BudgetTape.place (rawWidth q k m+4) room)
  let net := C7R9Handoff.program (ports B) work m rs
  let P := config costs p (groups net) eps
  let K : ℚ := gain eps
  Frozen fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        WordRun (ports B) work m room fit eps K hp P old seed raw t b c v z publicationCoefficient ∧
        BudgetTransport (ports B) work m room fit eps K hp P old seed raw t b c v z ∧
        (2≤n → ∃ tr, Trials B radius m rs fit eps K hp P.payloads seed raw t tr)

def BudgetDispatch : Prop :=
  ∀ (m : ℕ) (room : BudgetTape.Room (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs), BudgetAtLayout prog st pin pout m room L fit eps hp costs

theorem bind_budget (original : G2DeployedParameters.Dispatch prog st pin pout) :
    BudgetDispatch prog st pin pout := by
  intro m room p L fit eps hp costs
  obtain ⟨frozen,words⟩ := original m room L fit eps hp costs
  unfold BudgetAtLayout
  intro rs net P K
  refine ⟨frozen,?_⟩
  intro old seed n raw
  obtain ⟨t,b,c,v,z,w,trials⟩ := words old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  exact ⟨t,b,c,v,z,w,word_transport hK w,trials⟩

/-- Original frozen budget program, including all raw positions, from empty KV. -/
theorem from_budget_kv : BudgetDispatch program entry inputPort outputPort :=
  bind_budget program entry inputPort outputPort G2DeployedParameters.from_empty_kv

end Dispatch
end
end Coconut.G2TerminalTransport

/-! ## Installing the budget and initial round -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords G2DeployedParameters
open C7R9Network (width stored Live)
open PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (old : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "rs" => BudgetTape.callerRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) (stored d x 0) (ref j).hidden (go j).hidden)
local notation "upto" => Through fit net eps K hp fs seed raw
variable (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical rs (packet d vals)
local notation "ex" => Execution D work m rs fit eps K hp fs old seed raw rfl
local notation "digital" => (fun i : Fin 35 => NoPELayout.digital L (i.castLE fit.digital))

/-- The wrapper keeps the internal budget controls off the eight reserved
program addresses. The last pass covered here installs V and round zero. -/
structure Installed (k : ℕ) (y : List Bool) : Prop where
  started : BudgetTape.Started D work m safe eps K hp P.fields P.sigma old raw t k b c v z y
  limit : k+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2
  value : valueLE (true::y).reverse = positionBudget (n+2) P.sigma
  trace : ∀ j≤k+2, same (t+2+j) (X j)
  positive : 0 < (go (t+2+(k+2))).hidden (.inl (Initialization.slot L.base 0))
  cells : ∀ i, reads L (go (t+2+(k+2))).hidden (digital i)
    (if i=24 then Stack.encode (frame (true::y)) else
      if i=26 then Stack.encode (frame []) else packet d vals
        (NoPELayout.digital (C7R9ReadyLayout.layout d) i))
  controls : ∀ j≤k+2, ∀ i : Fin 9, reads L (go (t+2+j)).hidden
    (controlAt L (i.castLE fit.controls)) (if i=8 then 1 else 0)
  registers : ∀ i, reads L (go (t+2+(k+2))).hidden (callerAt fit i) (X (k+2) i)
  budget : reads L (go (t+2+(k+2))).hidden (digital 24) (Stack.encode (frame (true::y)))
  round : reads L (go (t+2+(k+2))).hidden (digital 26) (Stack.encode (frame []))
  terminal : upto (t+2+(k+2))

local notation "installed" => Installed D work m safe fit eps K hp P old seed raw t b c v z

theorem setup_trace {C : ℕ} (hK : 0<K) (e : ex C t b c v z) (hn : 0<n) :
    ∃ k y, installed k y := by
  obtain ⟨_,k,y,limit,value,done,trace,pos,_,cells,registers⟩ :=
    BudgetTape.clocked_start (t:=t) (C:=C) (b:=b) (c:=c) (v:=v) (z:=z) D work m safe fit eps K hp P.fields P.sigma old seed raw
      (rows fit net) hK e.reference e.history (e.follow_preserved hK) hn
  have path := done.2.2.2.2.2.1
  have live (j : ℕ) (hj : j≤k+2) : Live d (X j) := (path j hj).2.1
  have view (j : ℕ) (hj : j≤k+2) := (caller_read fit (X j) 0 (trace j hj)
    (caller_bank d safe vals rfl j).1).2
  refine ⟨k,y,done,limit,value,trace,pos,cells,?_,registers,?_,?_,
    extend_table hK e (k+2) (fun j hj => live j hj.le) (caller_preserves d safe)⟩
  · intro j hj i
    have obs := view j hj (C7R9ReadyLayout.control d i)
    have eq : X j (C7R9ReadyLayout.control d i) = if i=8 then 1 else 0 := (path j hj).2.2.2 i
    have addr : callerAt fit (C7R9ReadyLayout.control d i) =
        controlAt L (i.castLE fit.controls) := Fin.ext (move_control fit i)
    rw [eq,addr] at obs
    exact obs
  · simpa using cells 24
  · simpa using cells 26

/-- Both branches refer to the same clocked table, with an actual
release step even for an empty word. -/
structure Loading (C : ℕ) : Prop where
  execution : ex C t b c v z
  packet : upto (t+2)
  empty : n=0 → same (t+3) (BudgetTape.outer d safe (BudgetTape.cleared d vals)) ∧ upto (t+3)
  cleaned : n=0 →
    0 < (go (t+3)).hidden (.inl (Initialization.slot L.base 0)) ∧
    (∀ i : Fin 9, reads L (go (t+3)).hidden
      (controlAt L (i.castLE fit.controls)) (if i=8 then 1 else 0)) ∧
    (∀ i, reads L (go (t+3)).hidden (digital i) 0) ∧
    ∀ i, reads L (go (t+3)).hidden (callerAt fit i)
      (BudgetTape.outer d safe (BudgetTape.cleared d vals) i)
  nonempty : 0<n → ∃ k y, installed k y

theorem loading {C : ℕ} (hK : 0<K) (e : ex C t b c v z) :
    Loading D work m safe fit eps K hp P old seed raw t b c v z C := by
  refine ⟨e,released hK e,?_,fun hn =>
    (BudgetTape.clocked_empty (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) D work m safe fit eps K hp P.fields P.sigma old seed raw
      (rows fit net) e.history e.first hn).2,setup_trace D work m safe fit eps K hp P old seed raw t b c v z hK e⟩
  intro hn
  have cleared := (BudgetTape.setup_empty D work m safe eps K hp P.fields P.sigma old raw e.reference hn).1
  have live := C7R9Handoff.live_entry d vals rfl (C7R9Tap.entry d n fs rfl b v (c::z))
  refine ⟨e.first.rebase _ cleared,extend_table hK e 1 ?_ (caller_preserves d safe)⟩
  intro j hj
  have zero : j=0 := by omega
  subst j
  exact live

end
end Coconut.G2TerminalTransport

/-! ## Continuation after installation -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords G2DeployedParameters
open C7R9Network (width stored Live)
open PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (old : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "rs" => BudgetTape.callerRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) (stored d x 0) (ref j).hidden (go j).hidden)
local notation "upto" => Through fit net eps K hp fs seed raw
variable (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical rs (packet d vals)
local notation "ex" => Execution D work m rs fit eps K hp fs old seed raw rfl
local notation "digital" => (fun i : Fin 35 => NoPELayout.digital L (i.castLE fit.digital))

/-- Start a conditional extension at the actual budget/round installation.
The installation evidence supplies its entire earlier path and the live
boundary. Only later selected instructions have to be justified. -/
theorem after_install {C k : ℕ} {y : List Bool} (hK : 0<K) (e : ex C t b c v z)
    (record : Installed D work m safe fit eps K hp P old seed raw t b c v z k y)
    (l : ℕ) (actions : ∀ j<l, Selected L (prefixRows fit net) (commit fit net)
      eps K hp fs seed raw (t+2+(k+2)+j)) :
    upto (t+2+(k+2)+l) ∧ Initialized L (go (t+2+(k+2)+l)).hidden :=
  extend_from_caller hK e (k+2) (fun j hj => (record.started.2.2.2.2.2.1 j hj).2.1)
    (fun _ _ => ⟨_,rs,caller_preserves d safe,rfl⟩) l actions

end
end Coconut.G2TerminalTransport

/-! ## Uniform dispatch from the empty cache -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout (Fits Shape rootBound squareLayout square_fits targetAt numbering move)
open G2DeployedParameters (groups gain gain_pos config Costs Plan Frozen Trials CallerDispatch
  WithCaller WiredDispatch)
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody radius rawWidth engineWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R9Network (width)
open PostC7BudgetSetup
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

/-- The physical depth, fields and program are fixed before all words.
The actual caller includes the two control remapping rows. -/
def ForSetup (m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs) : Prop :=
  let rs := BudgetTape.callerRows (rawWidth q k m+4) safe
  let net := C7R9Handoff.program (ports B) work m rs
  let P := config costs p (groups net) eps
  let K : ℚ := gain eps
  Frozen fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        Loading (ports B) work m safe fit eps K hp P old seed raw t b c v z publicationCoefficient ∧
        Charge P n t ∧ (n≤1 → t=ConstantParserPrefixCost.parserTicks P.payloads) ∧
        (2≤n → ∃ tr, Trials B radius m rs fit eps K hp P.payloads seed raw t tr)

theorem specialize (m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs)
    (src : WithCaller prog st pin pout m _ (BudgetTape.callerRows _ safe) L fit eps hp costs) :
    ForSetup prog st pin pout m safe L fit eps hp costs := by
  unfold ForSetup
  intro rs net P K
  refine ⟨src.1,?_⟩
  intro old seed n raw
  obtain ⟨t,b,c,v,z,e,charge,small,long⟩ := src.2 old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  exact ⟨t,b,c,v,z,loading (ports B) work m safe fit eps K hp P old seed raw t b c v z hK e,
    charge,small,long⟩

def SetupDispatch : Prop :=
  ∀ (m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    ForSetup prog st pin pout m safe L fit eps hp costs

theorem setup_dispatch (src : CallerDispatch prog st pin pout) :
    SetupDispatch prog st pin pout :=
  fun m safe _ L fit eps hp costs => specialize prog st pin pout m safe L fit eps hp costs
    (src m _ (BudgetTape.callerRows _ safe) L fit eps hp costs)

theorem from_empty_kv : SetupDispatch program entry inputPort outputPort :=
  setup_dispatch program entry inputPort outputPort G2DeployedParameters.from_empty_kv_with

/-- Reserve three additional inner addresses for the private controls. -/
def shield {mq : ℕ} (a : Plan mq) : Plan mq := {a with padding := 3+a.padding}

theorem shield_safe {mq : ℕ} (a : Plan mq) (q k : ℕ) :
    BudgetTape.SafeRoom (rawWidth q k (shield a).m+4) := by
  apply BudgetTape.safe_of_padding (shield a).m (C7CycleReset.width (engineWidth q k) 7)
  unfold Plan.m shield
  simp only
  omega

def MachineSetup : Prop :=
  ∀ {mq alphabet : ℕ} (M : Machine.Program mq alphabet) (q₀ : Fin mq)
      (plan : Machine.Program mq alphabet → Plan mq) (eps : ℚ) (hp : 0<eps),
    let a := shield (plan M)
    let d := rawWidth q k a.m+4
    let shape := a.shape.withMachine mq alphabet
    ∀ (root : ℕ) (hr : rootBound d shape ≤ root),
      let L := squareLayout d shape root hr
      let fit := square_fits d shape root hr
      L.base.states=mq ∧ (targetAt L (numbering q₀ a.shape a.size q₀)).val=24 ∧
        (∃ e : MachineCircuit.Reg mq alphabet ↪ Fin (root*root),
          ∀ i, NoPELayout.workStart L ≤ (e i).val ∧ ∀ j, e i≠move fit j) ∧
        ForSetup prog st pin pout a.m (shield_safe (plan M) q k) L fit eps hp a.costs

theorem machine_setup (src : WiredDispatch prog st pin pout) :
    MachineSetup prog st pin pout := by
  intro mq alphabet M q₀ plan eps hp a d shape root hr L fit
  have safe := shield_safe (plan M) q k
  obtain ⟨size,first,extra,exec⟩ := src M q₀ (fun x => shield (plan x)) eps hp _
    (BudgetTape.callerRows d safe) root hr
  exact ⟨size,first,extra,specialize prog st pin pout a.m safe L fit eps hp a.costs exec⟩

theorem from_empty_kv_machine : MachineSetup program entry inputPort outputPort :=
  machine_setup program entry inputPort outputPort G2DeployedParameters.from_empty_kv_machine_with

end
end Coconut.G2TerminalTransport

/-! ## The reserved exit address -/

namespace Coconut.G2TerminalTransport

open C7DeployedLayout
variable {p d : ℕ} {L : NoPELayout.Layout p}

/-- The first compiler coordinate of the fixed reference layout. -/
def exitCell (d : ℕ) : Fin (C7R9Tap.base d) :=
  ⟨205,by have := C7R9ReadyLayout.reader_room d; unfold C7R9Tap.base; omega⟩

/-- The first compiler coordinate after relocating the target and caller banks. -/
def exitSlot (L : NoPELayout.Layout p) : Fin p := NoPELayout.firstWork L

theorem exitCell_val (d : ℕ) : (exitCell d).val=205 := rfl

theorem exitSlot_val (L : NoPELayout.Layout p) : (exitSlot L).val=NoPELayout.workStart L := rfl

theorem caller_exit (fit : Fits d L) : callerAt fit (exitCell d)=exitSlot L := by
  apply Fin.ext
  rw [callerAt_val,exitCell_val,exitSlot_val]
  simp [address]

theorem exit_stored (fit : Fits d L) (x : Vec (C7R9Tap.base d)) (z : ℝ) :
    push (move fit) (C7R9Network.stored d x z) (exitSlot L)=x (exitCell d) := by
  rw [←caller_exit fit]
  exact (push_image ..).trans (C7R9Network.lower x z (exitCell d))

theorem encoded_exit {d : ℕ} (u : Fin d) (x : Vec d) : C7R8RestoredReader.encoded u x (exitCell d)=0 :=
  (C7R8RestoredReader.encoded_low u x
    ⟨205,by have := C7R9ReadyLayout.reader_room d; omega⟩).trans (if_neg (by decide : ¬((205:ℕ)=0 ∨ 205=6)))

theorem packet_exit (d : ℕ) (v : Vec 13) : C7R9ReadyLayout.packet d v (exitCell d)=0 :=
  C7R9ReadyLayout.above_clear d v _ (by decide : 56<205)

/-- The exit is beyond the entire fixed header, including the initialization flag. -/
theorem exit_ne_entry (L : NoPELayout.Layout p) (i : Fin 24) : exitSlot L ≠ entrySlot L i := by
  intro eq
  have hi : (NoPELayout.firstWork L).val=i.val := congrArg Fin.val eq
  have := NoPELayout.firstWork_high L
  omega

theorem exit_ne_init (L : NoPELayout.Layout p) :
    exitSlot L ≠ Initialization.slot L.base 6 := exit_ne_entry L 6

theorem exit_ne_target (L : NoPELayout.Layout p) (i : Fin L.base.states) :
    exitSlot L ≠ targetAt L i := by
  intro eq
  have e : (NoPELayout.firstWork L).val=24+i.val := congrArg Fin.val eq
  rw [NoPELayout.firstWork_index] at e
  unfold Initialization.constant at e
  simp only at e
  omega

theorem exit_ne_control (L : NoPELayout.Layout p) (i : Fin L.base.controls) :
    exitSlot L ≠ controlAt L i := by
  intro eq
  have e : (NoPELayout.firstWork L).val=24+L.base.states+i.val := congrArg Fin.val eq
  rw [NoPELayout.firstWork_index] at e
  unfold Initialization.constant at e
  simp only at e
  omega

end Coconut.G2TerminalTransport

/-! ## The actual budget tables preserve the pulse row -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords PostC7BudgetSetup FiniteCircuit
open C7R9Tap (base)

theorem reg_ne_exit (d : ℕ) (a : BudgetTape.Room d) (j : Fin BudgetTape.W) :
    (BudgetTape.place d a).reg j ≠ exitCell d := by
  intro eq
  have bad : 206+j.val=205 := congrArg Fin.val eq
  omega

theorem tag_ne_exit (d : ℕ) (a : BudgetTape.SafeRoom d) (j : Fin 3) :
    BudgetTape.tag d a j ≠ exitCell d := by
  intro eq
  have bad : 206+BudgetTape.W+j.val=205 := congrArg Fin.val eq
  omega

private theorem caller_ne_exit {p d : ℕ} {L : NoPELayout.Layout p}
    (fit : Fits d L) {i : Fin (base d)} (hne : i ≠ exitCell d) :
    callerAt fit i ≠ exitSlot L := by
  rw [← caller_exit fit]
  intro h
  have hv := congrArg (fun j : Fin (C7R9Network.width d) => j.val) ((move fit).injective h)
  exact hne (Fin.ext hv)

theorem caller_reg_ne_exit {p d : ℕ} {L : NoPELayout.Layout p}
    (fit : Fits d L) (a : BudgetTape.Room d) (j : Fin BudgetTape.W) :
    callerAt fit ((BudgetTape.place d a).reg j) ≠ exitSlot L :=
  caller_ne_exit fit (reg_ne_exit d a j)

theorem caller_tag_ne_exit {p d : ℕ} {L : NoPELayout.Layout p}
    (fit : Fits d L) (a : BudgetTape.SafeRoom d) (j : Fin 3) :
    callerAt fit (BudgetTape.tag d a j) ≠ exitSlot L :=
  caller_ne_exit fit (tag_ne_exit d a j)

/-- The concrete tape starts at 206. The fixed sensor, activation and
lifted tape program therefore keep the preceding coordinate on every input. -/
theorem suffix_exit (d : ℕ) (a : BudgetTape.Room d) (x : Vec (base d)) :
    Groups.run (BudgetTape.suffix (BudgetTape.place d a)) x (exitCell d)=x (exitCell d) := by
  let f := BudgetTape.place d a
  let i := exitCell d
  have val : i.val=205 := rfl
  have outside : ¬∃ j, f.reg j=i := fun ⟨j,eq⟩ => reg_ne_exit d a j eq
  rw [(BudgetTape.suffix_run f x).2 _ outside]
  let y := Groups.eval (BudgetTape.sensor f) x
  have other : i≠f.hdr 35 := by
    intro eq
    have bad : (205:ℕ)=35 := congrArg Fin.val eq
    omega
  have same : y i=x i := BudgetTape.sensor_off f x i other
  change dot (BudgetTape.jumpA f i) y + dot (basis i) (fun j => relu (dot ((BudgetTape.startGroup f).C j) y)) = _
  rw [dot_basis]
  change dot (BudgetTape.jumpA f i) y + relu (dot ((BudgetTape.startGroup f).C i) y) = x i
  simp [BudgetTape.jumpA,BudgetTape.startGroup,val,Function.extend,outside,relu,same]

private theorem setup_exit (d : ℕ) (a : BudgetTape.Room d) (x : Vec (base d)) :
    Groups.run (BudgetTape.setupRows d a) x (exitCell d)=x (exitCell d) := by
  rw [BudgetTape.setupRows,Groups.run,Round2Clock.pad_eval,suffix_exit]
  change dot (basis _) x + dot ((BudgetTape.commitGroup d a).D _) _ = _
  have val : (exitCell d).val=205 := rfl
  simp [BudgetTape.commitGroup,val]

theorem caller_exit_kept (d : ℕ) (a : BudgetTape.SafeRoom d) (x : Vec (base d)) :
    Groups.run (BudgetTape.callerRows d a) x (exitCell d)=x (exitCell d) := by
  have val : (exitCell d).val=205 := rfl
  have far (j : Fin 3) : exitCell d≠BudgetTape.tag d a j := (tag_ne_exit d a j).symm
  rw [BudgetTape.callerRows,Groups.run,Groups.run_append]
  change BudgetTape.outer d a (Groups.run _ (Groups.eval _ x)) (exitCell d) = x (exitCell d)
  simp only [BudgetTape.outer_eval,if_neg (far 0),if_neg (far 1),if_neg (far 2),val,
    if_neg (by decide : (205:ℕ)≠33),if_neg (by decide : ¬((205:ℕ)=26 ∨ 205=31 ∨ 205=32))]
  rw [setup_exit]
  change dot ((BudgetTape.decPC d a).A _) x + dot ((BudgetTape.decPC d a).D _) _ = _
  simp [BudgetTape.decPC,val,far]

end
end Coconut.G2TerminalTransport

/-! ## Pairing at the first LayerNorm of the last block -/

namespace Coconut.G2TerminalTransport
noncomputable section
open Groups (Group)
open C7DeployedLayout (network run word)
open C7SameNetworkBoot (constant)
open CausalNetwork
open NoPEExactPathBridge (firstLN terminalMid)
open F4FixedFeedbackSchedule.AppendPrefix (splitCaches)
open private C7R3ReaderPrefix.tail_pass from Coconut.C7FixedTrialToRecords

variable {p r n t : ℕ}
set_option maxRecDepth 6500
set_option maxHeartbeats 750000

/-- Each reader keeps the rails opposite even during an active read. Each
subsequent computation block retains that relation with its actual history. -/
private theorem pass_paired (L : NoPELayout.Layout p) (gs : List (Group p r))
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (hK : 0<K)
    (cs : Caches (network L gs eps K hp fs) t) (x : Vec p) :
    ∃ v, (pass (network L gs eps K hp fs) cs (pair x)).1=pair v := by
  let pos : 0<p := by have := L.base.room; omega
  let first := (AttentionBlock.step (BosRead.parameters (r:=r) L.base.reader.base eps K hp) cs.1 (pair x)).1
  obtain ⟨u,hu⟩ := ReadoutFeedback.first_paired L.base eps K hp hK cs.1 x
  have one : first=pair u := by
    dsimp only [first]
    rw [ReaderPadding.bos_step_extra (s:=0)]
    exact hu
  obtain ⟨v,_,hv⟩ := InitProtocol.step_ready L.base eps K (constant fs) hp hK cs.2.1 u
  change ∃ w, (pass (gs.map (C7R3ReaderPrefix.compute L eps K hp)) cs.2.2
    (AttentionBlock.step (ReaderPadding.initial (r:=r) L.base eps K (constant fs) hp) cs.2.1 first).1).1=pair w
  rw [one,ReaderPadding.initial_step_zero,hv,C7R3ReaderPrefix.tail_pass]
  refine ⟨(Groups.runScale eps K gs 1 v) • Groups.run gs v,?_⟩
  rw [pair_smul,←one_smul ℝ (pair v),Groups.runBlocks_pair pos eps K hp hK gs zero_lt_one]

private theorem terminal_paired (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (hK : 0<K)
    (cs : Caches (network L gs eps K hp fs ++ [C7R3ReaderPrefix.compute L eps K hp g]) t) (x : Vec p) :
    ∃ v, terminalMid (C7R3ReaderPrefix.compute L eps K hp g) (network L gs eps K hp fs) cs (pair x)=pair v := by
  rw [terminal_split]
  obtain ⟨v,h⟩ := pass_paired L gs eps K hp fs hK (splitCaches _ _ cs).1 x
  rw [h]
  refine ⟨scale eps 1 v • v,?_⟩
  unfold firstLN
  rw [compute_mix,add_zero,← one_smul ℝ (pair v),layerNorm_pair (by have := L.base.room; omega),pair_smul]
  rfl

variable (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r) (eps K : ℚ)
    (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)

theorem prompt_paired (hK : 0<K) (i : Fin (n+2)) :
    ∃ v, promptZ L gs g eps K hp fs seed raw i=pair v :=
  terminal_paired L gs g eps K hp fs hK _ (BosProtocol.half L.base.reader.base (BootSampleInput.prompt raw i))

private theorem returned_paired (hK : 0<K) (j : ℕ) :
    ∃ v, (run L gs eps K hp fs seed raw j).hidden = pair v := by
  induction j with
  | zero =>
    obtain ⟨κ,_,h⟩ := C7DeployedLayout.start L gs eps K hp fs seed raw hK
    rw [h,←pair_smul]
    exact ⟨_,rfl⟩
  | succ j ih =>
    obtain ⟨v,h⟩ := ih
    let mid := run L gs eps K hp fs seed raw j
    change ∃ w, (pass _ mid.caches mid.hidden).1=pair w
    change mid.hidden=pair v at h
    rw [h]
    exact pass_paired L gs eps K hp fs hK _ v

theorem feedback_paired (hK : 0<K) (j : ℕ) :
    ∃ v, feedbackZ L gs g eps K hp fs seed raw j=pair v := by
  let front := network L gs eps K hp fs
  let last := C7R3ReaderPrefix.compute L eps K hp g
  let net := front++[last]
  let mid := Prefill.continueRun net (Prefill.prefill net seed (word L raw)) j
  have eq : net = network L (gs++[g]) eps K hp fs := by
    simp [net,front,last,network,C7R3ReaderPrefix.net,List.map_append]
  have paired : ∃ v, mid.hidden=pair v := by
    dsimp only [mid]
    rw [eq]
    exact returned_paired L (gs++[g]) eps K hp fs seed raw hK j
  obtain ⟨v,h⟩ := paired
  change ∃ w, terminalMid last front mid.caches mid.hidden=pair w
  rw [h]
  exact terminal_paired L gs g eps K hp fs hK _ v

end
end Coconut.G2TerminalTransport

/-! ## Quiet paired proposals on a half-open window -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout G2DeployedParameters
open C7R9Network (Program)
set_option maxRecDepth 7500
set_option maxHeartbeats 850000
set_option quotPrecheck false

def QuietPair {p : ℕ} (L : NoPELayout.Layout p) (J : Matrix (Fin p) (Fin p) ℚ) (z : Phys p) : Prop :=
  (Silent L (proposed J z) ∧ proposed J z (exitSlot L)=0) ∧ ∃ v, z=pair v

variable {p d r s n : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L) (pr : Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "gs" => prefixRows fit pr
local notation "g" => commit fit pr
local notation "input" => promptZ L gs g eps K hp fs seed raw
local notation "loop" => feedbackZ L gs g eps K hp fs seed raw

/-- The exit pulse is a writable caller coordinate. A general Through
certificate does not constrain it, so its proofs are recorded separately. -/
structure BeforeExit (k : ℕ) : Prop where
  through : Through fit pr eps K hp fs seed raw k
  positive : 0<K
  rawOff : ∀ i, proposed (g).A (input i) (exitSlot L)=0
  off : ∀ j<k, proposed (g).A (loop j) (exitSlot L)=0

variable {fit pr eps K hp fs seed raw} {k : ℕ}
local notation "cert" => BeforeExit fit pr eps K hp fs seed raw

theorem BeforeExit.atPrompt (w : cert k) (i : Fin (n+2)) : QuietPair L (g).A (input i) :=
  ⟨⟨w.through.prompt i,w.rawOff i⟩,prompt_paired L gs g eps K hp fs seed raw w.positive i⟩

theorem BeforeExit.atFeedback (w : cert k) (j : ℕ) (hj : j<k) : QuietPair L (g).A (loop j) :=
  ⟨⟨w.through.feedback j hj,w.off j hj⟩,feedback_paired L gs g eps K hp fs seed raw w.positive j⟩

theorem BeforeExit.restrict (w : cert k) {l : ℕ} (h : l≤k) : cert l :=
  ⟨w.through.restrict fit pr eps K hp fs seed raw h,w.positive,w.rawOff,
    fun j hj => w.off j (lt_of_lt_of_le hj h)⟩

end
end Coconut.G2TerminalTransport

/-! ## Translating to the absolute row of the old stream -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout G2DeployedParameters NoPEExactPathBridge
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
open Groups (Group)
open C7R9Network (Program)

section Generic
variable {p r : ℕ} (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
    (T : Alphabet (Fin p ⊕ Fin p)) (raw : List Bool)
set_option quotPrecheck false
local notation "front" => network L gs eps K hp fs
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "bits" => (fun i : Fin raw.length => raw.get i)

private theorem native_prompt (token : promptRows T raw (raw.length+2) = word L (fun a : Fin raw.length => raw.get a)) (i : Fin (raw.length+2)) :
    terminalMid last front (stateAt T bs raw i.val).caches (stream T bs raw i.val) =
      promptZ L gs g eps K hp fs 0 bits i := by
  have pre : promptRows T raw i.val =
      (fun j : Fin i.val => word L bits (j.castLE i.isLt.le)) := by
    funext j
    exact congrFun token (j.castLE i.isLt.le)
  rw [state_prompt T bs raw i.isLt.le, pre, stream,
    Prefill.combined_prompt bs 0 (promptRows T raw (raw.length+2)) i, congrFun token i]
  rfl

theorem native_feedback (token : promptRows T raw (raw.length+2) = word L (fun a : Fin raw.length => raw.get a)) (j : ℕ) :
    terminalMid last front (stateAt T bs raw (raw.length+2+j)).caches
        (stream T bs raw (raw.length+2+j)) =
      feedbackZ L gs g eps K hp fs 0 bits j := by
  rw [state_continue, stream, Prefill.combined_generated, token]
  rfl
end Generic

theorem BeforeExit.native {p d r s k : ℕ} {L : NoPELayout.Layout p}
    {fit : Fits d L} {pr : Program d r s} {eps K : ℚ} {hp : 0 < eps}
    {fs : List (List Bool)} (T : Alphabet (Fin p ⊕ Fin p)) (raw : List Bool)
    (w : BeforeExit fit pr eps K hp fs 0 (fun j : Fin raw.length => raw.get j) k)
    (token : promptRows T raw (raw.length+2) = word L (fun j : Fin raw.length => raw.get j))
    (i : ℕ) (hi : i < raw.length+2+k) :
    let front := network L (prefixRows fit pr) eps K hp fs
    let g := commit fit pr
    let last := C7R3ReaderPrefix.compute L eps K hp g
    let bs := front ++ [last]
    QuietPair L g.A (terminalMid last front (stateAt T bs raw i).caches (stream T bs raw i)) := by
  dsimp only
  by_cases before : i < raw.length+2
  · let a : Fin (raw.length+2) := ⟨i, before⟩
    rw [native_prompt L (prefixRows fit pr) (commit fit pr) eps K hp fs T raw token a]
    exact w.atPrompt a
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
    rw [native_feedback L (prefixRows fit pr) (commit fit pr) eps K hp fs T raw token j]
    exact w.atFeedback j (by omega)

end
end Coconut.G2TerminalTransport

/-! ## The rational BOS, binary and EOS alphabet -/

namespace Coconut.G2TerminalTransport
noncomputable section
open T7FirstLower T7FirstLower.Reached
variable {p : ℕ} (L : NoPELayout.Layout p)

def tokenQ (t : BosProtocol.Token) : Fin p ⊕ Fin p → ℚ :=
  let r := L.base.reader.base
  let f : Fin p → ℚ := fun i =>
    (if i = BosRead.slot r 0 then 1 else 0) +
      (if i = BosRead.slot r (BosProtocol.tag t) then 1 else 0)
  Sum.elim f (-f)

theorem lift_tokenQ (t : BosProtocol.Token) :
    liftVec (tokenQ L t) = BosProtocol.embed L.base.reader.base t := by
  funext i
  rcases i with i|i <;>
    by_cases h : i = BosRead.slot L.base.reader.base 0 <;>
    by_cases g : i = BosRead.slot L.base.reader.base (BosProtocol.tag t) <;>
    simp [liftVec,tokenQ,BosProtocol.embed,BosProtocol.half,pair,BosRead.unit,h,g] <;> split_ifs <;> norm_num

def alphabet : Alphabet (Fin p ⊕ Fin p) :=
  ⟨tokenQ L .bos, fun b => tokenQ L (if b then .bit1 else .bit0), tokenQ L .eos⟩

theorem prompt_rows (raw : List Bool) :
    NoPEExactPathBridge.promptRows (alphabet L) raw (raw.length+2) =
      C7DeployedLayout.word L raw.get := by
  funext i
  rcases i with ⟨j,hj⟩
  unfold NoPEExactPathBridge.promptRows C7DeployedLayout.word
  cases j with
  | zero =>
    rw [(BootSampleInput.prompt_bos raw.get _).2 rfl]
    exact lift_tokenQ L .bos
  | succ j =>
    by_cases h : j < raw.length
    · rw [BootSampleInput.prompt_bit raw.get ⟨j,h⟩]
      simpa [Tokens.prompt, List.getElem?_eq_getElem h, Alphabet.tokens, alphabet] using
        lift_tokenQ L (if raw[j] then .bit1 else .bit0)
    · rw [(BootSampleInput.prompt_eos raw.get _).2 (by simp only; omega)]
      simpa [Tokens.prompt, List.getElem?_eq_none (by omega : raw.length ≤ j), Alphabet.tokens, alphabet] using
        lift_tokenQ L .eos

end
end Coconut.G2TerminalTransport

/-! ## Using the native stream without an embedding hypothesis -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout G2DeployedParameters NoPEExactPathBridge
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
set_option quotPrecheck false
variable {p d r s k : ℕ} {L : NoPELayout.Layout p}
    {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0 < eps} {fs : List (List Bool)} (raw : List Bool)
local notation "front" => network L (prefixRows fit pr) eps K hp fs
local notation "g" => commit fit pr
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "input" => (fun i => terminalMid last front
  (stateAt (alphabet L) bs raw i).caches (stream (alphabet L) bs raw i))

/-- Count from BOS, including EOS and exactly k feedback passes.
The token equality is discharged by the rational embedding above. -/
theorem BeforeExit.absolute (w : BeforeExit fit pr eps K hp fs 0 raw.get k)
    (i : ℕ) (hi : i < raw.length+2+k) : QuietPair L (g).A (input i) :=
  w.native (alphabet L) raw (prompt_rows L raw) i hi

/-- At the first excluded pass the same stream realizes the proposal.
This changes the time origin only. No prefill or cache is restarted. -/
theorem BeforeExit.boundary (w : BeforeExit fit pr eps K hp fs 0 raw.get k)
    {y : Vec p} (atExit : ∃ a : ℝ, 0<a ∧
      proposed (g).A (feedbackZ L (prefixRows fit pr) g eps K hp fs 0 raw.get k)=a • y) :
    let z := input (raw.length+2+k)
    (∃ v, z=pair v) ∧ ∃ a : ℝ, 0<a ∧ proposed (g).A z=a • y := by
  dsimp only
  rw [native_feedback L (prefixRows fit pr) g eps K hp fs (alphabet L) raw (prompt_rows L raw) k]
  exact ⟨feedback_paired _ _ _ _ _ _ _ _ _ w.positive _,atExit⟩

end
end Coconut.G2TerminalTransport

/-! ## Protecting the pulse during inclusive reads -/

namespace Coconut.G2TerminalTransport
noncomputable section
open CausalNetwork C7SameNetworkBoot C7DeployedLayout FiniteCircuit
open F4FixedFeedbackSchedule.AppendPrefix (splitCaches)
open Groups (Group)
set_option maxRecDepth 7500
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p r n : ℕ}
    (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "front" => network L gs eps K hp fs
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed (word L raw))
local notation "cache" => (fun j => (splitCaches [last] front (state j).caches).1)

/-- In addition to initialization, the positive rail of the reserved exit is zero. -/
def Primed {p : ℕ} (L : NoPELayout.Layout p) (w : Phys p) : Prop :=
  Initialized L w ∧ w (.inl (exitSlot L))=0

theorem read_primed (hK : 0<K) (j : ℕ) (h : Primed L (state j).hidden) :
    Primed L (afterRead L gs g eps K hp fs seed raw j) := by
  refine ⟨read_active L gs g eps K hp fs seed raw hK j h.1,?_⟩
  obtain ⟨⟨x,eq,hr,_⟩,zero⟩ := h
  rw [eq,pair_inl] at zero
  have heads := prefix_heads L gs g eps K hp fs seed raw j
  let u := BosProtocol.gainScale eps K 1 x • x
  have hu : Initialization.Ready L.base u := Initialization.ready_smul L.base _ x hr
  let B := Initialization.parameters L.base eps K (constant fs) hp
  let a := fun i => attention (B.heads i) ((cache j).2.1 i) (pair u)
  have high : 23 < (exitSlot L).val := by
    change 23 < (NoPELayout.firstWork L).val
    have := NoPELayout.firstWork_high L
    omega
  have outside := InitProtocol.observations_outside L.base a (exitSlot L) (by omega) (by omega)
  unfold afterRead
  rw [eq,ReaderPadding.bos_step_extra (s:=0),ReadoutFeedback.first_ready _ _ _ hp hK _ heads.1.symm x hr,
    ←pair_smul,ReaderPadding.initial_step_zero]
  change AttentionBlock.finish B (pair u) a (.inl (exitSlot L))=0
  rw [InitProtocol.finish_initialized L.base eps K (constant fs) hp hK u hu a]
  simp only [Pi.smul_apply,smul_eq_mul,pair_inl,Pi.add_apply,u,zero,outside,mul_zero,add_zero]

/-- A complete-vector implementation of this pass protects both the initializer
and target registers and the specified exit coefficient row. -/
def Reserved (j : ℕ) : Prop :=
  ∀ x, afterRead L gs g eps K hp fs seed raw j=pair x →
    ∃ (w : ℕ) (code : List (Group p w)), Guarded L code ∧
      (∀ a∈code, a.A (exitSlot L)=basis (exitSlot L) ∧ a.D (exitSlot L)=0) ∧
      Groups.run (gs++[g]) x=Groups.run code x

private theorem reserved_value {s : ℕ} (code : List (Group p s))
    (rows : ∀ a∈code, a.A (exitSlot L)=basis (exitSlot L) ∧ a.D (exitSlot L)=0)
    (x : Vec p) : Groups.run code x (exitSlot L)=x (exitSlot L) := by
  induction code generalizing x with
  | nil => rfl
  | cons g code ih =>
    change Groups.run code (Groups.eval g x) (exitSlot L)=_
    rw [ih (fun a ha => rows a (List.mem_cons_of_mem _ ha))]
    obtain ⟨linear,nonlinear⟩ := rows g List.mem_cons_self
    change dot (g.A (exitSlot L)) x + dot (g.D (exitSlot L)) _ = _
    rw [linear,nonlinear,dot_basis,dot_zero,add_zero]

theorem reserved_pass (hK : 0<K) (hD : g.D=0) (j : ℕ)
    (h : Primed L (state j).hidden) (step : Reserved L gs g eps K hp fs seed raw j) :
    (Silent L (proposed g.A (feedbackZ L gs g eps K hp fs seed raw j)) ∧
      proposed g.A (feedbackZ L gs g eps K hp fs seed raw j) (exitSlot L)=0) ∧
    Primed L (state (j+1)).hidden := by
  obtain ⟨⟨x,read,hr,hs⟩,zero⟩ := read_primed L gs g eps K hp fs seed raw hK j h
  rw [read,pair_inl] at zero
  obtain ⟨_,code,guarded,rows,act⟩ := step x read
  have exit := (reserved_value L code rows x).trans zero
  obtain ⟨ready,quiet⟩ := guarded_step guarded hr hs
  obtain ⟨⟨a,ha,out⟩,b,hb,next⟩ := inclusive_value L gs g eps K hp fs seed raw hK hD j x read
  rw [act] at out next
  exact ⟨⟨by rw [out]; exact silent_scale _ ha.le quiet,by simp only [out,Pi.smul_apply,smul_eq_mul,exit,mul_zero]⟩,
    initialized_scale L hb next ready quiet,by simp only [next,Pi.smul_apply,smul_eq_mul,pair_inl,exit,mul_zero]⟩

end
end Coconut.G2TerminalTransport

/-! ## Silence through the C.7 release -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "stage" => C7R9Bridge.stage P work m n fs
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "sample" => Fin.append (Coupled.logical gs v₀ (t+1)) out
local notation "ex" => Execution P work m next fit eps K hp fs old seed raw hf C t b c v z
local notation "upto" => Through fit net eps K hp fs seed raw
local notation "X" => Coupled.logical next (packet d vals)

local notation "cert" => BeforeExit fit net eps K hp fs seed raw
local notation "J" => (commit fit net).A
local notation "loop" => feedbackZ L (prefixRows fit net) (commit fit net) eps K hp fs seed raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw

theorem prompt_off (hK : 0<K) (i : Fin (n+2)) :
    proposed J (promptZ L (prefixRows fit net) (commit fit net) eps K hp fs seed raw i)
      (exitSlot L)=0 := by
  obtain ⟨x,_,init⟩ := boot_encoded P work m next (BosRead.fingerprint i.val) fs
  obtain ⟨a,_,eq⟩ := prompt_value L (prefixRows fit net) (commit fit net) eps K hp fs
    seed raw hK (commit_D fit net) i
  rw [← rows_eq fit net,rows_boot,init] at eq
  rw [eq,Pi.smul_apply,exit_stored,encoded_exit,smul_zero]

/-- Transfer the exit cell of the actual logical output, including its
positive scale, to the proposal on this pass. -/
theorem exit_at_pass (hK : 0<K) (j : ℕ) {x : Vec (width d)}
    {y : Vec (base d)} {a : ℝ}
    (prior : ∃ c : ℝ, 0<c ∧ (go j).hidden=c • pair (push (move fit) x))
    (idleFrame : Quiet d x)
    (outFrame : ∃ c : ℝ, 0<c ∧ (go (j+1)).hidden=c • pair (push (move fit) (stored d y a))) :
    ∃ c : ℝ, 0<c ∧ proposed J (loop j) = c • push (move fit) (stored d y a) ∧
      proposed J (loop j) (exitSlot L)=c*y (exitCell d) := by
  obtain ⟨c,hc,eq⟩ := transport_frame fit net eps K hp fs seed raw hK j prior idleFrame outFrame
  exact ⟨c,hc,eq,by rw [eq,Pi.smul_apply,smul_eq_mul,exit_stored]⟩

private theorem no_pulse (hK : 0<K) (j : ℕ) {x : Vec (width d)}
    {y : Vec (base d)} {a : ℝ}
    (prior : ∃ c : ℝ, 0<c ∧ (go j).hidden=c • pair (push (move fit) x))
    (idleFrame : Quiet d x)
    (outFrame : ∃ c : ℝ, 0<c ∧ (go (j+1)).hidden=c • pair (push (move fit) (stored d y a)))
    (zero : y (exitCell d)=0) :
    proposed J (loop j) (exitSlot L)=0 := by
  obtain ⟨_,_,_,eq⟩ := exit_at_pass hK j prior idleFrame outFrame
  rw [eq,zero,mul_zero]

theorem before_release (hK : 0<K) (e : ex) : cert (t+2) := by
  refine ⟨released hK e,hK,prompt_off hK,?_⟩
  intro j hj
  by_cases lt : j<t
  · exact no_pulse hK j (e.prior j lt.le).2 (quiet_encoded _ _ _)
      (e.prior (j+1) lt).2 (encoded_exit _ _)
  rcases (show j=t ∨ j=t+1 by omega) with eq|eq <;> subst j
  · exact no_pulse hK _ (e.prior _ le_rfl).2 (quiet_encoded _ _ _)
      e.readFrame.2 (encoded_exit _ _)
  · exact no_pulse hK _ e.readFrame.2 (quiet_encoded _ _ _) e.released.2 (packet_exit d vals)

end
end Coconut.G2TerminalTransport

/-! ## Ordinary instructions before the exit -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option quotPrecheck false

/-- The program selected on the actual input must preserve the protected
rows and the pulse on its full domain. An exit itself is excluded. -/
def Waiting (d : ℕ) (x y : Vec (base d)) : Prop :=
  ∃ (r : ℕ) (code : List (Groups.Group (base d) r)), Preserves d code ∧
    (∀ a, Groups.run code a (exitCell d)=a (exitCell d)) ∧ y=Groups.run code x

theorem Waiting.step {d : ℕ} {x y : Vec (base d)} (h : Waiting d x y) : Step d x y := by
  obtain ⟨_,code,general,_,act⟩ := h
  exact ⟨_,code,general,act⟩

theorem Waiting.read {d : ℕ} {x y : Vec (base d)} (h : Waiting d x y) :
    y (exitCell d)=x (exitCell d) := by
  obtain ⟨_,_,_,keep,rfl⟩ := h
  exact keep x

theorem waiting_caller {d : ℕ} (a : PostC7BudgetSetup.BudgetTape.SafeRoom d)
    {x y : Vec (base d)} (eq : y=Groups.run (PostC7BudgetSetup.BudgetTape.callerRows d a) x) :
    Waiting d x y := ⟨_,_,caller_preserves d a,caller_exit_kept d a,eq⟩

theorem waiting_suffix {d : ℕ} (a : PostC7BudgetSetup.BudgetTape.Room d)
    {x y : Vec (base d)}
    (eq : y=Groups.run (PostC7BudgetSetup.BudgetTape.suffix (PostC7BudgetSetup.BudgetTape.place d a)) x) :
    Waiting d x y := ⟨_,_,suffix_preserves d a,suffix_exit d a,eq⟩

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => data n fs hf b v (c::z)
local notation "ex" => Execution P work m next fit eps K hp fs old seed raw hf C t b c v z
local notation "upto" => Through fit net eps K hp fs seed raw
local notation "X" => Coupled.logical next (packet d vals)

local notation "cert" => BeforeExit fit net eps K hp fs seed raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw

theorem waiting_path (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j<k, Live d (X j)) (steps : ∀ j<k, Waiting d (X j) (X (j+1))) :
    cert (t+2+k) ∧ ∀ j≤k, X j (exitCell d)=0 ∧ BankStatus d (X j) ∧
      (∃ a : ℝ, 0<a ∧ (go (t+2+j)).hidden=a • pair (push (move fit) (stored d (X j) 0))) := by
  have pre := before_release hK e
  have leg := fun j hj => (steps j hj).step
  have bank := legal_prefix d next vals rfl k leg
  have low (j : ℕ) (hj : j≤k) : X j (exitCell d)=0 := by
    induction j with
    | zero => exact packet_exit d vals
    | succ j ih => exact (steps j hj).read.trans (ih (by omega))
  have obs (j : ℕ) (hj : j≤k) := (e.follow_idle hK j
    (fun i hi => live i (hi.trans_le hj)) (fun i hi => (bank i (hi.le.trans hj)).2.2.2)).2
  refine ⟨⟨extend_loading hK e k live leg,hK,pre.rawOff,?_⟩,fun j hj =>
    ⟨low j hj,bank j hj,obs j hj⟩⟩
  intro j hj
  by_cases early : j<t+2
  · exact pre.off j early
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
  have hi : i<k := by omega
  have hl := live i hi
  obtain ⟨_,_,_,eq⟩ := exit_at_pass hK (t+2+i) (obs i hi.le)
    (quiet_stored d _ 0 hl.ready hl.idle) (obs (i+1) hi)
  rw [eq,low _ hi,mul_zero]

theorem before_caller (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j≤k, Live d (X j)) (steps : ∀ j<k, Waiting d (X j) (X (j+1))) :
    cert (t+2+k) ∧ Primed L (go (t+2+k)).hidden := by
  obtain ⟨win,path⟩ := waiting_path hK e k (fun j hj => live j hj.le) steps
  obtain ⟨zero,⟨unit,accept,target,_⟩,a,ha,outEq⟩ := path k le_rfl
  have hl := live k le_rfl
  have ready := quiet_stored d (X k) 0 hl.ready hl.idle
  have silent := silent_stored fit (X k) 0 (by rw [unit]; norm_num) accept target
  refine ⟨win,initialized_scale L ha outEq (idle fit _ ready.1 ready.2).1 silent,?_⟩
  rw [outEq,Pi.smul_apply,pair_inl,exit_stored,zero,smul_zero]

end
end Coconut.G2TerminalTransport

/-! ## The first unrestricted instruction -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => data n fs hf b v (c::z)
local notation "ex" => Execution P work m next fit eps K hp fs old seed raw hf C t b c v z
local notation "upto" => Through fit net eps K hp fs seed raw
local notation "X" => Coupled.logical next (packet d vals)

local notation "cert" => BeforeExit fit net eps K hp fs seed raw
local notation "J" => (commit fit net).A
local notation "loop" => feedbackZ L (prefixRows fit net) (commit fit net) eps K hp fs seed raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw

/-- The first pass beyond a protected prefix is unrestricted on the exit
cell. The proposal is the *entire* translated result of the actual table.
No row protection, idle condition or exit value is required on the output. -/
theorem waiting_output (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j≤k, Live d (X j)) (steps : ∀ j<k, Waiting d (X j) (X (j+1))) :
    cert (t+2+k) ∧ (∃ half, loop (t+2+k)=pair half) ∧
    ∃ a : ℝ, 0<a ∧
      proposed J (loop (t+2+k))=a • push (move fit) (stored d (Groups.run next (X k)) 0) ∧
      proposed J (loop (t+2+k)) (exitSlot L)=a*Groups.run next (X k) (exitCell d) := by
  obtain ⟨win,path⟩ := waiting_path hK e k (fun j hj => live j hj.le) steps
  have hl := live k le_rfl
  have post := (e.follow_idle hK (k+1) (fun i hi => live i (Nat.le_of_lt_succ hi))
    (fun i hi => (path i (Nat.le_of_lt_succ hi)).2.1.2.2.2)).2
  exact ⟨win,feedback_paired _ _ _ _ _ _ _ _ _ hK _,
    exit_at_pass hK (t+2+k) (path k le_rfl).2.2 (quiet_stored d _ 0 hl.ready hl.idle) post⟩

end
end Coconut.G2TerminalTransport

/-! ## Extension on the same cache history -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => data n fs hf b v (c::z)
local notation "ex" => Execution P work m next fit eps K hp fs old seed raw hf C t b c v z
local notation "upto" => Through fit net eps K hp fs seed raw
local notation "X" => Coupled.logical next (packet d vals)

local notation "front" => prefixRows fit net
local notation "last" => commit fit net
local notation "step" => Reserved L front last eps K hp fs seed raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "cert" => BeforeExit fit net eps K hp fs seed raw

/-- The induction carries the actual exit rail. Unlike the earlier single
target condition, the certificate also covers a separate, writable pulse. -/
private theorem carry_reserved (offset : ℕ) (past : cert offset)
    (init : Primed L (go offset).hidden) (k : ℕ) (actions : ∀ i<k, step (offset+i)) :
    cert (offset+k) ∧ Primed L (go (offset+k)).hidden := by
  induction k with
  | zero => exact ⟨past,init⟩
  | succ k ih =>
    obtain ⟨pre,before⟩ := ih (fun i hi => actions i (by omega))
    unfold run at before ⊢
    rw [network_eq] at before ⊢
    obtain ⟨thisPass,after⟩ := reserved_pass L front last eps K hp fs seed raw past.positive
      (commit_D fit net) _ before (actions k (by omega))
    refine ⟨⟨⟨pre.through.split,pre.through.history,pre.through.prompt,?_⟩,
      pre.positive,pre.rawOff,?_⟩,after⟩
    · intro j hj
      by_cases h : j<offset+k
      · exact pre.through.feedback j h
      · have eq : j=offset+k := by omega
        subst j
        exact thisPass.1
    · intro j hj
      by_cases h : j<offset+k
      · exact pre.off j h
      · have eq : j=offset+k := by omega
        subst j
        exact thisPass.2

theorem before_reserved (hK : 0<K) (e : ex) (i : ℕ)
    (live : ∀ j ≤ i, Live d (X j)) (steps : ∀ j < i, Waiting d (X j) (X (j+1)))
    (k : ℕ) (actions : ∀ j<k, step (t+2+i+j)) :
    cert (t+2+i+k) ∧ Primed L (go (t+2+i+k)).hidden := by
  obtain ⟨win,init⟩ := before_caller hK e i live steps
  exact carry_reserved (t+2+i) win init k actions

theorem reserved_from_release (hK : 0<K) (e : ex) (k : ℕ)
    (actions : ∀ j<k, step (t+2+j)) :
    cert (t+2+k) ∧ Primed L (go (t+2+k)).hidden := by
  apply before_reserved hK e 0 _ _ k actions
  · intro i hi
    have eq : i=0 := by omega
    subst i
    exact C7R9Handoff.live_entry d vals rfl (C7R9Tap.entry d n fs hf b v (c::z))
  · intro j hj
    omega

end
end Coconut.G2TerminalTransport

/-! ## The two original setup routines -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7FixedTrialToRecords C7DeployedLayout G2DeployedParameters PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open C7R9Network (width Live)
set_option quotPrecheck false
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {P : G5SharpLoadTime.Program}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
    {C t k : ℕ} {b c : Bool} {v z y : List Bool}
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)

section Caller
variable {safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)}
local notation "rs" => BudgetTape.callerRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "ex" => Execution D work m rs fit eps K hp fs old seed raw rfl C t b c v z
local notation "cert" => BeforeExit fit net eps K hp fs seed raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "installed" => Installed D work m safe fit eps K hp P old seed raw t b c v z
local notation "step" => Reserved L (prefixRows fit net) (commit fit net) eps K hp fs seed raw

/-- All physical proposals have the exit flag off through the installation of
V and round zero. The reached state is ready for a subsequent reserved pass. -/
theorem Installed.before (hK : 0<K) (e : ex) (inst : installed k y) :
    cert (t+2+(k+2)) ∧ Primed L (go (t+2+(k+2))).hidden :=
  before_caller hK e (k+2) (fun j hj => (inst.started.2.2.2.2.2.1 j hj).2.1)
    (fun _ _ => waiting_caller safe rfl)

/-- Continue the very same installed trajectory using the selected physical
instructions on the later reader outputs. -/
theorem Installed.extend (hK : 0<K) (e : ex) (inst : installed k y) (count : ℕ)
    (actions : ∀ j<count, step (t+2+(k+2)+j)) :
    cert (t+2+(k+2)+count) ∧ Primed L (go (t+2+(k+2)+count)).hidden :=
  before_reserved hK e (k+2) (fun j hj => (inst.started.2.2.2.2.2.1 j hj).2.1)
    (fun _ _ => waiting_caller safe rfl) count actions

theorem Loading.before (hK : 0<K)
    (load : Loading D work m safe fit eps K hp P old seed raw t b c v z C) :
    cert (t+2) ∧ (n=0 → cert (t+3)) ∧
    (0<n → ∃ k y, installed k y ∧ cert (t+2+(k+2))) := by
  refine ⟨before_release hK load.execution,?_,?_⟩
  · intro _
    apply (waiting_path hK load.execution 1 _ (fun _ _ => waiting_caller safe rfl)).1
    intro j hj
    have zero : j=0 := by omega
    subst j
    exact C7R9Handoff.live_entry d vals rfl (C7R9Tap.entry d n fs rfl b v (c::z))
  · intro hn
    obtain ⟨k,y,inst⟩ := load.nonempty hn
    exact ⟨k,y,inst,(inst.before hK load.execution).1⟩
end Caller

section Budget
variable {room : BudgetTape.Room (C7R4CommonRead.w m q+4)}
local notation "rs" => BudgetTape.suffix (BudgetTape.place d room)
local notation "net" => C7R9Handoff.program D work m rs
local notation "cert" => BeforeExit fit net eps K hp P.payloads seed raw
local notation "seen" => BudgetRead D work m room fit eps K hp P old seed raw t b c v z

/-- The original budget suffix has the same pre-exit guarantee through the
pass that writes the budget read by the caller. -/
theorem budget_before (hK : 0<K)
    (w : WordRun D work m room fit eps K hp P old seed raw t b c v z C) :
    cert (t+2) ∧ (n=0 → cert (t+3)) ∧
    (0<n → ∃ k y, seen k y ∧ cert (t+2+(k+1))) := by
  refine ⟨before_release hK w.execution,?_,?_⟩
  · intro _
    apply (waiting_path hK w.execution 1 _ (fun _ _ => waiting_suffix room rfl)).1
    intro j hj
    have zero : j=0 := by omega
    subst j
    exact C7R9Handoff.live_entry d vals rfl (C7R9Tap.entry d n fs rfl b v (c::z))
  · intro hn
    obtain ⟨k,y,read⟩ := w.nonempty hn
    exact ⟨k,y,read,(waiting_path hK w.execution (k+1)
      (fun j hj => read.reference.2.2.2.1 j hj.le) (fun _ _ => waiting_suffix room rfl)).1⟩
end Budget

end
end Coconut.G2TerminalTransport

/-! ## A cleared loading bank with the pulse raised -/

namespace Coconut.G2TerminalTransport
noncomputable section
open PostC7BudgetSetup C7FixedTrialToRecords
open C7R9Tap (base)
open C7R9ReadyLayout (control)

def flare (d : ℕ) : Vec (base d) := fun i =>
  if i.val=0 ∨ i.val=6 ∨ i.val=205 then 1 else 0

private theorem flare_small (d : ℕ) (i : Fin (base d)) :
    flare d i ∈ Set.Icc (0:ℝ) 1 := by
  unfold flare; split <;> norm_num

private theorem flare_reg (d : ℕ) (room : BudgetTape.Room d) (j : Fin BudgetTape.W) :
    flare d ((BudgetTape.place d room).reg j)=0 := by
  unfold flare
  apply if_neg
  change ¬(206+j.val=0 ∨ 206+j.val=6 ∨ 206+j.val=205)
  omega

private theorem flare_tag (d : ℕ) (a : BudgetTape.SafeRoom d) (j : Fin 3) :
    flare d (BudgetTape.tag d a j)=0 := by
  unfold flare
  apply if_neg
  change ¬(206+BudgetTape.W+j.val=0 ∨ 206+BudgetTape.W+j.val=6 ∨ 206+BudgetTape.W+j.val=205)
  omega

private theorem flare_pc (d : ℕ) (j : Fin 9) : flare d (control d j)=0 := by
  unfold flare
  apply if_neg
  change ¬(25+j.val=0 ∨ 25+j.val=6 ∨ 25+j.val=205)
  omega

private theorem outer_flare (d : ℕ) (a : BudgetTape.SafeRoom d) :
    BudgetTape.outer d a (flare d)=flare d := by
  funext i
  rw [BudgetTape.outer_eval]
  split_ifs with tag0 tag1 tag2 at33 atPC
  · rw [tag0,flare_pc,flare_tag]
  · rw [tag1,flare_pc,flare_tag]
  · rw [tag2,flare_pc,flare_tag]
  · simp only [flare_pc,zero_add]
    simp [flare,at33]
  · unfold flare
    rw [if_neg (by omega)]
  · rfl

private theorem suffix_flare (d : ℕ) (room : BudgetTape.Room d) :
    Groups.run (BudgetTape.suffix (BudgetTape.place d room)) (flare d)=flare d := by
  let f := BudgetTape.place d room
  let x := flare d
  have hu : x (f.hdr 0)=1 := rfl
  have sense : BudgetTape.sense (x (f.hdr 7))=0 := by
    change BudgetTape.sense 0=0
    norm_num [BudgetTape.sense,relu]
  have dormant : BudgetTape.kick f x ∘ f.reg = 0 := by
    funext j
    change BudgetTape.kick f x (f.reg j)=0
    rw [BudgetTape.kick_in f x hu,show x (f.reg j)=0 from flare_reg d room j,sense,show x (f.hdr 33)=0 from rfl]
    have small := (BudgetTape.inlet_box f x hu (flare_small d) j).2
    rw [zero_add,add_zero,sub_zero,relu_of_nonpos (sub_nonpos.mpr small)]
  obtain ⟨active,off⟩ := BudgetTape.suffix_run f x
  rw [dormant,Coupled.run_zero] at active
  funext i
  by_cases hit : ∃ j, f.reg j=i
  · obtain ⟨j,rfl⟩ := hit
    exact (congrFun active j).trans (flare_reg d room j).symm
  · rw [off i hit,BudgetTape.kick_out f x hu (by rfl) sense.ge i hit]
    unfold BudgetTape.outside
    simp only [sense,show x (f.hdr 33)=0 from rfl,add_zero,sub_zero]
    by_cases at33 : i.val=33
    · simp [at33,x,flare]
    · have nonneg := (flare_small d i).1
      simp [at33,relu_of_nonneg (show 0≤x i from nonneg)]
      rfl

/-- After the pulse and cleanup, the existing caller table leaves the whole
three-coordinate flare unchanged, including all tape and shield registers. -/
theorem caller_flare (d : ℕ) (a : BudgetTape.SafeRoom d) :
    Groups.run (BudgetTape.callerRows d a) (flare d)=flare d := by
  have decode := BudgetTape.roundtrip d a (flare d) (flare_tag d a)
  rw [outer_flare] at decode
  have off := BudgetTape.commit_off d a.room (flare d)
    (by rw [flare_reg]; change (0:ℝ)+0≤1; norm_num) (by rfl) (flare_small d _).2
  rw [BudgetTape.callerRows,Groups.run,decode,Groups.run_append,off,suffix_flare]
  exact outer_flare d a

end
end Coconut.G2TerminalTransport

/-! ## Relocating the entire exit vector -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout
variable {p d : ℕ} {L : NoPELayout.Layout p}

/-- The full logical half at a normalized exit pulse. -/
def marker (L : NoPELayout.Layout p) : Vec p := fun i =>
  if i=Initialization.slot L.base 0 ∨ i=entrySlot L 6 ∨ i=exitSlot L then 1 else 0

theorem marker_carrier (L : NoPELayout.Layout p) : marker L (Initialization.slot L.base 0)=1 := by
  simp [marker]

theorem marker_flag (L : NoPELayout.Layout p) : marker L (entrySlot L 6)=1 := by simp [marker]

theorem marker_exit (L : NoPELayout.Layout p) : marker L (exitSlot L)=1 := by simp [marker]

theorem marker_off (L : NoPELayout.Layout p) (i : Fin p) (h0 : i≠Initialization.slot L.base 0)
    (h6 : i≠entrySlot L 6) (he : i≠exitSlot L) : marker L i=0 := by
  simp [marker,h0,h6,he]

theorem marker_bounded (L : NoPELayout.Layout p) (i : Fin p) : |marker L i|≤1 := by
  unfold marker
  split <;> norm_num

theorem marker_target (L : NoPELayout.Layout p) (i : Fin L.base.states) : marker L (targetAt L i)=0 := by
  apply marker_off _ _ _ _ (exit_ne_target L i).symm
  all_goals intro e; have h := congrArg Fin.val e
  · change 24+i.val=0 at h; omega
  · change 24+i.val=6 at h; omega

theorem marker_control (L : NoPELayout.Layout p) (i : Fin L.base.controls) : marker L (controlAt L i)=0 := by
  apply marker_off _ _ _ _ (exit_ne_control L i).symm
  all_goals intro e; have h := congrArg Fin.val e
  · change 24+L.base.states+i.val=0 at h; omega
  · change 24+L.base.states+i.val=6 at h; omega

private theorem marker_header (L : NoPELayout.Layout p) (i : Fin 24) (h0 : i.val≠0) (h6 : i.val≠6) :
    marker L (entrySlot L i)=0 :=
  marker_off _ _ (fun e => h0 (congrArg Fin.val e)) (fun e => h6 (congrArg Fin.val e))
    (exit_ne_entry L i).symm

theorem marker_accept (L : NoPELayout.Layout p) : marker L (entrySlot L 21)=0 :=
  marker_header L 21 (by decide) (by decide)

theorem marker_left (L : NoPELayout.Layout p) : marker L (entrySlot L 22)=0 :=
  marker_header L 22 (by decide) (by decide)

theorem marker_right (L : NoPELayout.Layout p) : marker L (entrySlot L 23)=0 :=
  marker_header L 23 (by decide) (by decide)

/-- The pulse has no contributions from the reference scratch banks or from
the additional target and control coordinates introduced by deployment. -/
theorem flare_image (fit : Fits d L) :
    push (move fit) (C7R9Network.stored d (flare d) 0) = marker L := by
  let a := C7R9ReadyLayout.fixedSlot d 0
  let b := C7R9ReadyLayout.fixedSlot d 6
  let c := exitCell d
  let old := C7R9Network.stored d (flare d) 0
  have ma : callerAt fit a=Initialization.slot L.base 0 := moved_carrier fit
  have mb : callerAt fit b=entrySlot L 6 := Fin.ext (move_fixed fit 6)
  have mc : callerAt fit c=exitSlot L := caller_exit fit
  have read (j : Fin (C7R9Tap.base d)) : push (move fit) old (callerAt fit j)=flare d j :=
    (push_image ..).trans (C7R9Network.lower (flare d) 0 j)
  have supp (k : Fin (C7R9Network.width d)) :
      old k≠0 → k=C7R9FullLayout.lift d a ∨ k=C7R9FullLayout.lift d b ∨ k=C7R9FullLayout.lift d c := by
    refine Fin.addCases (m:=C7R9Tap.base d) (n:=C7R9FullLayout.extra d) ?_ ?_ k
    · intro j nz
      have hj : flare d j≠0 := fun e => nz ((C7R9Network.lower (flare d) 0 j).trans e)
      by_cases on_ : j.val=0 ∨ j.val=6 ∨ j.val=205
      · rcases on_ with h|h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      exact (hj (if_neg on_)).elim
    · intro j nz
      apply False.elim (nz ?_)
      rw [show old = Fin.append (flare d) 0 from C7R9Network.no_scratch _]
      exact Fin.append_right ..
  funext i
  by_cases live : i=Initialization.slot L.base 0 ∨ i=entrySlot L 6 ∨ i=exitSlot L
  · rcases live with rfl|rfl|rfl
    · rw [marker_carrier,←ma,read]; rfl
    · rw [marker_flag,←mb,read]; rfl
    · rw [marker_exit,←mc,read]; rfl
  rw [marker,if_neg live]
  by_cases inside : ∃ k, move fit k=i
  · obtain ⟨k,rfl⟩ := inside
    rw [push_image]
    by_contra nz
    rcases supp k nz with rfl|rfl|rfl
    · exact live (Or.inl ma)
    · exact live (Or.inr (Or.inl mb))
    · exact live (Or.inr (Or.inr mc))
  exact push_off _ _ _ inside

end
end Coconut.G2TerminalTransport

/-! ## An old-control-selected pulse before the budget program -/

namespace Coconut.G2TerminalTransport
noncomputable section

open C7FixedTrialToRecords PostC7BudgetSetup FiniteCircuit
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot packet)

private def pulseUnit (d : ℕ) : Fin (base d + BudgetTape.H) :=
  (fixedSlot d 0).castAdd BudgetTape.H

/-- Test both the caller's old external control and its private empty-exit tag. -/
def pulseRow (d : ℕ) (a : BudgetTape.SafeRoom d) :
    Groups.Group (base d) (base d + BudgetTape.H) where
  A i := if i=exitCell d then 0 else basis i
  C j := if j=pulseUnit d then
    basis (control d 8) + basis (BudgetTape.tag d a 0) - basis (fixedSlot d 0)
    else 0
  D i := if i=exitCell d then basis (pulseUnit d) else 0

theorem pulse_at (d : ℕ) (a : BudgetTape.SafeRoom d) (x : Vec (base d)) :
    Groups.eval (pulseRow d a) x (exitCell d) =
      relu (x (control d 8) + x (BudgetTape.tag d a 0) - x (fixedSlot d 0)) := by
  change dot ((pulseRow d a).A _) x + dot ((pulseRow d a).D _)
    (fun j => relu (dot ((pulseRow d a).C j) x)) = _
  simp [pulseRow]

theorem pulse_off (d : ℕ) (a : BudgetTape.SafeRoom d) (x : Vec (base d))
    (i : Fin (base d)) (hi : i≠exitCell d) : Groups.eval (pulseRow d a) x i = x i := by
  change dot ((pulseRow d a).A _) x + dot ((pulseRow d a).D _) _ = _
  simp [pulseRow,hi]

private def retained {d : ℕ} (i : Fin (base d)) : Prop :=
  i.val=0 ∨ i.val=6 ∨ i.val=22 ∨ i.val=23 ∨ i.val=205

private instance {d : ℕ} (i : Fin (base d)) : Decidable (retained i) := by
  unfold retained
  infer_instance

/-- A raised exit clears all nonnegative transient coordinates in the same sweep. -/
def trimRow (d : ℕ) : Groups.Group (base d) (base d + BudgetTape.H) where
  A i := basis i
  C := Fin.append (fun i => basis i + basis (exitCell d) - basis (fixedSlot d 0)) 0
  D i := if retained i then 0 else -basis (i.castAdd BudgetTape.H)

private theorem trim_eval (d : ℕ) (x : Vec (base d)) (i : Fin (base d)) :
    Groups.eval (trimRow d) x i =
      if retained i then x i else x i - relu (x i + x (exitCell d) - x (fixedSlot d 0)) := by
  change dot ((trimRow d).A i) x + dot ((trimRow d).D i) (fun j => relu (dot ((trimRow d).C j) x)) = _
  by_cases h : retained i <;> simp [trimRow,h,sub_eq_add_neg]

private theorem trim_quiet (d : ℕ) (x : Vec (base d)) (hz : x (exitCell d)=0)
    (hu : x (fixedSlot d 0)=1) (box : ∀ i, |x i|≤1) : Groups.eval (trimRow d) x=x := by
  funext i
  have hi := (le_abs_self (x i)).trans (box i)
  simp [trim_eval,hz,hu,relu_of_nonpos (sub_nonpos.mpr hi)]

def armedRows (d : ℕ) (a : BudgetTape.SafeRoom d) :=
  pulseRow d a :: trimRow d :: BudgetTape.callerRows d a

theorem armed_wait (d : ℕ) (a : BudgetTape.SafeRoom d) (x : Vec (base d))
    (h0 : x (exitCell d)=0) (h8 : x (control d 8)=1)
    (ht : x (BudgetTape.tag d a 0)=0) (unit : x (fixedSlot d 0)=1) (box : ∀ i, |x i|≤1) :
    Groups.run (armedRows d a) x = Groups.run (BudgetTape.callerRows d a) x := by
  have eq : Groups.eval (pulseRow d a) x=x := by
    funext i
    by_cases hi : i=exitCell d
    · subst i
      rw [pulse_at,h8,ht,unit,h0]
      norm_num [relu]
    · exact pulse_off d a x i hi
  rw [armedRows,Groups.run,eq,Groups.run,trim_quiet _ _ h0 unit box]

theorem armed_first (d : ℕ) (a : BudgetTape.SafeRoom d) (v : Vec 13) (one : v 10=1)
    (orig : C7R9ReadyLayout.Ordinary d (packet d v)) :
    Groups.run (armedRows d a) (packet d v) =
      Groups.run (BudgetTape.callerRows d a) (packet d v) := by
  exact armed_wait d a _ (packet_exit d v) (by simpa using C7R9ReadyLayout.one_hot d v one 8)
    (BudgetTape.free_packet d a v 0) one (fun i => (abs_of_nonneg (orig.bounded i).1).le.trans (orig.bounded i).2)

private theorem pulse_cleared_exit (d : ℕ) (a : BudgetTape.SafeRoom d) (v : Vec 13) (one : v 10=1) :
    Groups.eval (pulseRow d a) (BudgetTape.outer d a (BudgetTape.cleared d v)) (exitCell d)=1 := by
  let x := BudgetTape.outer d a (BudgetTape.cleared d v)
  have pc : BudgetTape.LocalPC d (BudgetTape.cleared d v) :=
    ⟨1,Or.inl rfl,BudgetTape.cleared_pc d v⟩
  have h8 : x (control d 8)=1 := by simpa [x] using BudgetTape.outer_pc d a _ pc 8
  have tag : x (BudgetTape.tag d a 0)=1 :=
    (BudgetTape.outer_tag d a _).1.trans (by simpa using BudgetTape.cleared_pc d v 1)
  have unit : x (fixedSlot d 0)=1 := (outer_low25 d a _ _ (by decide : 0<25)).trans one
  change Groups.eval (pulseRow d a) x (exitCell d)=1
  rw [pulse_at,h8,tag,unit]
  norm_num [relu]

private theorem pulse_cleared_low (d : ℕ) (a : BudgetTape.SafeRoom d) (v : Vec 13) (i : Fin 25) :
    Groups.eval (pulseRow d a) (BudgetTape.outer d a (BudgetTape.cleared d v)) (fixedSlot d i)=
      BudgetTape.cleared d v (fixedSlot d i) := by
  rw [pulse_off,outer_low25 _ _ _ _ i.isLt]
  intro eq
  have bad : i.val=205 := congrArg Fin.val eq
  omega

private theorem trim_retained (d : ℕ) (x : Vec (base d)) (i : Fin (base d)) (h : retained i) :
    Groups.eval (trimRow d) x i=x i := (trim_eval d x i).trans (if_pos h)

private theorem trim_exit (d : ℕ) (x : Vec (base d)) :
    Groups.eval (trimRow d) x (exitCell d)=x (exitCell d) :=
  trim_retained d x _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem armed_run (d : ℕ) (a : BudgetTape.SafeRoom d) (x : Vec (base d)) :
    Groups.run (armedRows d a) x =
      Groups.run (BudgetTape.callerRows d a) (Groups.eval (trimRow d) (Groups.eval (pulseRow d a) x)) := by
  rw [armedRows,Groups.run,Groups.run]

/-- The full sweep overwrites the exit cell from the old controls, even
if that cell was nonzero at the input. The tag alone cannot select it. -/
theorem armed_signal (d : ℕ) (a : BudgetTape.SafeRoom d) (x : Vec (base d)) :
    Groups.run (armedRows d a) x (exitCell d) =
      relu (x (control d 8) + x (BudgetTape.tag d a 0) - x (fixedSlot d 0)) := by
  rw [armed_run,caller_exit_kept,trim_exit,pulse_at]

theorem armed_reset (d : ℕ) (a : BudgetTape.SafeRoom d) :
    Groups.run (armedRows d a) (flare d) (exitCell d)=0 := by
  have tag : flare d (BudgetTape.tag d a 0)=0 := by
    unfold flare
    apply if_neg
    change ¬(206+BudgetTape.W+0=0 ∨ 206+BudgetTape.W+0=6 ∨ 206+BudgetTape.W+0=205)
    omega
  rw [armed_signal,tag]
  change relu ((0:ℝ)+0-1)=0
  norm_num [relu]

theorem armed_fire (d : ℕ) (a : BudgetTape.SafeRoom d) (v : Vec 13) (one : v 10=1) :
    let w := Groups.run (armedRows d a) (BudgetTape.outer d a (BudgetTape.cleared d v))
    w (exitCell d)=1 ∧ w (fixedSlot d 0)=1 ∧ w (fixedSlot d 6)=1 := by
  rw [armed_run]
  let w := Groups.eval (pulseRow d a) (BudgetTape.outer d a (BudgetTape.cleared d v))
  let z := Groups.eval (trimRow d) w
  refine ⟨(caller_exit_kept d a z).trans ((trim_exit d w).trans (pulse_cleared_exit d a v one)),?_,?_⟩
  · exact (caller_low25 d a z (fixedSlot d 0) (by decide : 0<25)).trans
      ((trim_retained d w _ (Or.inl rfl)).trans ((pulse_cleared_low d a v 0).trans one))
  · exact (caller_low25 d a z (fixedSlot d 6) (by decide : 6<25)).trans
      ((trim_retained d w _ (Or.inr (Or.inl rfl))).trans ((pulse_cleared_low d a v 6).trans one))

theorem armed_tag_only (d : ℕ) (a : BudgetTape.SafeRoom d) (x : Vec (base d))
    (h8 : x (control d 8)=0) (tag : x (BudgetTape.tag d a 0)=1)
    (unit : x (fixedSlot d 0)=1) : Groups.run (armedRows d a) x (exitCell d)=0 := by
  rw [armedRows,Groups.run,Groups.run,caller_exit_kept,trim_exit,
    pulse_at,h8,tag,unit]
  norm_num [relu]

theorem trimmed (d : ℕ) (a : BudgetTape.SafeRoom d) (v : Vec 13) (one : v 10=1)
    (orig : C7R9ReadyLayout.Ordinary d (packet d v)) :
    Groups.eval (trimRow d) (Groups.eval (pulseRow d a) (BudgetTape.outer d a (BudgetTape.cleared d v)))=flare d := by
  let z := BudgetTape.cleared d v
  let x := Groups.eval (pulseRow d a) (BudgetTape.outer d a z)
  have hz (i) : 0≤z i := by
    unfold z BudgetTape.cleared
    split_ifs <;> first | norm_num; done | exact (orig.bounded i).1
  have pos (i) : 0≤x i := by
    by_cases e : i=exitCell d
    · subst i
      rw [show x (exitCell d)=1 from pulse_cleared_exit d a v one]
      exact zero_le_one
    · unfold x
      rw [pulse_off _ _ _ _ e,BudgetTape.outer_eval]
      split_ifs <;> first | exact hz _ | positivity | linarith [hz (control d 1),hz (control d 6),hz (control d 7),hz (control d 8)]
  have unit : x (fixedSlot d 0)=1 := (pulse_cleared_low d a v 0).trans one
  have init : x (fixedSlot d 6)=1 := (pulse_cleared_low d a v 6).trans one
  have h22 : x (fixedSlot d 22)=0 := (pulse_cleared_low d a v 22).trans rfl
  have h23 : x (fixedSlot d 23)=0 := (pulse_cleared_low d a v 23).trans rfl
  have fire : x (exitCell d)=1 := pulse_cleared_exit d a v one
  funext i
  change Groups.eval (trimRow d) x i = flare d i
  rw [trim_eval]
  by_cases keep : retained i
  · rw [if_pos keep]
    rcases keep with h | h | h | h | h
    · rw [show i=fixedSlot d 0 from Fin.ext h,unit]
      rfl
    · rw [show i=fixedSlot d 6 from Fin.ext h,init]
      rfl
    · rw [show i=fixedSlot d 22 from Fin.ext h,h22]
      rfl
    · rw [show i=fixedSlot d 23 from Fin.ext h,h23]
      rfl
    · rw [show i=exitCell d from Fin.ext h,fire]
      rfl
  · have off : ¬(i.val=0 ∨ i.val=6 ∨ i.val=205) := by unfold retained at keep; tauto
    simp [keep,fire,unit,flare,off,relu_of_nonneg (pos i)]

end
end Coconut.G2TerminalTransport

/-! ## Legality of the next step after empty cleanup -/

namespace Coconut.G2TerminalTransport
noncomputable section

open C7FixedTrialToRecords PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open C7SameNetworkBoot (readerWidth)

/-- The empty branch supplies a valid input for the next physical feedback pass. -/
theorem ready_exit (d : ℕ) (a : BudgetTape.SafeRoom d) (v : Vec 13) (one : v 10=1)
    (orig : C7R9ReadyLayout.Ordinary d (packet d v)) :
    C7R9Network.Live d (BudgetTape.outer d a (BudgetTape.cleared d v)) := by
  apply BudgetTape.outer_live d a _ ⟨1,Or.inl rfl,BudgetTape.cleared_pc d v⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    rw [BudgetTape.cleared,if_neg (by omega),if_neg (by omega)]
    exact orig.ready.1 i hi
  · exact one.trans one.symm
  · rfl
  · simp [C7R9Tap.enabled,BudgetTape.cleared_pc]
  · intro i
    unfold BudgetTape.cleared
    split_ifs <;> first | norm_num; done | exact (abs_of_nonneg (orig.bounded i).1).le.trans (orig.bounded i).2
  · intro j
    apply BudgetTape.cleared_data
    change 34 ≤ readerWidth d+j.val
    have := C7R9ReadyLayout.reader_room d
    omega

theorem armed_clear (d : ℕ) (a : BudgetTape.SafeRoom d) (v : Vec 13) (one : v 10=1)
    (orig : C7R9ReadyLayout.Ordinary d (packet d v)) (empty : BudgetTape.sense (v 0)=1) :
    Groups.run (armedRows d a) (packet d v) = BudgetTape.outer d a (BudgetTape.cleared d v) := by
  rw [armed_first d a v one orig,BudgetTape.caller_first d a v one,BudgetTape.setup_first d a.room v one,
    BudgetTape.start_empty d a.room v one empty orig.bounded]

end
end Coconut.G2TerminalTransport

/-! ## Compatibility with every nonempty budget computation -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7FixedTrialToRecords PostC7BudgetSetup C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live)
open ConstantParserPrefixCost (binary)
open F4ReciprocalBitStream (valueLE frame)
open C7RecoveredLengthRecords (payload)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000

/-- On a nonempty word the armed rows agree, sweep by sweep, with the
budget caller through the first actual writes to its V and round tapes. -/
theorem armed_nonempty (d : ℕ) (safe : BudgetTape.SafeRoom d) (n σ : ℕ) (vals : Vec 13)
    (one : vals 10=1) (orig : Ordinary d (packet d vals))
    (pos : BudgetTape.sense (vals 0)=0)
    (hw : vals 8=Stack.encode (frame (payload (n+2))))
    (hs : vals 7=Stack.encode (frame (binary σ))) :
    let X := Coupled.logical (armedRows d safe) (packet d vals)
    ∃ k y, k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse=positionBudget (n+2) σ ∧
      (∀ j≤k+2, Live d (X j) ∧ ∀ i : Fin 9, X j (control d i)=if i=8 then 1 else 0) ∧
      (∀ j<k+2, X (j+1)=Groups.run (BudgetTape.callerRows d safe) (X j)) ∧
      X (k+2) (NoPELayout.digital (layout d) (24 : Fin 35))=Stack.encode (frame (true::y)) ∧
      X (k+2) (NoPELayout.digital (layout d) (26 : Fin 35))=Stack.encode (frame []) := by
  intro X
  obtain ⟨k,y,bound,value,path,first⟩ := BudgetTape.first_write n σ
  let room := safe.room
  let u := Coupled.logical (BudgetTape.setupRows d room) (packet d vals)
  let run0 := Coupled.logical (BudgetTape.callerRows d safe) (packet d vals)
  have walk (j : ℕ) (hj : j≤k) :
      BudgetTape.Holds d room vals (BudgetTape.run
        (BudgetTape.initial (payload (n+2)) (binary σ)) (j+1)) (u (j+1)) := by
    unfold u
    rw [BudgetTape.setup_prefix d room vals one pos orig _ _ hw hs k first (j+1) (by omega)]
    exact BudgetTape.holds_path d room vals one pos orig _ _ hw hs j
  have last := walk k le_rfl
  rw [path] at last
  have done : u (k+2) = BudgetTape.put d room (u (k+1)) :=
    BudgetTape.put_step d room vals last one pos orig
  have enc (j : ℕ) (hj : j≤k+2) : run0 j=BudgetTape.outer d safe (u j) := by
    apply BudgetTape.caller_run d safe vals one
    intro i hi
    cases i with
    | zero => exact BudgetTape.free_packet d safe vals
    | succ i => exact BudgetTape.free_holds d safe vals (walk i (by omega))
  have inner (j : ℕ) (hj : j≤k+2) :
      Live d (u j) ∧ BudgetTape.LocalPC d (u j) ∧ u j (control d 1)=0 := by
    by_cases early : j≤k+1
    · cases j with
      | zero =>
        exact ⟨C7R9Handoff.live_entry d vals one orig,
          ⟨8,Or.inr (Or.inr (Or.inr rfl)),orig.control⟩,(orig.control 1).trans (if_neg (by decide))⟩
      | succ i =>
        have h := walk i (by omega)
        have pc := BudgetTape.holds_pc d room vals h
        exact ⟨BudgetTape.holds_live d room vals h orig,⟨7,Or.inr (Or.inr (Or.inl rfl)),pc⟩,
          (pc 1).trans (if_neg (by decide))⟩
    · rw [show j=k+2 by omega,done]
      have pc := BudgetTape.put_pc d room vals last
      exact ⟨BudgetTape.put_live d room vals last orig,⟨6,Or.inr (Or.inl rfl),pc⟩,
        (pc 1).trans (if_neg (by decide))⟩
  have enLive (j : ℕ) (hj : j≤k+2) : Live d (run0 j) ∧
      (∀ i : Fin 9, run0 j (control d i)=if i=8 then 1 else 0) ∧
      run0 j (BudgetTape.tag d safe 0)=0 := by
    rw [enc _ hj]
    obtain ⟨live,pc,p1⟩ := inner j hj
    exact ⟨BudgetTape.outer_live d safe _ pc live,BudgetTape.outer_pc d safe _ pc,
      (BudgetTape.outer_tag d safe (u j)).1.trans p1⟩
  have parked (j : ℕ) : run0 j (exitCell d)=0 := by
    induction j with
    | zero => exact packet_exit d vals
    | succ j ih => exact (caller_exit_kept d safe (run0 j)).trans ih
  have waits (j : ℕ) (hj : j<k+2) : Groups.run (armedRows d safe) (run0 j)=
      Groups.run (BudgetTape.callerRows d safe) (run0 j) := by
    obtain ⟨live,pc,tag⟩ := enLive j hj.le
    exact armed_wait d safe _ (parked j) ((pc 8).trans (if_pos rfl)) tag (caller_bank d safe vals one j).1 live.box
  have equal (j : ℕ) (hj : j≤k+2) : X j=run0 j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change Groups.run _ (X j)=Groups.run _ (run0 j)
      rw [ih (by omega)]
      exact waits j hj
  have out (i : Fin 35) : X (k+2) (NoPELayout.digital (layout d) i)=
      (if i=24 then Stack.encode (frame (true::y))
       else if i=26 then Stack.encode (frame []) else (packet d vals) (NoPELayout.digital (layout d) i)) := by
    rw [equal _ le_rfl,enc _ le_rfl,BudgetTape.outer_digital,done]
    exact (BudgetTape.put_digital d room vals last orig i).1
  refine ⟨k,y,bound,value,?_,?_,?_,?_⟩
  · intro j hj
    rw [equal j hj]
    exact ⟨(enLive j hj).1,(enLive j hj).2.1⟩
  · intro j hj
    rw [equal _ hj,equal _ hj.le]
    rfl
  · simpa using out 24
  · simpa using out 26

end
end Coconut.G2TerminalTransport

/-! ## The logical budget window and its observations -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7FixedTrialToRecords PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open C7R9Network (Live)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
open C7RecoveredLengthRecords (payload)
open ConstantParserPrefixCost (binary)
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
set_option quotPrecheck false

variable (d : ℕ) (safe : BudgetTape.SafeRoom d) (n σ : ℕ) (v : Vec 13)
local notation "X" => Coupled.logical (armedRows d safe) (packet d v)
local notation "cell" => NoPELayout.digital (C7R9ReadyLayout.layout d)

structure TapeWindow (k : ℕ) (y : List Bool) : Prop where
  limit : k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2
  value : valueLE (true::y).reverse=positionBudget (n+2) σ
  live : ∀ j≤k+2, Live d (X j)
  steps : ∀ j<k+2, Waiting d (X j) (X (j+1))
  pc : ∀ j≤k+2, ∀ i : Fin 9, X j (C7R9ReadyLayout.control d i)=if i=8 then 1 else 0
  budget : X (k+2) (cell (24 : Fin 35))=Stack.encode (frame (true::y))
  round : X (k+2) (cell (26 : Fin 35))=Stack.encode (frame [])

theorem tape_window (one : v 10=1) (orig : C7R9ReadyLayout.Ordinary d (packet d v))
    (pos : BudgetTape.sense (v 0)=0) (hw : v 8 = Stack.encode (frame (payload (n+2))))
    (hs : v 7=Stack.encode (frame (binary σ))) :
    ∃ k y, TapeWindow d safe n σ v k y := by
  obtain ⟨k,y,limit,value,path,eq,budget,round⟩ := armed_nonempty d safe n σ v one orig pos hw hs
  exact ⟨k,y,limit,value,fun j hj => (path j hj).1,fun j hj => waiting_caller safe (eq j hj),
    fun j hj => (path j hj).2,budget,round⟩

theorem tape_reads {p : ℕ} {L : NoPELayout.Layout p} (fit : C7DeployedLayout.Fits d L)
    {x : Vec (C7R9Tap.base d)} {out : Phys p}
    (view : ∀ i, C7DeployedLayout.reads L out (C7DeployedLayout.callerAt fit i) (x i))
    (i : Fin 35) {v : ℝ} (h : x (cell i)=v) :
    C7DeployedLayout.reads L out (NoPELayout.digital L (i.castLE fit.digital)) v := by
  have eq : C7DeployedLayout.callerAt fit (cell i)=NoPELayout.digital L (i.castLE fit.digital) :=
    C7DeployedLayout.move_digital fit i
  rw [←eq,←h]
  exact view _

end
end Coconut.G2TerminalTransport

/-! ## The physical nonempty branch -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords G2DeployedParameters
open C7R9Network (width stored Live)
open PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (old : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "rs" => armedRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) (stored d x 0) (ref j).hidden (go j).hidden)
local notation "upto" => BeforeExit fit net eps K hp fs seed raw
variable (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical rs (packet d vals)
local notation "ex" => Execution D work m rs fit eps K hp fs old seed raw rfl
local notation "digital" => (fun i : Fin 35 => NoPELayout.digital L (i.castLE fit.digital))
open C7RecoveredLengthRecords (payload)
open ConstantParserPrefixCost (binary signedRecord)
open private PostC7BudgetSetup.signed_eq from Coconut.PostC7BudgetSetup

/-- The same two input-dependent branches use a single fixed caller and
cost configuration. This is the nonempty branch, through the first setup
write. No pulse or trajectory for a different physical table is supplied. -/
structure ArmedSetup (k : ℕ) (y : List Bool) : Prop where
  limit : k+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2
  value : valueLE (true::y).reverse=positionBudget (n+2) P.sigma
  live : ∀ j≤k+2, Live d (X j)
  selected : ∀ j<k+2, Waiting d (X j) (X (j+1))
  trace : ∀ j≤k+2, same (t+2+j) (X j)
  controls : ∀ j≤k+2, ∀ i : Fin 9, reads L (go (t+2+j)).hidden
    (controlAt L (i.castLE fit.controls)) (if i=8 then 1 else 0)
  registers : ∀ i, reads L (go (t+2+(k+2))).hidden (callerAt fit i) (X (k+2) i)
  budget : reads L (go (t+2+(k+2))).hidden (digital 24) (Stack.encode (frame (true::y)))
  round : reads L (go (t+2+(k+2))).hidden (digital 26) (Stack.encode (frame []))
  terminal : upto (t+2+(k+2))
  primed : Primed L (go (t+2+(k+2))).hidden

local notation "setup" => ArmedSetup D work m safe fit eps K hp P old seed raw t b c v z

private theorem data_window (dim : ℕ) (safe' : BudgetTape.SafeRoom dim)
    (N expo : ℕ) (fields : ConstantParserPrefixCost.FixedFields) (b : Bool) (v tail : List Bool)
    (positive : 0<N) (total : b::v=payload (N+2)) :
    let args := C7R9Tap.data N (ConstantParserPrefixCost.sixPayloads fields expo) rfl b v tail
    ∃ k y, TapeWindow dim safe' N expo args k y := by
  intro args
  let fields' := ConstantParserPrefixCost.sixPayloads fields expo
  have orig := C7R9Tap.entry dim N fields' rfl b v tail
  have pos : BudgetTape.sense (args 0)=0 := (BudgetTape.sense_eq N).trans (if_neg positive.ne')
  have hw : args 8 = Stack.encode (frame (payload (N+2))) :=
    congrArg (fun w => Stack.encode (frame w)) total
  have hs : args 7=Stack.encode (frame (binary expo)) := by
    change EncodedConstantParser.symbolStack (signedRecord (binary expo))=_
    exact PostC7BudgetSetup.signed_eq _
  exact tape_window dim safe' N expo args rfl orig pos hw hs

private theorem assembled {C k : ℕ} {y : List Bool} (hK : 0<K) (e : ex C t b c v z)
    (data : TapeWindow d safe n P.sigma vals k y) : setup k y := by
  have live := data.live
  have steps := data.steps
  have bank := legal_prefix d rs vals rfl (k+2) (fun j hj => (steps j hj).step)
  have trace (j : ℕ) (hj : j≤k+2) : same (t+2+j) (X j) :=
    e.follow_idle hK j (fun i hi => live i (hi.le.trans hj))
      (fun i hi => (bank i (hi.le.trans hj)).2.2.2)
  have view (j : ℕ) (hj : j≤k+2) := (caller_read fit (X j) 0 (trace j hj)
    (bank j hj).1).2
  have edge := before_caller hK e (k+2) live steps
  refine ⟨data.limit,data.value,live,steps,trace,?_,view _ le_rfl,?_,?_,edge.1,edge.2⟩
  · intro j hj i
    have obs := view j hj (C7R9ReadyLayout.control d i)
    have addr : callerAt fit (C7R9ReadyLayout.control d i) =
        controlAt L (i.castLE fit.controls) := Fin.ext (move_control fit i)
    rw [data.pc j hj i,addr] at obs
    exact obs
  · exact tape_reads d fit (view _ le_rfl) 24 data.budget
  · exact tape_reads d fit (view _ le_rfl) 26 data.round

theorem armed_setup {C : ℕ} (hK : 0<K) (e : ex C t b c v z) (hn : 0<n) :
    ∃ k y, setup k y := by
  obtain ⟨k,y,window⟩ := data_window d safe n P.sigma P.fields b v (c::z) hn e.total
  exact ⟨k,y,assembled D work m safe fit eps K hp P old seed raw t b c v z hK e window⟩

theorem ArmedSetup.extend {C k : ℕ} {y : List Bool}
    (hK : 0<K) (e : ex C t b c v z) (a : setup k y) (l : ℕ)
    (actions : ∀ j<l, Reserved L (prefixRows fit net) (commit fit net)
      eps K hp fs seed raw (t+2+(k+2)+j)) :
    upto (t+2+(k+2)+l) ∧ Primed L (go (t+2+(k+2)+l)).hidden :=
  before_reserved hK e (k+2) a.live a.selected l actions

end
end Coconut.G2TerminalTransport

/-! ## The first pulse of the actual empty branch -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords G2DeployedParameters
open C7R9Network (width stored Live)
open PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (old : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "rs" => armedRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) (stored d x 0) (ref j).hidden (go j).hidden)
local notation "upto" => BeforeExit fit net eps K hp fs seed raw
variable (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical rs (packet d vals)
local notation "ex" => Execution D work m rs fit eps K hp fs old seed raw rfl
local notation "loop" => feedbackZ L (prefixRows fit net) (commit fit net) eps K hp fs seed raw
local notation "J" => (commit fit net).A
local notation "cleared" => BudgetTape.outer d safe (BudgetTape.cleared d vals)

/-- Just before the exit pass, the actual input has the caller control and
private tag, with the exit address still clear. The pass produces the full
scaled marker at the last FFN, before any replacement or rounding. -/
structure EmptyPulse : Prop where
  before : upto (t+3)
  clear : same (t+3) cleared
  pc : reads L (go (t+3)).hidden (controlAt L ((8 : Fin 9).castLE fit.controls)) 1
  tag : reads L (go (t+3)).hidden (callerAt fit (BudgetTape.tag d safe 0)) 1
  low : reads L (go (t+3)).hidden (exitSlot L) 0
  paired : ∃ a, loop (t+3)=pair a
  fires : ∃ a : ℝ, 0<a ∧ proposed J (loop (t+3))=a • marker L ∧
    proposed J (loop (t+3)) (exitSlot L)=a

theorem armed_empty {C : ℕ} (hK : 0<K) (e : ex C t b c v z) (hn : n=0) :
    EmptyPulse D work m safe fit eps K hp P old seed raw t b c v z := by
  have orig := C7R9Tap.entry d n fs rfl b v (c::z)
  have empty : BudgetTape.sense ((vals) 0)=1 := (BudgetTape.sense_eq n).trans (if_pos hn)
  have eq1 : X 1=cleared := armed_clear d safe vals rfl orig empty
  have eq2 : Groups.run rs (X 1)=flare d := by
    rw [eq1,armedRows,Groups.run,Groups.run,trimmed d safe vals rfl orig,caller_flare]
  have live (j : ℕ) (hj : j≤1) : Live d (X j) := by
    interval_cases j
    · exact C7R9Handoff.live_entry d vals rfl orig
    · rw [eq1]
      exact ready_exit d safe vals rfl orig
  have steps (j : ℕ) (hj : j<1) : Waiting d (X j) (X (j+1)) := by
    have : j=0 := by omega
    subst j
    exact waiting_caller safe (armed_first d safe vals rfl orig)
  obtain ⟨_,more⟩ := waiting_path hK e 1 (fun j hj => live j hj.le) steps
  obtain ⟨pre,paired,a,ha,eq,_⟩ := waiting_output hK e 1 live steps
  obtain ⟨off,bank,_⟩ := more 1 le_rfl
  have trace := e.follow_idle hK 1 (fun j hj => live j hj.le) (fun i hi => (more i hi.le).2.1.2.2.2)
  have view := (caller_read fit (X 1) 0 trace bank.1).2
  have low := view (exitCell d)
  rw [off,caller_exit] at low
  rw [eq1] at trace view
  refine ⟨pre,trace,?_,?_,low,paired,?_⟩
  · have obs := view (C7R9ReadyLayout.control d 8)
    have addr : callerAt fit (C7R9ReadyLayout.control d 8) =
        controlAt L ((8:Fin 9).castLE fit.controls) := Fin.ext (move_control fit 8)
    have pc : BudgetTape.LocalPC d (BudgetTape.cleared d vals) :=
      ⟨1,Or.inl rfl,BudgetTape.cleared_pc d vals⟩
    rw [addr,BudgetTape.outer_pc d safe _ pc 8,if_pos rfl] at obs
    exact obs
  · have obs := view (BudgetTape.tag d safe 0)
    have tag : cleared (BudgetTape.tag d safe 0)=1 :=
      (BudgetTape.outer_tag d safe _).1.trans (by simpa using BudgetTape.cleared_pc d vals 1)
    rw [tag] at obs
    exact obs
  · rw [eq2,flare_image] at eq
    exact ⟨a,ha,eq,by rw [eq,Pi.smul_apply,marker_exit,smul_eq_mul,mul_one]⟩

end
end Coconut.G2TerminalTransport

/-! ## One fixed deployment for all words -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords G2DeployedParameters
open C7R9Network (width stored Live)
open PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (old : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "rs" => armedRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
local notation "upto" => BeforeExit fit net eps K hp fs seed raw
variable (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "ex" => Execution D work m rs fit eps K hp fs old seed raw rfl

structure ArmedLoading (C : ℕ) : Prop where
  execution : ex C t b c v z
  release : upto (t+2)
  empty : n=0 → EmptyPulse D work m safe fit eps K hp P old seed raw t b c v z
  nonempty : 0<n → ∃ k y, ArmedSetup D work m safe fit eps K hp P old seed raw t b c v z k y

theorem armed_loading {C : ℕ} (hK : 0<K) (e : ex C t b c v z) :
    ArmedLoading D work m safe fit eps K hp P old seed raw t b c v z C :=
  ⟨e,before_release hK e,armed_empty D work m safe fit eps K hp P old seed raw t b c v z hK e,
    armed_setup D work m safe fit eps K hp P old seed raw t b c v z hK e⟩

end
end Coconut.G2TerminalTransport

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout (Fits Shape rootBound squareLayout square_fits targetAt numbering move)
open G2DeployedParameters (groups gain gain_pos config Costs Plan Frozen Trials CallerDispatch
  WithCaller WiredDispatch)
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody radius rawWidth engineWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R9Network (width)
open PostC7BudgetSetup
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

/-- The physical depth, fields and program are fixed before all words.
The pulse and trim rows precede the budget wrapper in both branches. -/
def ForExit (m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs) : Prop :=
  let rs := armedRows (rawWidth q k m+4) safe
  let net := C7R9Handoff.program (ports B) work m rs
  let P := config costs p (groups net) eps
  let K : ℚ := gain eps
  Frozen fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        ArmedLoading (ports B) work m safe fit eps K hp P old seed raw t b c v z publicationCoefficient ∧
        Charge P n t ∧ (n≤1 → t=ConstantParserPrefixCost.parserTicks P.payloads) ∧
        (2≤n → ∃ tr, Trials B radius m rs fit eps K hp P.payloads seed raw t tr)

theorem specialize_exit (m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs)
    (src : WithCaller prog st pin pout m _ (armedRows _ safe) L fit eps hp costs) :
    ForExit prog st pin pout m safe L fit eps hp costs := by
  unfold ForExit
  intro rs net P K
  refine ⟨src.1,?_⟩
  intro old seed n raw
  obtain ⟨t,b,c,v,z,e,charge,small,long⟩ := src.2 old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  exact ⟨t,b,c,v,z,armed_loading (ports B) work m safe fit eps K hp P old seed raw t b c v z hK e,
    charge,small,long⟩

def ArmedDispatch : Prop :=
  ∀ (m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    ForExit prog st pin pout m safe L fit eps hp costs

theorem dispatch_exit (src : CallerDispatch prog st pin pout) :
    ArmedDispatch prog st pin pout :=
  fun m safe _ L fit eps hp costs => specialize_exit prog st pin pout m safe L fit eps hp costs
    (src m _ (armedRows _ safe) L fit eps hp costs)

theorem exit_from_empty_kv : ArmedDispatch program entry inputPort outputPort :=
  dispatch_exit program entry inputPort outputPort G2DeployedParameters.from_empty_kv_with

def MachineExit : Prop :=
  ∀ {mq alphabet : ℕ} (M : Machine.Program mq alphabet) (q₀ : Fin mq)
      (plan : Machine.Program mq alphabet → Plan mq) (eps : ℚ) (hp : 0<eps),
    let a := shield (plan M)
    let d := rawWidth q k a.m+4
    let shape := a.shape.withMachine mq alphabet
    ∀ (root : ℕ) (hr : rootBound d shape ≤ root),
      let L := squareLayout d shape root hr
      let fit := square_fits d shape root hr
      L.base.states=mq ∧ (targetAt L (numbering q₀ a.shape a.size q₀)).val=24 ∧
        (∃ e : MachineCircuit.Reg mq alphabet ↪ Fin (root*root),
          ∀ i, NoPELayout.workStart L ≤ (e i).val ∧ ∀ j, e i≠move fit j) ∧
        ForExit prog st pin pout a.m (shield_safe (plan M) q k) L fit eps hp a.costs

theorem machine_exit (src : WiredDispatch prog st pin pout) :
    MachineExit prog st pin pout := by
  intro mq alphabet M q₀ plan eps hp a d shape root hr L fit
  have safe := shield_safe (plan M) q k
  obtain ⟨size,first,extra,exec⟩ := src M q₀ (fun x => shield (plan x)) eps hp _
    (armedRows d safe) root hr
  exact ⟨size,first,extra,specialize_exit prog st pin pout a.m safe L fit eps hp a.costs exec⟩

theorem exit_from_empty_kv_machine : MachineExit program entry inputPort outputPort :=
  machine_exit program entry inputPort outputPort G2DeployedParameters.from_empty_kv_machine_with

end
end Coconut.G2TerminalTransport

/-! ## Absolute positions for the empty handoff -/

namespace Coconut.G2TerminalTransport
noncomputable section
open C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords G2DeployedParameters
open C7R9Network (width stored Live)
open PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (old : Phys (width (C7R4CommonRead.w m q+4))) (raw : List Bool)
local notation "rs" => armedRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
variable (t : ℕ) (b c : Bool) (v z : List Bool)
open NoPEExactPathBridge T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
local notation "front" => network L (prefixRows fit net) eps K hp fs
local notation "g" => commit fit net
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "input" => (fun i => terminalMid last front
  (stateAt (alphabet L) bs raw i).caches (stream (alphabet L) bs raw i))

/-- Direct interface for the old trajectory at the handoff boundary.
The pass at i is excluded from the quiet prefix, and is the first
nonzero exit proposal. -/
theorem EmptyPulse.absolute (a : EmptyPulse D work m safe fit eps K hp P old 0 raw.get t b c v z) :
    let i := raw.length+2+(t+3)
    (∀ j < i, QuietPair L (g).A (input j)) ∧ (∃ w, input i=pair w) ∧
      ∃ scale : ℝ, 0<scale ∧ proposed (g).A (input i)=scale • marker L ∧
        proposed (g).A (input i) (exitSlot L)=scale := by
  obtain ⟨r,hr,out,_⟩ := a.fires
  obtain ⟨pairing,s,hs,eq⟩ := a.before.boundary raw (y:=marker L) ⟨r,hr,out⟩
  exact ⟨a.before.absolute raw,pairing,s,hs,eq,by
    rw [eq,Pi.smul_apply,marker_exit,smul_eq_mul,mul_one]⟩

end
end Coconut.G2TerminalTransport
