import Coconut.G2TerminalTransport
import Coconut.CaptureScale
 
set_option backward.isDefEq.respectTransparency false

/-!
# Physical target prefix for the NoPE loader

The stack has two readers, two clock blocks, `h` reserved blocks, the
deployed ordinary groups and the original commit. Each block has both
normalizations. The reserved groups are logical identities.

* `from_empty_kv_with` fixes an arbitrary caller before the word is chosen.
* `from_empty_kv` specializes to the budget table, including its empty exit.
  `from_empty_kv_machine` supplies the square layout and disjoint workspace.
* `Before.absolute`, `Before.reserved` and `Pulse.absolute` expose the native
  row stream. The inlet bound includes the handoff row. The quiet bound
  ends immediately before that row.
* `Before.extend` and `Before.handoff` expose the obligations for subsequent
  instructions with active readers. `capture_after_wait` starts at RESET
  and requires the ordinary and commit actions along WAIT.

* `wider` and `widerTerminal` pad two banks of sizes r and s to r+s.
  `Pulse.widened` works on the resulting padded loader. Each block keeps
  the same physical coordinates and both normalizations.

The target computation and the replacement of the final block are separate.
-/

namespace Coconut.G2TargetPrefix
noncomputable section

/-! ## Order and depth of the physical stack -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open FiniteCircuit
open Groups (Group)
set_option maxRecDepth 6500

def blank (p w : ℕ) : Group p w := ⟨1,0,0⟩
def reserve (p w h : ℕ) : List (Group p w) := List.replicate h (blank p w)

theorem blank_eval (p w : ℕ) (x : Vec p) : Groups.eval (blank p w) x=x := by
  funext i
  change dot _ x + dot (0 : Fin w → ℚ) _ = _
  rw [dot_zero,add_zero]
  have row : (blank p w).A i = basis i := by
    funext j; simp [blank,Matrix.one_apply,basis]
  change dot ((blank p w).A i) x=_
  rw [row,dot_basis]

theorem reserve_run (p w h : ℕ) (x : Vec p) : Groups.run (reserve p w h) x=x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change Groups.run (List.replicate (h+1) (blank p w)) x=x
    rw [List.replicate_succ,Groups.run,blank_eval]
    exact ih

variable (h : ℕ) {p d r s : ℕ} {L : NoPELayout.Layout p}
    (fit : Fits d L) (pr : C7R9Network.Program d r s)

def ordinaryRows := (reserve p (hidden d r s) h ++ rawOrdinary fit pr).map widen
def frontRows := clocks L (hidden d r s) ++ ordinaryRows h fit pr
def fullRows := frontRows h fit pr ++ [commit fit pr]

theorem full_run (x : Vec p) :
    Groups.run (fullRows h fit pr) x=Groups.run (G2DeployedParameters.rows fit pr) x := by
  rw [rows_eq]
  simp only [fullRows,frontRows,prefixRows,ordinaryRows,G2TerminalTransport.ordinary,Groups.run_append,widen_run,reserve_run]

theorem full_network (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) :
    network L (fullRows h fit pr) eps K hp fs = network L (frontRows h fit pr) eps K hp fs ++
      [C7R3ReaderPrefix.compute L eps K hp (commit fit pr)] := by
  simp [network,C7R3ReaderPrefix.net,fullRows]

theorem ordinary_count : (ordinaryRows h fit pr).length=h+groups pr := by
  simp [ordinaryRows,reserve,rawOrdinary,compile_length,baseOrdinary_length]

theorem front_length : (frontRows h fit pr).length=2+(h+groups pr) := by
  rw [frontRows,List.length_append,clocks_length,ordinary_count]

theorem full_depth (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) :
    (network L (fullRows h fit pr) eps K hp fs).length=h+groups pr+5 := by
  simp only [network,C7R3ReaderPrefix.net,List.length_cons,List.length_map,fullRows,List.length_append,
    List.length_nil,front_length]
  omega

end

/-! ## Parameters of the enlarged table -/

section
open C7DeployedLayout C7SameNetworkBoot G2DeployedParameters G2TerminalTransport

set_option quotPrecheck false
set_option maxRecDepth 6500
set_option maxHeartbeats 750000
variable (h : ℕ) {p d r s : ℕ} {L : NoPELayout.Layout p}
    (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (eps : ℚ) (hp : 0<eps) (costs : Costs)
local notation "G" => (h+groups pr)
local notation "P" => config costs p G eps
local notation "K" => (gain eps : ℚ)
local notation "R" => (2+hidden d r s)
local notation "fs" => (P).payloads
local notation "gs" => fullRows h fit pr
local notation "init" => (fun w => ReaderPadding.initial (r:=R) L.base eps K (constant w) hp)
local notation "allRows" => (fun w => network L gs eps K hp w)

/-- The reserve contributes to the comparison field and the physical depth.
The chosen cost coefficient determines the encoded budget exponent. -/
structure Fixed : Prop where
  params : Parameters costs p G eps
  square : L.base.reader.base.root * L.base.reader.base.root = (P).fields.width
  large : 6 ≤ (P).fields.width
  positive : 0 < (P).fields.comparison
  sigma : (P).sigma=LoaderBudgetSearch.firstBudgetExponent costs.budgetCoefficient
  shape : gs = clocks L (hidden d r s) ++ (ordinaryRows h fit pr ++ [commit fit pr]) ∧
    (ordinaryRows h fit pr).length=(P).fields.comparison ∧ (commit fit pr).D=0
  blockCount : (allRows fs).length=(P).fields.comparison+5
  variation : ∀ σ, let w := fields p (gain eps) G eps σ
    let bos := BosRead.parameters (r:=R) L.base.reader.base eps K hp
    let tail := (gs).map (C7R3ReaderPrefix.compute L eps K hp)
    allRows fs=bos :: init fs :: tail ∧ allRows w=bos :: init w :: tail ∧
      init w={ init fs with W2 := secondWeights K (Initialization.matrix L.base (constant w)) 0 } ∧
      ∀ i, i≠NoPELayout.dconst L →
        (init fs).W2 (.inl i)=(init w).W2 (.inl i) ∧ (init fs).W2 (.inr i)=(init w).W2 (.inr i)

theorem fixed : Fixed h fit pr eps hp costs := by
  have big := L.base.reader.base.room
  refine ⟨parameters costs p G eps hp (by omega), L.base.reader.base.square,big,?_,
    config_sigma costs p G eps,⟨?_,ordinary_count h fit pr,commit_D fit pr⟩,
    full_depth h fit pr eps K hp fs,?_⟩
  · change 0 < h+groups pr
    unfold G2DeployedParameters.groups
    omega
  · exact List.append_assoc ..
  · intro σ w bos tail
    have a := varies L gs eps K hp fs w
    exact ⟨a.1,a.2,initial_only_weight L eps K hp fs w,initial_stable_rows L eps K hp fs w⟩

end

/-! ## Layer normalization in the reserve and the WAIT round -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open Groups (Group)
open ScaleProfile WaitNorm
set_option maxRecDepth 6500
set_option maxHeartbeats 900000

variable {p w : ℕ}

private theorem widen_trace (gs : List (Group p w)) (v : Vec p) :
    trace (gs.map widen) v = trace gs v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,trace,widen_eval,ih]

private theorem reserve_trace (h : ℕ) (v : Vec p) :
    trace (reserve p w h) v = List.replicate h (squareSum v,squareSum v) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [reserve,List.replicate_succ,trace,blank_eval] at ih ⊢; rw [ih]

/-- Each of the inserted blocks has its own two normalizations. -/
theorem reserve_scale (eps K : ℚ) (h : ℕ) (a : ℝ) (v : Vec p) :
    Groups.runScale eps K ((reserve p w h).map widen) a v =
      (fun b => BosProtocol.gainScale eps K b v)^[h] a := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    have gain : nextScale eps K (widen (blank p w)).A (widen (blank p w)).C
        (widen (blank p w)).D a v = BosProtocol.gainScale eps K a v := by
      change scale eps (scale eps a v * (K:ℝ)) (Groups.eval (widen (blank p w)) v) = _
      rw [widen_eval,blank_eval]
      rfl
    change Groups.runScale eps K ((List.replicate (h+1) (blank p w)).map widen) a v = _
    rw [List.replicate_succ,List.map_cons,Groups.runScale,widen_eval,blank_eval,gain]
    exact ih (BosProtocol.gainScale eps K a v)

theorem reserve_blocks (hp : 0<p) (eps K : ℚ) (he : 0<eps) (hk : 0<K)
    (h : ℕ) {a : ℝ} (ha : 0<a) (v : Vec p) :
    Groups.runBlocks eps K ((reserve p w h).map widen) (a • pair v) =
      (fun b => BosProtocol.gainScale eps K b v)^[h] a • pair v := by
  rw [Groups.runBlocks_pair hp eps K he hk _ ha v,reserve_scale,widen_run,reserve_run]

theorem reserve_inverse (eps K : ℚ) (he : 0<eps) (hk : 0<K) (h : ℕ)
    {a : ℝ} (ha : 0<a) (v : Vec p) :
    (Groups.runScale eps K ((reserve p w h).map widen) a v)⁻¹^2 =
      evolve p eps K (List.replicate h (squareSum v,squareSum v)) (a⁻¹^2) := by
  rw [inverse_trace eps K he hk _ ha v,widen_trace,reserve_trace]

variable {d r s : ℕ} {L : NoPELayout.Layout p}
    (h : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s)

theorem ordinary_trace (v : Vec p) :
    trace (ordinaryRows h fit pr) v =
      List.replicate h (squareSum v,squareSum v) ++ trace (ordinary fit pr) v := by
  rw [ordinaryRows,widen_trace,trace_append,reserve_run,reserve_trace,G2TerminalTransport.ordinary,widen_trace]

theorem ordinary_wait_trace (v : Vec p) (idle : ∀ j, Groups.run ((ordinary fit pr).take j) v=v) :
    trace (ordinaryRows h fit pr) v =
      List.replicate (h+groups pr) (squareSum v,squareSum v) := by
  rw [ordinary_trace,trace_quiet _ _ idle,← List.replicate_add]
  congr 1
  simp [G2TerminalTransport.ordinary,rawOrdinary,compile_length,baseOrdinary_length]

theorem wait_read_count (m : ℕ) :
    (CaptureScale.readRows (ordinaryRows h fit pr).length m).length =
      (m+1)*(h+groups pr+5)+1 := by rw [CaptureScale.readRows_length,ordinary_count]

open private C7R3ReaderPrefix.tail_pass from Coconut.C7FixedTrialToRecords

/-- The two readers are inactive on an initialized zero-query input. All
physical gain factors below use the caches of the specified network. -/

theorem wait_pass {t : ℕ} (eps K : ℚ) (he : 0<eps) (hk : 0<K) (fs : List (List Bool))
    (past : CausalNetwork.Caches (network L (fullRows h fit pr) eps K he fs) t)
    (hh : C7R3ReaderPrefix.EqualHeads (L:=L) (eps:=eps) (K:=K)
      (c:=C7SameNetworkBoot.constant fs) (hp:=he) (gs:=fullRows h fit pr) past)
    (v : Vec p) (hr : Initialization.Ready L.base v) (hq : v (Initialization.slot L.base 9)=0)
    {a : ℝ} (ha : 0<a) :
    (CausalNetwork.pass (network L (fullRows h fit pr) eps K he fs) past (a • pair v)).1 =
      Groups.runScale eps K (fullRows h fit pr)
        (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v) v •
        pair (Groups.run (fullRows h fit pr) v) := by
  have hraw : BosRead.raw L.base.reader.base (a • pair v)=0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base _ (Initialization.ready_smul L.base a v hr)
  change (CausalNetwork.pass ((fullRows h fit pr).map (C7R3ReaderPrefix.compute L eps K he)) past.2.2
    (AttentionBlock.step (ReaderPadding.initial L.base eps K (C7SameNetworkBoot.constant fs) he) past.2.1
      (AttentionBlock.step (BosRead.parameters L.base.reader.base eps K he) past.1 (a • pair v)).1).1).1 = _
  rw [BosProtocol.inactive_paired _ eps K he hk _ ha v hh.1.symm hraw,
    ReaderPadding.initial_step_zero,ReadoutFeedback.inactive_initialized L.base eps K _ he hk _
      hh.2.symm v hr hq (BosProtocol.gainScale_pos he hk ha v),C7R3ReaderPrefix.tail_pass,
    Groups.runBlocks_pair (by have := L.base.room; omega) eps K he hk _
      (BosProtocol.gainScale_pos he hk (BosProtocol.gainScale_pos he hk ha v) v)]

open C7FixedTrialToRecords.Round2Clock (pad_eval)

/-- Two reader gains, the two clock transitions, the quiet ordinary rows,
and the actual commit, in execution order. -/
theorem wait_round_trace {S : SampleSlots.Layout p} (fitS : Fits d S.base)
    {m : ℕ} (x : Vec p) (hw : WaitState.Waiting S m x) (X : ℝ)
    (hn : squareSum x = X + (WaitProfile.initialOffset m : ℝ))
    (idle : ∀ j, Groups.run ((G2TerminalTransport.ordinary fitS pr).take j) (WaitClock.clocked S x) =
      WaitClock.clocked S x)
    (step : Groups.eval (commit fitS pr) (WaitClock.clocked S x) = WaitClock.step S x) :
    [(squareSum x,squareSum x),(squareSum x,squareSum x)] ++ trace (fullRows h fitS pr) x =
      (SeedNorm.rows (h+groups pr) m).map (row X) := by
  obtain ⟨h12,hV,hF⟩ := WaitProfile.block_norms S x hw X hn
  have prev : Groups.run (G2TerminalTransport.ordinary fitS pr) (WaitClock.clocked S x) =
      WaitClock.clocked S x := by simpa only [List.take_length] using idle (G2TerminalTransport.ordinary fitS pr).length
  have kept : Groups.run (ordinaryRows h fitS pr) (WaitClock.clocked S x)=WaitClock.clocked S x := by
    simpa only [ordinaryRows,widen_run,Groups.run_append,reserve_run,G2TerminalTransport.ordinary] using
      (show Groups.run ((reserve p (hidden d r s) h ++ rawOrdinary fitS pr).map widen) (WaitClock.clocked S x) =
        Groups.run ((rawOrdinary fitS pr).map widen) (WaitClock.clocked S x) by
          rw [widen_run,widen_run,Groups.run_append,reserve_run]).trans prev
  rw [fullRows,frontRows,trace_append,trace_append,Groups.run_append,clock_order,WaitClock.stages,
    ordinary_wait_trace _ _ _ _ idle,kept]
  simp only [clocks,trace,pad_eval,BootTransition.clock12_eval,BootTransition.clockV_eval,
    WaitClock.stages,step,hn,h12,hV,hF]
  simp [SeedNorm.rows,SeedNorm.tailRows,row,List.map_replicate]

theorem wait_round_inverse {S : SampleSlots.Layout p} (fitS : Fits d S.base)
    {m : ℕ} (eps K : ℚ) (he : 0<eps) (hk : 0<K) {a : ℝ} (ha : 0<a)
    (x : Vec p) (hw : WaitState.Waiting S m x) (X : ℝ)
    (hn : squareSum x = X + (WaitProfile.initialOffset m : ℝ))
    (idle : ∀ j, Groups.run ((G2TerminalTransport.ordinary fitS pr).take j) (WaitClock.clocked S x) =
      WaitClock.clocked S x)
    (step : Groups.eval (commit fitS pr) (WaitClock.clocked S x) = WaitClock.step S x) :
    (Groups.runScale eps K (fullRows h fitS pr)
        (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a x) x) x)⁻¹^2 =
      (coefficients p eps K (SeedNorm.rows (h+groups pr) m)).1 * X +
      (coefficients p eps K (SeedNorm.rows (h+groups pr) m)).2 +
      (beta eps K : ℝ)^(h+groups pr+5) * a⁻¹^2 := by
  rw [← SeedNorm.rows_length (h+groups pr) m,← evolve_coefficients,
    ← wait_round_trace h pr fitS x hw X hn idle step,evolve_append]
  rw [inverse_trace eps K he hk _ (BosProtocol.gainScale_pos he hk (BosProtocol.gainScale_pos he hk ha x) x),
    gain_inverse eps K he hk (BosProtocol.gainScale_pos he hk ha x),
    gain_inverse eps K he hk ha]
  rfl

end

/-! ## The same run from RESET to the first CAPTURE reader -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open ScaleProfile WaitNorm
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p d r s n m : ℕ} (R : ReadySlots.Layout p)
   (h : ℕ) (fit : Fits d R.base.base) (pr : C7R9Network.Program d r s)
   (eps K : ℚ) (he : 0<eps) (hk : 0<K) (fs : List (List Bool))
   (seed : Phys p) (raw : Fin n → Bool) (k₀ : ℕ)
local notation "L" => R.base.base
local notation "gs" => fullRows h fit pr
local notation "net" => network L gs eps K he fs
local notation "wordRun" => C7DeployedLayout.run L gs eps K he fs seed raw

variable (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
local notation "logical" => WaitFeedback.run R.base (ReadyReset.reset R v)

/-- The two logical properties required of the deployed ordinary groups
and their shared commit, restricted to the finite WAIT path. -/
structure WaitSteps (m : ℕ) : Prop where
  idle : ∀ j≤m, ∀ i, Groups.run ((G2TerminalTransport.ordinary fit pr).take i)
    (WaitClock.clocked R.base (logical j)) = WaitClock.clocked R.base (logical j)
  commit_step : ∀ j≤m, Groups.eval (commit fit pr) (WaitClock.clocked R.base (logical j)) =
    WaitClock.step R.base (logical j)

local notation "G" => h+groups pr
local notation "stages" => WaitSteps R fit pr v m

private theorem logical_pass (w : stages) (j : ℕ) (hj : j≤m) :
    Groups.run gs (logical j) = logical (j+1) := by
  have old := w.idle j hj (G2TerminalTransport.ordinary fit pr).length
  simp only [List.take_length,G2TerminalTransport.ordinary,widen_run] at old
  rw [fullRows,frontRows,Groups.run_append,Groups.run_append,clock_order,WaitClock.stages,
    ordinaryRows,widen_run,Groups.run_append,reserve_run,old]
  exact w.commit_step j hj

include hk prep

/-- Once RESET has been reached, keep the old word and all the caches of
that specific run. The next j scales are inferred from the table. -/
theorem wait_path (w : stages) {a : ℝ} (ha : 0<a)
    (atReset : (wordRun k₀).hidden = a • pair (ReadyReset.reset R v)) (j : ℕ) (hj : j≤m+1) :
    ∃ b : ℝ, 0<b ∧ (wordRun (k₀+j)).hidden = b • pair (logical j) ∧
      b⁻¹^2 = evolve p eps K ((SeedScale.runRows G m j).map (row (base R v))) (a⁻¹^2) := by
  induction j with
  | zero => exact ⟨a,ha,atReset,rfl⟩
  | succ j ih =>
    have le : j≤m := by omega
    obtain ⟨b,hb,pos,inv⟩ := ih (by omega)
    have waiting : WaitState.Waiting R.base (m-j) (logical j) :=
      WaitFeedback.run_wait R.base (m-j) j _ (by
        rw [Nat.sub_add_cancel le]
        exact ReadyNetwork.prepared_waiting R m v prep)
    have norm : squareSum (logical j)=base R v+(WaitProfile.initialOffset (m-j):ℝ) := by
      simpa only [WaitProfile.initialOffset,Rat.cast_pow,WaitProfile.tick_cast] using WaitProfile.run_norm R v prep j le
    have heads := C7R3ReaderPrefix.real_heads L eps K (C7SameNetworkBoot.constant fs) he gs
      seed (word L raw) (k₀+j)
    let read := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K b (logical j)) (logical j)
    have hr : 0<read := BosProtocol.gainScale_pos he hk (BosProtocol.gainScale_pos he hk hb _) _
    refine ⟨Groups.runScale eps K gs read (logical j), Groups.runScale_pos eps K he hk gs hr _,?_,?_⟩
    · change (CausalNetwork.pass net (wordRun (k₀+j)).caches (wordRun (k₀+j)).hidden).1 = _
      rw [pos,← logical_pass R h fit pr v w j le]
      exact wait_pass h fit pr eps K he hk fs (wordRun (k₀+j)).caches heads _
        waiting.ready waiting.capture hb
    · rw [SeedScale.runRows,List.map_append,evolve_append,← inv,
        ← wait_round_trace h pr fit (logical j) waiting (base R v) norm (w.idle j le) (w.commit_step j le),
        evolve_append,inverse_trace eps K he hk gs hr]
      dsimp only [read]
      rw [gain_inverse eps K he hk (BosProtocol.gainScale_pos he hk hb _),gain_inverse eps K he hk hb]
      rfl

/-- This is the actual output of CAPTURE's first reader in the same
network, just before the second reader receives its query. -/
theorem capture_after_wait (w : stages) {a : ℝ} (ha : 0<a)
    (atReset : (wordRun k₀).hidden = a • pair (ReadyReset.reset R v)) :
    let st := wordRun (k₀+(m+1))
    let z := (AttentionBlock.step (BosRead.parameters (r:=2+hidden d r s)
      R.base.base.base.reader.base eps K he) st.caches.1 st.hidden).1
    ∃ b : ℝ, 0<b ∧ z = b • pair (logical (m+1)) ∧
      b⁻¹^2 = (coefficients p eps K (CaptureScale.readRows G m)).1 * base R v +
        (coefficients p eps K (CaptureScale.readRows G m)).2 +
        (beta eps K : ℝ)^((m+1)*(G+5)+1) * a⁻¹^2 ∧
      z (.inl (SampleSlots.reg R.base 8)) = -b * v (ReadySlots.qprep R) := by
  intro st z
  obtain ⟨b,hb,actual,inv⟩ := wait_path R h fit pr eps K he hk fs seed raw k₀ v prep w ha atReset (m+1) le_rfl
  have terminal := WaitFeedback.run_terminal R.base m _ (ReadyNetwork.prepared_waiting R m v prep)
  have heads := C7R3ReaderPrefix.real_heads L eps K (C7SameNetworkBoot.constant fs) he gs
    seed (word L raw) (k₀+(m+1))
  have clean : BosRead.raw R.base.base.base.reader.base (b • pair (logical (m+1)))=0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw R.base.base.base _ (Initialization.ready_smul R.base.base.base _ _ terminal.ready)
  let c := BosProtocol.gainScale eps K b (logical (m+1))
  have out : z=c • pair (logical (m+1)) := by
    dsimp only [z,st]
    rw [actual]
    exact BosProtocol.inactive_paired _ eps K he hk _ hb _ heads.1.symm clean
  refine ⟨c,BosProtocol.gainScale_pos he hk hb _,out,?_,?_⟩
  · rw [← CaptureScale.readRows_length G m,← evolve_coefficients,CaptureScale.readRows,
      List.map_append,evolve_append,← inv]
    dsimp only [c]
    rw [gain_inverse eps K he hk hb,WaitProfile.terminal_norm R v prep]
    simp [row,evolve]
  · rw [out,Pi.smul_apply,pair_inl,WaitProfile.query_preserved,smul_eq_mul]
    ring

end

/-! ## A logical reference with the enlarged parameter fields -/

section
open G2DeployedParameters
open C7FixedTrialToRecords C7DeployedLayout C7SameNetworkBoot PostC7BudgetSetup
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R9Network (width)
open C7R9Tap (base)
open ConstantParserPrefixCost (parserTicks)
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

/-- Publication on the reference network with the six parameters chosen for
    the enlarged table. The prefix contributes h to the encoded group count. -/
def Reference (h m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs) : Prop :=
  let net := C7R9Handoff.program (ports B) work m next
  let P := config costs p (h+groups net) eps
  let K : ℚ := gain eps
  ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z, Execution (ports B) work m next fit eps K hp P.payloads old seed raw rfl
          publicationCoefficient t b c v z ∧ Charge P n t ∧
        (n≤1 → t=parserTicks P.payloads) ∧
        (2≤n → ∃ tr, Trials B radius m next fit eps K hp P.payloads seed raw t tr)

def ReferenceDispatch : Prop :=
  ∀ (h m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
      Reference prog st pin pout h m s next L fit eps hp costs

private theorem bind_reference (checked : C7R8Wide.Dispatch prog st pin pout publicationCoefficient) :
    ReferenceDispatch prog st pin pout := by
  intro h m s next p L fit eps hp costs
  unfold Reference
  intro net P K old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  have path := checked n m eps K hp hK P.payloads rfl 0 raw
  by_cases hn : n ≤ 1
  · rw [if_pos hn] at path
    have del := C7R9Loader.short B radius m next eps K hp P.payloads old raw hK rfl
      publicationCoefficient hn path.1 path.2
    have ex := execute (ports B) work m next fit eps K hp P.payloads old seed raw rfl
      publicationCoefficient _ _ _ _ _ hK del
    exact ⟨_,_,_,_,_,ex,charge_publication P n _ path.1.2.1,fun _ => rfl,by omega⟩
  · rw [if_neg hn] at path
    obtain ⟨tr,e,live⟩ := path
    have long := C7R9Loader.long B radius m next eps K hp P.payloads old raw hK rfl (by omega)
      (C7R7BinaryPublish.engine_room q k) tr e publicationCoefficient live
    obtain ⟨b,c,v,z,del⟩ := long.2.2
    have ex := execute (ports B) work m next fit eps K hp P.payloads old seed raw rfl
      publicationCoefficient _ b c v z hK del
    exact ⟨_,b,c,v,z,ex,charge_publication P n _ live.2.2.2.2.2.2.1,
      fun h => (hn h).elim,fun _ => ⟨tr,trials B radius m next fit eps K hp P.payloads seed raw old
        rfl ex tr e long⟩⟩

theorem reference : ReferenceDispatch program entry inputPort outputPort :=
  bind_reference program entry inputPort outputPort C7R8Wide.from_empty_kv

end

/-! ## Physical comparison of two runs with separate caches -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open C7R9Network (width)
set_option maxRecDepth 7500
set_option maxHeartbeats 900000
set_option quotPrecheck false

variable {p d r s n : ℕ} {L : NoPELayout.Layout p}

/-- Only the common logical coordinates are compared. Each trajectory has
its own scale, and each state retains its own lists of attention records. -/
def Rescaled (x y : Phys p) : Prop := ∃ a : ℝ, 0<a ∧ y=a • x

theorem relative {v : Vec p} {x y : Phys p}
    (hx : ∃ a : ℝ, 0<a ∧ x=a • pair v) (hy : ∃ a : ℝ, 0<a ∧ y=a • pair v) :
    Rescaled x y := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨b/a,div_pos hb ha,by rw [smul_smul,div_mul_cancel₀ _ ha.ne']⟩

theorem Rescaled.transfer {x y : Phys p} (h : Rescaled x y) {v : Vec p}
    (hx : ∃ a : ℝ, 0<a ∧ x=a • pair v) : ∃ b : ℝ, 0<b ∧ y=b • pair v := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := hx
  exact ⟨a*b,mul_pos ha hb,smul_smul _ _ _⟩

theorem Rescaled.frame {x y : Phys p} (h : Rescaled x y) {old : Phys (width d)}
    {fit : Fits d L} {v : Vec (width d)} (hx : SameFrame (move fit) v old x) :
    SameFrame (move fit) v old y := ⟨hx.1,h.transfer hx.2⟩

theorem Rescaled.read {x y : Phys p} (h : Rescaled x y) {i : Fin p} {v : ℝ}
    (hx : reads L x i v) : reads L y i v := by
  obtain ⟨a,ha,rfl⟩ := h
  simpa only [reads, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha.ne'] using hx

/-- A frame available for one idle-reader transition. For the loading
program below these facts are derived from the narrow program's records. -/
def ReadyFrame (fit : Fits d L) (out : Phys p) : Prop :=
  ∃ x : Vec (width d), (∃ a : ℝ, 0<a ∧ out=a • pair (push (move fit) x)) ∧
    Quiet d x ∧ Silent L (push (move fit) x) ∧ push (move fit) x (exitSlot L)=0

variable (h : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "base" => run L (G2DeployedParameters.rows fit pr) eps K hp fs seed raw
local notation "go" => run L (fullRows h fit pr) eps K hp fs seed raw
local notation "J" => (commit fit pr).A
local notation "loop" => feedbackZ L (frontRows h fit pr) (commit fit pr) eps K hp fs seed raw

def Regular (k : ℕ) : Prop := ∀ j≤k, ReadyFrame fit (base j).hidden

local notation "past" => Regular fit pr eps K hp fs seed raw
local notation "link" => (fun j => Rescaled (base j).hidden (go j).hidden)

/-- Induct directly on the new feedback state. The first pair comes from
a new prefill, and both copies of physical_step use their own caches. -/
theorem mirror (hK : 0<K) (k : ℕ) (valid : ∀ i<k, ReadyFrame fit (base i).hidden) :
    link k := by
  induction k with
  | zero =>
    have left := start L (G2DeployedParameters.rows fit pr) eps K hp fs seed raw hK
    have right := start L (fullRows h fit pr) eps K hp fs seed raw hK
    rw [full_run] at right
    exact relative left right
  | succ j ih =>
    obtain ⟨x,orig,quiet,_,_⟩ := valid j (by omega)
    have actual := (ih (fun i hi => valid i (by omega))).transfer orig
    obtain ⟨rdy,idleX⟩ := idle fit _ quiet.1 quiet.2
    have left := physical_step L (G2DeployedParameters.rows fit pr) eps K hp fs seed raw hK j _ orig rdy idleX
    have right := physical_step L (fullRows h fit pr) eps K hp fs seed raw hK j _ actual rdy idleX
    rw [full_run] at right
    exact relative left right

theorem mirror_on (hK : 0<K) {k : ℕ} (seg : past k) (i : ℕ) (hi : i≤k+1) : link i :=
  mirror h fit pr eps K hp fs seed raw hK i (fun j hj => seg j (by omega))

/-- Proposal on the unmodified commit matrix of the longer network, on
its own first-LN output. This lemma also applies to the first nonquiet
proposal after a legal idle-reader prefix. -/
theorem proposed_step (hK : 0<K) {k : ℕ} (seg : past k) :
    ∃ a : ℝ, 0<a ∧ pair (proposed J (loop k))=a • (base (k+1)).hidden := by
  obtain ⟨x,orig,quiet,_,_⟩ := seg k le_rfl
  have actual := (mirror_on h fit pr eps K hp fs seed raw hK seg k (by omega)).transfer orig
  obtain ⟨rdy,idleX⟩ := idle fit _ quiet.1 quiet.2
  have left := physical_step L (G2DeployedParameters.rows fit pr) eps K hp fs seed raw hK k _ orig rdy idleX
  unfold run at actual
  rw [full_network] at actual
  obtain ⟨b,hb,eq⟩ := feedback_value L (frontRows h fit pr) (commit fit pr) eps K hp fs seed raw hK
    (commit_D fit pr) k _ actual rdy idleX
  change proposed J (loop k) = b • Groups.run (fullRows h fit pr) _ at eq
  rw [full_run] at eq
  apply relative left
  exact ⟨b,hb,by rw [eq,pair_smul]⟩

theorem proposed_after (hK : 0<K) {k : ℕ} (seg : past k) {y : Vec p}
    (next : ∃ b : ℝ, 0<b ∧ (base (k+1)).hidden=b • pair y) :
    ∃ a : ℝ, 0<a ∧ proposed J (loop k)=a • y := by
  have hstep : Rescaled (base (k+1)).hidden (pair (proposed J (loop k))) :=
    proposed_step h fit pr eps K hp fs seed raw hK seg
  obtain ⟨a,ha,out⟩ := hstep.transfer next
  exact ⟨a,ha,funext fun i => by simpa only [Pi.smul_apply,pair_inl] using congrFun out (.inl i)⟩

end

/-! ## Observed C.7 records and trial transcript -/

section
open G2DeployedParameters
open C7DeployedLayout EncodedParserFeedbackRun
open C7FixedTrialToRecords C7SameNetworkBoot
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9FullLayout (frame)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream
open Round2Output ConstantParserPrefixCost
set_option maxRecDepth 7000
set_option maxHeartbeats 750000
set_option quotPrecheck false

variable (h : ℕ) {p q r s n : ℕ} {L : NoPELayout.Layout p}
    (P : C7R6SearchBank.Ports q) (work : List (Groups.Group q r)) (m : ℕ)
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable (next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (initial : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "net" => program P work m next
local notation "ref" => C7R9Network.run net eps K hp fs initial raw
local notation "go" => run L (fullRows h fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "read" => (fun j => C7R9Ports.read m q (pull (move fit) (go j).hidden))
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))
local notation "oldRead" => (fun j => C7R9Ports.read m q (ref j).hidden)
local notation "oldBank" => (fun j => C7R9Ports.bank m q (ref j).hidden)
local notation "stage" => C7R9Bridge.stage P work m n fs

variable (hf : fs.length=6) (C t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "sample" => stored d (encoded u (Fin.append (Coupled.logical gs v₀ (t+1)) out)) 1
local notation "source" => C7R9Handoff.Result P work m next eps K hp fs initial raw hf C t b c v z

local notation "τ" => parserTicks fs
local notation "regAt" => (fun j => (C7R4ArchiveWriter.sourcePort
  (C7R4CycleEntry.leftPort m q (Entry.reg (RawShort.K m) j))).castAdd 4)
local notation "wire" => (fun j => callerAt fit (Fin.natAdd (readerWidth d) j))
local notation "measure" => (fun i => (go τ).hidden (.inl (wire (regAt i))) /
  (go τ).hidden (.inl (wire u)))

/-- A run on the chosen layout, together with its reference implementation.
The padded stack starts from the raw word and keeps its own per-layer history.
All the deployed measurements below are on one fixed network and clock. -/
structure Publication : Prop where
  reference : source
  history : History L (fullRows h fit net) eps K hp fs seed raw
  depth_eq : (network L (fullRows h fit net) eps K hp fs).length =
    h+groups net+5
  start : parserTicks fs ≤ t
  cost : t+3 ≤ parserTicks fs+(C+2)*(C7R5Sizes.L (n+2))^5
  total : b::v=C7RecoveredLengthRecords.payload (n+2)
  length : valueLE (c::z).reverse=n
  prior : ∀ j≤t, same j (stored d (encoded u (stage j)) 0)
  priorRead : ∀ j≤t, BankView fit u (stage j) (go j).hidden
  parser : 0<(go τ).hidden (.inl (wire u)) ∧ ∀ i : EncodedParserGates.Reg,
    measure i = EncodedParserGates.registerVector (EncodedConstantParser.encode
      (parseSix (BosRead.fingerprint (n+1)) (packed fs))) i
  bank_eq : ∀ j≤t, bank j=oldBank j
  quiet : ∀ j<t, read j (pub .ordinary)=0
  published : Published (b::v) (c::z) [] [] (read t) (read (t+1))
  readFrame : same (t+1) sample
  pulseRead : BankView fit u (Fin.append (Coupled.logical gs v₀ (t+1)) out) (go (t+1)).hidden
  released : same (t+2) (frame d vals)
  readings : SixRead fit n fs hf b c v z (go (t+2)).hidden
  first : same (t+3) (stored d (Groups.run next (packet d vals)) 0)

variable {P work m next fit eps K hp fs initial seed raw hf C t b c v z}
local notation "receipt" => Execution P work m next fit eps K hp fs initial seed raw hf C t b c v z

theorem publish (hK : 0<K) (e : receipt)
    (seg : Regular fit net eps K hp fs seed raw (t+2)) :
    Publication h P work m next fit eps K hp fs initial seed raw hf C t b c v z := by
  have lift := mirror_on h fit net eps K hp fs seed raw hK seg
  have pre (j : ℕ) (hj : j≤t) : same j (stored d (encoded u (stage j)) 0) :=
    (lift j (by omega)).frame (e.prior j hj)
  have view (j : ℕ) (hj : j≤t) :=
    bank_view fit u (stage j) 0 (C7R9Bridge.carrier P work m fs hf j) (pre j hj)
  have latch : same (t+1) sample := (lift (t+1) (by omega)).frame e.readFrame
  have released : same (t+2) (frame d vals) := (lift (t+2) (by omega)).frame e.released
  have obs (j : ℕ) (hj : j≤t) := C7DeployedLayout.ports m q fit (pre j hj)
  refine ⟨e.reference,history L (fullRows h fit net) eps K hp fs seed raw,
    full_depth h fit net eps K hp fs,e.start,e.cost,e.total,e.length,pre,view,?_,?_,?_,?_,latch,?_,
    released,six_read fit n fs hf b c v z released,(lift (t+3) (by omega)).frame e.first⟩
  · have measured := view τ e.start
    refine ⟨measured.1,fun i => ?_⟩
    exact (measured.2 (regAt i)).1.trans ((C7R9Bridge.lane P work m fs τ _).trans
      ((C7R9Bridge.fields P work m eps K hp fs raw hK hf τ le_rfl i).trans
        (finished_registers _ fs hf i).symm))
  · intro j hj
    exact (obs j hj).1
  · intro j hj
    exact (congrFun (obs j hj.le).2 _).trans (e.reference.quiet j hj)
  · dsimp only
    rw [(obs t le_rfl).2,(C7DeployedLayout.ports m q fit latch).2]
    exact e.reference.published
  · apply bank_view fit _ _ 1 _ latch
    exact (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one P work m fs hf _)

end

section
open G2DeployedParameters
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot C7RecoveredLengthRecords
open C7R6Recirculate (Body ports)
open C7R8CleanReplay (Steps)
open C7R5WriterTiming (writerDelay)
open C7R9Network (width)
open C7R9Tap (base)
open ConstantParserPrefixCost (parserTicks)
open Round2Output
set_option quotPrecheck false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

variable (h : ℕ) {p a r s n : ℕ} {L : NoPELayout.Layout p} (B : Body a r) (M m : ℕ)
local notation "q" => C7CycleReset.width a 7
local notation "d" => (C7R4CommonRead.w m q+4)
local notation "work" => C7R8Retire.rows B M
variable (next : List (Groups.Group (base (C7R4CommonRead.w m (C7CycleReset.width a 7)+4)) s))
    (fit : Fits (C7R4CommonRead.w m (C7CycleReset.width a 7)+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (seed : Phys p) (raw : Fin n→Bool)
local notation "τ" => parserTicks fs
local notation "net" => C7R9Handoff.program (ports B) work m next
local notation "go" => run L (fullRows h fit net) eps K hp fs seed raw
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))

/-- Reset and comparison samples on this network, up to its first publication. -/
def PrefixTrials (t : ℕ) (tr : Transcript) : Prop :=
  ∃ e, t=τ+e+writerDelay n ∧ Steps B bank n τ initial tr (n+2) (τ+e) ∧
    tr.length≤2*(n+2).log2+3

variable {B M m next fit eps K hp fs seed raw}

theorem publish_trials {old : Phys (width d)} {hf : fs.length=6} {t C : ℕ}
    {b c : Bool} {v z : List Bool} {tr : Transcript}
    (e : Execution (ports B) work m next fit eps K hp fs old seed raw hf C t b c v z)
    (real : Publication h (ports B) work m next fit eps K hp fs old seed raw hf C t b c v z)
    (trial : Trials B M m next fit eps K hp fs seed raw t tr) :
    PrefixTrials h B M m next fit eps K hp fs seed raw t tr := by
  obtain ⟨finish,eq,path,count⟩ := trial
  refine ⟨finish,eq,path.congr_on ?_,count⟩
  intro j _ hj
  have jt : j≤t := by omega
  exact (real.bank_eq j jt).trans (e.bank_eq j jt).symm

end

/-! ## Regularity through release and the idle-reader caller path -/

section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters G2TerminalTransport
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
local notation "X" => Coupled.logical next (packet d vals)

local notation "seg" => Regular fit net eps K hp fs seed raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw

theorem ready_encoded {p D : ℕ} {L : NoPELayout.Layout p} (fit : Fits D L)
    (i : Fin D) (x : Vec D) (a : ℝ) (unit : x i=1) {y : Phys p}
    (eq : ∃ c : ℝ, 0<c ∧ y=c • pair (push (move fit) (stored D (encoded i x) a))) :
    ReadyFrame fit y :=
  ⟨_,eq,quiet_encoded _ _ _,silent_encoded fit i x a unit,(exit_stored ..).trans (encoded_exit i x)⟩

/-- The whole parser, search, publication, latch and release have an idle
reader. All facts at the release itself use the actual packet. -/
theorem release_path (e : ex) : seg (t+2) := by
  intro j hj
  by_cases early : j≤t
  · exact ready_encoded fit u (stage j) 0 (C7R9Bridge.carrier P work m fs hf j) (e.prior j early).2
  rcases (show j=t+1 ∨ j=t+2 by omega) with eq|eq <;> subst j
  · have unit : (sample) u=1 :=
      (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one P work m fs hf _)
    exact ready_encoded fit u sample 1 unit e.readFrame.2
  · have live := C7R9Handoff.live_entry d vals rfl (C7R9Tap.entry d n fs hf b v (c::z))
    exact ⟨_,e.released.2,quiet_stored _ _ 0 live.ready live.idle,silent_packet fit vals rfl,
      (exit_stored fit (packet d vals) 0).trans (packet_exit d vals)⟩

/-- The caller may depend on the whole program, but each instruction so
far must be justified on the vector it actually encounters. -/
theorem caller_path (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j≤k, Live d (X j)) (steps : ∀ j<k, Waiting d (X j) (X (j+1))) :
    seg (t+2+k) := by
  have path := (waiting_path hK e k (fun j hj => live j hj.le) steps).2
  intro j hj
  by_cases early : j≤t+2
  · exact release_path e j early
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge early)
  have hi : i≤k := by omega
  obtain ⟨off,⟨unit,accept,target,_⟩,hid⟩ := path i hi
  have a := live i hi
  exact ⟨_,hid,quiet_stored d _ 0 a.ready a.idle,
    silent_stored fit (X i) 0 (by rw [unit]; norm_num) accept target,
    (exit_stored fit _ _).trans off⟩

variable (H : ℕ)
local notation "fg" => frontRows H fit net
local notation "J" => (commit fit net).A
local notation "actual" => run L (fullRows H fit net) eps K hp fs seed raw
local notation "loop" => feedbackZ L fg (commit fit net) eps K hp fs seed raw
local notation "new" => promptZ L fg (commit fit net) eps K hp fs seed raw

theorem raw_pass (hK : 0<K) (i : Fin (n+2)) : QuietPair L J (new i) := by
  obtain ⟨x,unit,init⟩ := boot_encoded P work m next (BosRead.fingerprint i.val) fs
  obtain ⟨a,ha,eq⟩ := prompt_value L fg (commit fit net) eps K hp fs seed raw hK (commit_D fit net) i
  change proposed J (new i) = a • Groups.run (fullRows H fit net) _ at eq
  rw [full_run,rows_boot,init] at eq
  refine ⟨?_,prompt_paired _ _ _ _ _ _ _ _ _ hK i⟩
  rw [eq]
  exact ⟨silent_scale a ha.le (silent_encoded fit _ _ _ unit),
    by rw [Pi.smul_apply,exit_stored,encoded_exit,smul_zero]⟩

theorem caller_output (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j≤k, Live d (X j)) (steps : ∀ j<k, Waiting d (X j) (X (j+1))) :
    ∃ a : ℝ, 0<a ∧ proposed J (loop (t+2+k)) =
      a • push (move fit) (stored d (Groups.run next (X k)) 0) := by
  have path := (waiting_path hK e k (fun j hj => live j hj.le) steps).2
  have post := (e.follow_idle hK (k+1) (fun i hi => live i (Nat.le_of_lt_succ hi))
    (fun i hi => (path i (Nat.le_of_lt_succ hi)).2.1.2.2.2)).2
  exact proposed_after H fit net eps K hp fs seed raw hK (caller_path hK e k live steps) post

end

/-! ## Vanishing outside the image of the loader -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
variable {p d : ℕ} {L : NoPELayout.Layout p}

/-- Every coordinate outside the relocated reference circuit is zero. -/
def Free (fit : Fits d L) (x : Vec p) : Prop :=
  ∀ i, (¬∃ j, move fit j=i) → x i=0

theorem free_push (fit : Fits d L) (x : Vec (C7R9Network.width d)) :
    Free fit (push (move fit) x) := fun i hi => push_off _ _ i hi

theorem free_scale (fit : Fits d L) {x : Vec p} (a : ℝ) (hx : Free fit x) :
    Free fit (a • x) := by
  intro i hi
  simp [Pi.smul_apply,hx i hi]

theorem free_extra {r : ℕ} (fit : Fits d L) {x : Vec p} (hx : Free fit x)
    (room : r+(C7R9Network.width d-205) ≤ NoPELayout.workCount L) (i : Fin r) :
    x (extraAt room i)=0 :=
  hx _ (fun ⟨j,h⟩ => extra_disjoint fit room i j h.symm)

theorem outside_front (fit : Fits d L) (i : Fin p) (hi : ¬∃ j, move fit j=i) : 25 ≤ i.val := by
  by_contra! small
  let k : Fin 25 := ⟨i.val,small⟩
  exact hi ⟨C7R9FullLayout.fixedSlot d k,Fin.ext (move_fixed fit k)⟩

private theorem clock_other (L : NoPELayout.Layout p) (r : ℕ) (x : Vec p) (i : Fin p)
    (h12 : i.val≠12) (h13 : i.val≠13) (h14 : i.val≠14) :
    Groups.run (clocks L r) x i=x i := by
  have n12 : i≠BootTransition.reg L 12 := fun h => h12 (congrArg Fin.val h)
  have n13 : i≠BootTransition.reg L 13 := fun h => h13 (congrArg Fin.val h)
  have n14 : i≠BootTransition.reg L 14 := fun h => h14 (congrArg Fin.val h)
  rw [clock_order]
  simp [BootTransition.clockV,BootTransition.clock12,n12,n13,n14]

theorem free_clock (fit : Fits d L) (r : ℕ) {x : Vec p} (hx : Free fit x) :
    Free fit (Groups.run (clocks L r) x) := by
  intro i hi
  have lo := outside_front fit i hi
  exact (clock_other L r x i (by omega) (by omega) (by omega)).trans (hx i hi)

theorem clock_silent (L : NoPELayout.Layout p) (r : ℕ) {x : Vec p} (hx : Silent L x) :
    Silent L (Groups.run (clocks L r) x) := by
  have unit := clock_other L r x (Initialization.slot L.base 0)
    (by decide : (0:ℕ)≠12) (by decide : (0:ℕ)≠13) (by decide : (0:ℕ)≠14)
  refine ⟨?_,?_,?_⟩
  · rw [unit]; exact hx.1
  · intro i
    have lo : 24 ≤ (targetAt L i).val := Nat.le_add_right _ _
    exact (clock_other _ _ _ _ (by omega) (by omega) (by omega)).trans (hx.2.1 i)
  · exact (clock_other _ _ _ _ (by decide : (21:ℕ)≠12) (by decide : (21:ℕ)≠13)
      (by decide : (21:ℕ)≠14)).trans hx.2.2

end

/-! ## Preservation by live reads and selected instructions -/

section
open CausalNetwork C7SameNetworkBoot C7DeployedLayout G2TerminalTransport FiniteCircuit
open F4FixedFeedbackSchedule.AppendPrefix (splitCaches)
open Groups (Group)
set_option maxRecDepth 7500
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p d r n : ℕ} {L : NoPELayout.Layout p}
    (fit : Fits d L) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "front" => network L gs eps K hp fs
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed (word L raw))
local notation "cache" => (fun j => (splitCaches [last] front (state j).caches).1)

def Bound (w : Phys p) : Prop := Primed L w ∧ Free fit (fun i => w (.inl i))

/-- The two cached readers write observations only at mapped coordinates. Both
positive normalizations preserve vanishing outside the embedding. -/
theorem read_bound (hK : 0<K) (j : ℕ) (h : Bound fit (state j).hidden) :
    Bound fit (afterRead L gs g eps K hp fs seed raw j) := by
  refine ⟨read_primed L gs g eps K hp fs seed raw hK j h.1,?_⟩
  obtain ⟨⟨⟨x,eq,hr,_⟩,_⟩,free⟩ := h
  have fx : Free fit x := by
    intro i hi
    simpa only [eq,pair_inl] using free i hi
  let u := BosProtocol.gainScale eps K 1 x • x
  have hu : Initialization.Ready L.base u := Initialization.ready_smul L.base _ _ hr
  have fu : Free fit u := free_scale fit _ fx
  let B := Initialization.parameters L.base eps K (constant fs) hp
  let a := fun i => attention (B.heads i) ((cache j).2.1 i) (pair u)
  have heads := prefix_heads L gs g eps K hp fs seed raw j
  intro i hi
  have lo := outside_front fit i hi
  have zero := InitProtocol.observations_outside L.base a i (by omega) (by omega)
  change afterRead L gs g eps K hp fs seed raw j (.inl i)=0
  unfold afterRead
  rw [eq,ReaderPadding.bos_step_extra (s:=0),ReadoutFeedback.first_ready _ _ _ hp hK _ heads.1.symm x hr,
    ←pair_smul, ReaderPadding.initial_step_zero]
  change AttentionBlock.finish B (pair u) a (.inl i)=0
  rw [InitProtocol.finish_initialized L.base eps K (constant fs) hp hK u hu a]
  simp only [Pi.smul_apply,smul_eq_mul,pair_inl,Pi.add_apply,fu i hi,zero,add_zero,mul_zero]

/-- The code selected on the actual post-reader vector agrees on the whole
output and has identity rows at every coordinate reserved by either invariant. -/
def SafeAction (j : ℕ) : Prop :=
  ∀ x, afterRead L gs g eps K hp fs seed raw j=pair x →
    ∃ (w : ℕ) (code : List (Group p w)), Guarded L code ∧
      (∀ a∈code, a.A (exitSlot L)=basis (exitSlot L) ∧ a.D (exitSlot L)=0) ∧
      (∀ a∈code, ∀ i, (¬∃ k, move fit k=i) → a.A i=basis i ∧ a.D i=0) ∧
      Groups.run (gs++[g]) x=Groups.run code x

private theorem free_code {s : ℕ} (code : List (Group p s))
    (rows : ∀ a∈code, ∀ i, (¬∃ k, move fit k=i) → a.A i=basis i ∧ a.D i=0)
    (x : Vec p) (hx : Free fit x) : Free fit (Groups.run code x) := by
  induction code generalizing x with
  | nil => exact hx
  | cons g code ih =>
    apply ih (fun a ha => rows a (List.mem_cons_of_mem _ ha)) (Groups.eval g x)
    intro i hi
    obtain ⟨left,right⟩ := rows g List.mem_cons_self i hi
    change dot (g.A i) x + dot (g.D i) _ = _
    rw [left,right,dot_basis,dot_zero,add_zero,hx i hi]

theorem safe_pass (hK : 0<K) (hD : g.D=0) (j : ℕ)
    (h : Bound fit (state j).hidden) (step : SafeAction fit gs g eps K hp fs seed raw j) :
    (∃ x, afterRead L gs g eps K hp fs seed raw j=pair x ∧ Silent L x ∧ Free fit x) ∧
    QuietPair L g.A (feedbackZ L gs g eps K hp fs seed raw j) ∧
    Bound fit (state (j+1)).hidden := by
  have old : Reserved L gs g eps K hp fs seed raw j := by
    intro x read
    obtain ⟨w,code,guards,exit,_,act⟩ := step x read
    exact ⟨w,code,guards,exit,act⟩
  obtain ⟨quiet,primed⟩ := reserved_pass L gs g eps K hp fs seed raw hK hD j h.1 old
  obtain ⟨⟨⟨x,read,_,silent⟩,_⟩,free⟩ := read_bound fit gs g eps K hp fs seed raw hK j h
  have fx : Free fit x := by intro i hi; simpa only [read,pair_inl] using free i hi
  refine ⟨⟨x,read,silent,fx⟩,⟨quiet,feedback_paired L gs g eps K hp fs seed raw hK j⟩,primed,?_⟩
  obtain ⟨_,code,_,_,rows,act⟩ := step x read
  obtain ⟨_,b,_,next⟩ := inclusive_value L gs g eps K hp fs seed raw hK hD j x read
  rw [act] at next
  intro i hi
  simpa only [next,Pi.smul_apply,smul_eq_mul,pair_inl] using free_scale fit b (free_code fit code rows x fx) i hi

end

/-! ## Physical layer input after the two clocks -/

section
open C7DeployedLayout G2TerminalTransport G2DeployedParameters CausalNetwork
open C7SameNetworkBoot (constant)
open NoPEExactPathBridge (stateAt stream)
open Groups (Group)
open private C7R3ReaderPrefix.tail_pass from Coconut.C7FixedTrialToRecords
set_option quotPrecheck false
set_option maxRecDepth 9500
set_option maxHeartbeats 850000

variable {p r : ℕ} (L : NoPELayout.Layout p) (xs : List (Group p (2+r))) (g : Group p (2+r))
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (raw : List Bool)
local notation "cs" => clocks L r
local notation "gs" => (cs ++ xs)
local notation "headNet" => network L cs eps K hp fs
local notation "front" => network L gs eps K hp fs
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "T" => alphabet L
local notation "x₀" => stream T bs raw
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs 0 (word L raw.get))

private def fourth : Fin (bs).length := ⟨4,by simp [network,C7R3ReaderPrefix.net,clocks]⟩

/-- Input of the layer following the two readers and the two clocks, using
that row's actual cache and the input selected by the native stream. -/
def inlet (i : ℕ) : Phys p :=
  passInput bs (stateAt T bs raw i).caches (x₀ i) (fourth L xs g eps K hp fs)

private theorem inlet_full (i : ℕ) : inlet L xs g eps K hp fs raw i = full headNet x₀ i := by
  rw [inlet,NoPEExactPathBridge.state_history,passInput_history]
  cases xs <;> rfl

theorem inlet_prompt (hK : 0<K) (i : Fin (raw.length+2)) :
    ∃ a : ℝ, 0<a ∧ inlet L xs g eps K hp fs raw i.val =
      a • pair (BootTransition.profile L (constant fs) (BosRead.fingerprint i.val) false) := by
  obtain ⟨a,pos,eq⟩ := raw_row L cs eps K hp hK fs raw.get i
  rw [clocks_profile] at eq
  refine ⟨a,pos,(inlet_full L xs g eps K hp fs raw i.val).trans ((full_causal headNet _ _ i.val ?_).trans eq)⟩
  intro j hj
  let row : Fin (raw.length+2) := ⟨j,hj.trans_lt i.isLt⟩
  exact (Prefill.combined_prompt bs 0 _ row).trans ((congrFun (prompt_rows L raw) row).trans
    (AttentionPrefix.extend_at (word L raw.get) row).symm)

private def firstCache {n : ℕ} (past : Caches bs n) : Caches headNet n :=
  (past.1,past.2.1,past.2.2.1,past.2.2.2.1,PUnit.unit)

private theorem inlet_pass (j : ℕ) : inlet L xs g eps K hp fs raw (raw.length+2+j) =
    (pass headNet (firstCache L xs g eps K hp fs (state j).caches) (state j).hidden).1 := by
  rw [inlet,NoPEExactPathBridge.state_continue,stream,Prefill.combined_generated,prompt_rows]
  cases xs <;> rfl

theorem inlet_feedback (hK : 0<K) (j : ℕ) (v : Vec p)
    (hv : ∃ a : ℝ, 0<a ∧ (run L (gs++[g]) eps K hp fs 0 raw.get j).hidden=a • pair v)
    (hr : Initialization.Ready L.base v) (hi : v (Initialization.slot L.base 9)=0) :
    ∃ a : ℝ, 0<a ∧ inlet L xs g eps K hp fs raw (raw.length+2+j)=a • pair (Groups.run cs v) := by
  have net_eq : network L (gs++[g]) eps K hp fs=bs := by
    simp only [network,C7R3ReaderPrefix.net,List.map_append,List.cons_append,List.map_cons,List.map_nil]
  unfold run at hv
  rw [net_eq] at hv
  obtain ⟨a,pos,eq⟩ := hv
  have heads := prefix_heads L gs g eps K hp fs 0 raw.get j
  rw [inlet_pass,eq]
  exact C7R3ReaderPrefix.idle_tail L eps K (constant fs) hp hK cs _ ⟨heads.1,heads.2⟩ v hr hi pos

theorem inlet_active (hK : 0<K) (j : ℕ) (v : Vec p)
    (hv : afterRead L gs g eps K hp fs 0 raw.get j=pair v) :
    ∃ a : ℝ, 0<a ∧ inlet L xs g eps K hp fs raw (raw.length+2+j)=a • pair (Groups.run cs v) := by
  rw [inlet_pass]
  let past := firstCache L xs g eps K hp fs (state j).caches
  change ∃ a : ℝ, 0<a ∧ (pass ((cs).map (C7R3ReaderPrefix.compute L eps K hp)) past.2.2
    (afterRead L gs g eps K hp fs 0 raw.get j)).1 = _
  have one : (0:ℝ)<1 := zero_lt_one
  rw [hv,C7R3ReaderPrefix.tail_pass,←one_smul ℝ (pair v),
    Groups.runBlocks_pair (by have := L.base.room; omega) eps K hp hK cs one]
  exact ⟨_,Groups.runScale_pos eps K hp hK cs one v,rfl⟩

end

/-! ## Prompt and feedback inlet coordinates -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open C7SameNetworkBoot (constant)
open Groups (Group)
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option quotPrecheck false

variable {p d r : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)

/-- One paired physical inlet witnesses the target and workspace conditions together. -/
def ClearAt (w : Phys p) : Prop := ∃ v, w=pair v ∧ Silent L v ∧ Free fit v

theorem ClearAt.extra {k : ℕ} {w : Phys p} {fit : Fits d L} (h : ClearAt fit w)
    (room : k+(C7R9Network.width d-205)≤NoPELayout.workCount L) :
    ∃ v, w=pair v ∧ (∀ i, v (targetAt L i)=0) ∧ (∀ i : Fin k, v (extraAt room i)=0) := by
  obtain ⟨v,eq,silent,free⟩ := h
  exact ⟨v,eq,silent.2.1,free_extra fit free room⟩

private theorem clear_scaled {w : Phys p} {v : Vec p} {a : ℝ} (positive : 0<a)
    (eq : w=a • pair v) (silent : Silent L v) (free : Free fit v) : ClearAt fit w :=
  ⟨a • v,by rw [eq,pair_smul],silent_scale _ positive.le silent,free_scale fit _ free⟩

private theorem profile_silent (c : ℚ) (z : ℝ) : Silent L (BootTransition.profile L c z false) := by
  have zero (j : Fin p) (low : 17≤j.val) (high : j.val < 24+L.base.states) :
      BootTransition.profile L c z false j=0 := by
    have nb : j≠BootTransition.pcBoot L := fun h => by
      have bad : j.val=24+L.base.states := congrArg Fin.val h
      omega
    have nc : j≠Initialization.constant L.base := fun h => by
      have bad : j.val=24+L.base.states+L.base.controls := congrArg Fin.val h
      omega
    simp [BootTransition.profile,BosRead.unit,BootTransition.high_ne_reg L j low,nb,nc]
  refine ⟨?_,fun i => zero _ (by change 17≤24+i.val; omega) (by change 24+i.val<24+L.base.states; omega),
    zero _ (by decide : 17≤21) (by change 21<24+L.base.states; omega)⟩
  rw [BootTransition.profile_boot_state,InitProtocol.boot_carrier]
  norm_num

variable (xs : List (Group p (2+r))) (g : Group p (2+r)) (eps K : ℚ) (hp : 0<eps)
    (fs : List (List Bool)) (raw : List Bool)
local notation "gs" => (clocks L r ++ xs)

theorem clear_prompt (hK : 0<K) (i : Fin (raw.length+2)) :
    ClearAt fit (inlet L xs g eps K hp fs raw i.val) := by
  obtain ⟨a,pos,eq⟩ := inlet_prompt L xs g eps K hp fs raw hK i
  apply clear_scaled fit pos eq (profile_silent _ _)
  rw [boot fit]
  exact free_push fit _

theorem clear_feedback (hK : 0<K) (j : ℕ)
    (hx : Bound fit (run L (gs++[g]) eps K hp fs 0 raw.get j).hidden) :
    ClearAt fit (inlet L xs g eps K hp fs raw (raw.length+2+j)) := by
  have net_eq : network L (gs++[g]) eps K hp fs=network L gs eps K hp fs ++
      [C7R3ReaderPrefix.compute L eps K hp g] := by
    simp only [network,C7R3ReaderPrefix.net,List.map_append,List.cons_append,List.map_cons,List.map_nil]
  unfold run at hx
  rw [net_eq] at hx
  obtain ⟨⟨⟨v,read,_,silent⟩,_⟩,free⟩ := read_bound fit gs g eps K hp fs 0 raw.get hK j hx
  have untouched : Free fit v := by
    intro i hi
    simpa only [read,pair_inl] using free i hi
  obtain ⟨a,pos,eq⟩ := inlet_active L xs g eps K hp fs raw hK j v read
  exact clear_scaled fit pos eq (clock_silent L r silent) (free_clock fit r untouched)

end

/-! ## Protected prefixes and their extension -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open C7R9Network (Program)
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000
set_option quotPrecheck false

variable {p d r s n : ℕ} {L : NoPELayout.Layout p}
    (h : ℕ) (fit : Fits d L) (pr : Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "gs" => frontRows h fit pr
local notation "g" => commit fit pr
local notation "go" => run L (fullRows h fit pr) eps K hp fs seed raw
local notation "input" => promptZ L gs g eps K hp fs seed raw
local notation "loop" => feedbackZ L gs g eps K hp fs seed raw
local notation "window" => Regular fit pr eps K hp fs seed raw

/-- The first k feedback proposals are quiet. The state *entering* the
next pass is still protected. This distinction allows the handoff to fire. -/
structure Before (k : ℕ) : Prop where
  positive : 0<K
  history : History L (fullRows h fit pr) eps K hp fs seed raw
  prompt : ∀ i, QuietPair L (g).A (input i)
  feedback : ∀ i<k, QuietPair L (g).A (loop i)
  state : ∀ i≤k, Bound fit (go i).hidden

local notation "pre" => Before h fit pr eps K hp fs seed raw

theorem protect (hK : 0<K) {k : ℕ} (seg : window k)
    (boot : ∀ i, QuietPair L (g).A (input i)) : pre k := by
  refine ⟨hK,C7DeployedLayout.history L (fullRows h fit pr) eps K hp fs seed raw,boot,?_,?_⟩
  · intro j hj
    obtain ⟨x,next,_,silent,zero⟩ := seg (j+1) hj
    have prior : window j := fun i hi => seg i (hi.trans hj.le)
    obtain ⟨a,ha,eq⟩ := proposed_after h fit pr eps K hp fs seed raw hK prior next
    refine ⟨?_,feedback_paired _ _ _ _ _ _ _ _ _ hK j⟩
    rw [eq]
    exact ⟨silent_scale a ha.le silent,by rw [Pi.smul_apply,zero,smul_zero]⟩
  · intro j hj
    obtain ⟨x,orig,quiet,silent,zero⟩ := seg j hj
    obtain ⟨a,ha,eq⟩ := (mirror_on h fit pr eps K hp fs seed raw hK seg j (by omega)).transfer orig
    refine ⟨⟨initialized_scale L ha eq (idle fit x quiet.1 quiet.2).1 silent,?_⟩,?_⟩
    · rw [eq,Pi.smul_apply,pair_inl,zero,smul_zero]
    · intro i hi
      change (go j).hidden (.inl i) = 0
      rw [eq,Pi.smul_apply,pair_inl,free_push fit x i hi,smul_zero]

variable {h fit pr eps K hp fs seed raw} {k : ℕ}
local notation "step" => SafeAction fit gs g eps K hp fs seed raw

theorem Before.restrict (w : pre k) {j : ℕ} (le : j≤k) : pre j :=
  ⟨w.positive,w.history,w.prompt,fun i hi => w.feedback i (hi.trans_le le),
    fun i hi => w.state i (hi.trans le)⟩

theorem Before.next (w : pre k) (action : step k) : pre (k+1) := by
  have had := w.state k le_rfl
  unfold run at had
  rw [full_network] at had
  obtain ⟨_,here,after⟩ := safe_pass fit gs g eps K hp fs seed raw w.positive (commit_D fit pr) k had action
  refine ⟨w.positive,w.history,w.prompt,?_,?_⟩
  · intro i hi
    obtain lt|rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact w.feedback _ lt
    · exact here
  · intro i hi
    obtain lt|rfl := lt_or_eq_of_le hi
    · exact w.state _ (Nat.le_of_lt_succ lt)
    · unfold run
      rw [full_network]
      exact after

theorem Before.extend (w : pre k) (count : ℕ) (steps : ∀ i<count, step (k+i)) : pre (k+count) := by
  induction count with
  | zero => exact w
  | succ i ih => exact (ih (fun j hj => steps j (by omega))).next (steps i (by omega))

/-- A selected handoff need not obey the protected instruction predicate.
It suffices to identify the complete logical output on the actual read. -/
theorem Before.output (w : pre k) :
    ∃ x, afterRead L gs g eps K hp fs seed raw k=pair x ∧ Silent L x ∧ Free fit x ∧
      (∃ v, loop k=pair v) ∧
      (∃ a : ℝ, 0<a ∧ proposed (g).A (loop k)=a • Groups.run (fullRows h fit pr) x) ∧
      (∃ b : ℝ, 0<b ∧ (go (k+1)).hidden=b • pair (Groups.run (fullRows h fit pr) x)) := by
  have had := w.state k le_rfl
  unfold run at had ⊢
  rw [full_network] at had ⊢
  obtain ⟨⟨⟨x,read,_,silent⟩,_⟩,free⟩ := read_bound fit gs g eps K hp fs seed raw w.positive k had
  have fx : Free fit x := by intro i hi; simpa only [read,pair_inl] using free i hi
  exact ⟨x,read,silent,fx,feedback_paired _ _ _ _ _ _ _ _ _ w.positive k,
    inclusive_value L gs g eps K hp fs seed raw w.positive (commit_D fit pr) k x read⟩

end

/-! ## Absolute rows of the native stream -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport NoPEExactPathBridge
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
open private G2TerminalTransport.native_prompt from Coconut.G2TerminalTransport
set_option quotPrecheck false
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000

/-- The exit proposal on the next feedback pass, with the entire preceding
window on the same network, seed and prompt. -/
structure Pulse {p d r s n : ℕ} {L : NoPELayout.Layout p}
    (h : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
    (k : ℕ) : Prop where
  before : Before h fit pr eps K hp fs seed raw k
  fires : ∃ a : ℝ, 0<a ∧ proposed (commit fit pr).A
    (feedbackZ L (frontRows h fit pr) (commit fit pr) eps K hp fs seed raw k)=a • marker L

variable {p d r s h k : ℕ} {L : NoPELayout.Layout p}
    {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} (raw : List Bool)
local notation "gs" => frontRows h fit pr
local notation "front" => network L gs eps K hp fs
local notation "g" => commit fit pr
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "z" => (fun i => terminalMid last front
    (stateAt (alphabet L) bs raw i).caches (stream (alphabet L) bs raw i))
local notation "entryAt" => inlet L (ordinaryRows h fit pr) g eps K hp fs raw

/-- The handoff's read entrance is protected even though its own proposal
is excluded from the preceding quiet interval. -/
theorem Before.absolute (w : Before h fit pr eps K hp fs 0 raw.get k) :
    (∀ i<raw.length+2+k, QuietPair L (g).A (z i)) ∧
    (∀ i≤raw.length+2+k, ClearAt fit (entryAt i)) := by
  constructor
  · intro i hi
    by_cases prompt : i<raw.length+2
    · let a : Fin (raw.length+2) := ⟨i,prompt⟩
      dsimp only
      rw [G2TerminalTransport.native_prompt L gs g eps K hp fs (alphabet L) raw (prompt_rows L raw) a]
      exact w.prompt a
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt prompt)
      dsimp only
      rw [native_feedback L gs g eps K hp fs (alphabet L) raw (prompt_rows L raw) j]
      exact w.feedback j (by omega)
  · intro i hi
    by_cases prompt : i<raw.length+2
    · exact clear_prompt fit (ordinaryRows h fit pr) g eps K hp fs raw w.positive ⟨i,prompt⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt prompt)
      exact clear_feedback fit (ordinaryRows h fit pr) g eps K hp fs raw w.positive j (w.state j (by omega))

theorem Pulse.absolute (w : Pulse h fit pr eps K hp fs 0 raw.get k) :
    let i := raw.length+2+k
    (∀ j < i, QuietPair L (g).A (z j)) ∧
    (∀ j ≤ i, ClearAt fit (entryAt j)) ∧ (∃ v, z i=pair v) ∧
    ∃ a : ℝ, 0<a ∧ proposed (g).A (z i)=a • marker L ∧
      proposed (g).A (z i) (exitSlot L)=a ∧ proposed (g).A (z i) (exitSlot L)≠0 := by
  obtain ⟨prior,clear⟩ := w.before.absolute raw
  refine ⟨prior,clear,?_⟩
  dsimp only
  rw [native_feedback L gs g eps K hp fs (alphabet L) raw (prompt_rows L raw) k]
  obtain ⟨a,pos,eq⟩ := w.fires
  have exit : proposed (g).A (feedbackZ L gs g eps K hp fs 0 raw.get k) (exitSlot L)=a := by
    rw [eq,Pi.smul_apply,marker_exit,smul_eq_mul,mul_one]
  exact ⟨feedback_paired _ _ _ _ _ _ _ _ _ w.before.positive k,a,pos,eq,exit,
    exit ▸ pos.ne'⟩

end

/-! ## Physical handoff and the reserved coordinates -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option quotPrecheck false

variable {p d r s h n k : ℕ} {L : NoPELayout.Layout p}
    {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} {seed : Phys p} {raw : Fin n→Bool}
local notation "gs" => frontRows h fit pr
local notation "g" => commit fit pr
local notation "read" => afterRead L gs g eps K hp fs seed raw
local notation "go" => run L (fullRows h fit pr) eps K hp fs seed raw

/-- The last instruction can use a live observation. Its obligation is a
logical evaluation on the actual post-reader vector. The two physical
scales below are produced by the network. -/
theorem Before.handoff (w : Before h fit pr eps K hp fs seed raw k)
    (last : ∀ x, read k=pair x → Silent L x → Free fit x →
      ∃ c : ℝ, 0<c ∧ Groups.run (G2DeployedParameters.rows fit pr) x=c • marker L) :
    Pulse h fit pr eps K hp fs seed raw k ∧
    ∃ b : ℝ, 0<b ∧ (go (k+1)).hidden=b • pair (marker L) := by
  obtain ⟨x,hx,silent,free,_,⟨a,ha,out⟩,b,hb,eq⟩ := w.output
  obtain ⟨c,hc,logical⟩ := last x hx silent free
  rw [full_run,logical,smul_smul] at out
  rw [full_run,logical,pair_smul,smul_smul] at eq
  exact ⟨⟨w,a*c,mul_pos ha hc,out⟩,b*c,mul_pos hb hc,eq⟩

/-- Coordinate form of the inclusive inlet bound, including the physical
output of the reserved groups before any of the original ordinary groups. -/
theorem Before.reserved (bits : List Bool)
    (w : Before h fit pr eps K hp fs 0 bits.get k) {l : ℕ}
    (room : l+(C7R9Network.width d-205)≤NoPELayout.workCount L)
    (i : ℕ) (hi : i≤bits.length+2+k) :
    let x := inlet L (ordinaryRows h fit pr) g eps K hp fs bits i
    ∃ v, x=pair v ∧ (∀ j, v (targetAt L j)=0) ∧ (∀ j : Fin l, v (extraAt room j)=0) ∧
      Groups.runBlocks eps K ((reserve p (hidden d r s) h).map widen) x =
        (fun b => BosProtocol.gainScale eps K b v)^[h] 1 • pair v := by
  intro x
  obtain ⟨v,eq,zero,free⟩ := ((w.absolute bits).2 i hi).extra room
  refine ⟨v,eq,zero,free,?_⟩
  have phys := reserve_blocks (w:=hidden d r s) (by have := L.base.room; omega : 0<p)
    eps K hp w.positive h (a:=1) one_pos v
  rw [one_smul] at phys
  exact congrArg (Groups.runBlocks eps K ((reserve p (hidden d r s) h).map widen)) eq |>.trans phys

end

/-! ## Zero padding for a common feed-forward width -/

section

open F4FixedFeedbackSchedule.GuardedBlock

/-- Append zero rows to the last hidden bank. The two physical rails,
the attention parameters, both normalizations and the FFN output bias
retain their original indices and values. -/
def wider {p H d r : ℕ} (extra : ℕ) (B : AttentionBlock.Parameters p H d r) :
    AttentionBlock.Parameters p H d (r+extra) :=
  withNeurons (s:=extra) B 0 0

theorem wider_step {p H d r : ℕ} (extra : ℕ) (B : AttentionBlock.Parameters p H d r)
    {t : ℕ} (past : AttentionBlock.History H t d) (x : Phys p) :
    AttentionBlock.step (wider extra B) past x = AttentionBlock.step B past x :=
  block_off B _ _ past x (fun _ => by simp [qmul])

end

/-! ## Width invariance of the native stream and all KV entries -/

section
open NoPEExactPathBridge CausalNetwork
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
open F4FixedFeedbackSchedule.GuardedBlock (extendCaches)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000

variable {p H d r : ℕ} (extra : ℕ)
    (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p H d r) (bits : List Bool)
local notation "wide" => (bs.map (wider extra))

private theorem wider_full (B : AttentionBlock.Parameters p H d r) (x : AttentionPrefix.Stream p) :
    AttentionBlock.full (wider extra B) x = AttentionBlock.full B x := by
  funext i
  have row := wider_step extra B (AttentionBlock.history B x i) (x i)
  rw [AttentionBlock.step_history B x i] at row
  have left := AttentionBlock.step_history (wider extra B) x i
  exact (congrArg Prod.fst left).symm.trans (congrArg Prod.fst row)

theorem wider_network (x : AttentionPrefix.Stream p) : full wide x=full bs x := by
  induction bs generalizing x with
  | nil => rfl
  | cons B bs ih => rw [List.map_cons,full,full,wider_full,ih]

theorem wider_state (i : ℕ) : (stateAt T wide bits i).hidden=(stateAt T bs bits i).hidden := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have prior (j : ℕ) (hj : j ≤ i) : stream T wide bits j = stream T bs bits j := by
        rw [←state_input,←state_input T bs,ih j (by omega)]
      rw [state_step,state_step T bs,state_history,state_history T bs,pass_history,pass_history,wider_network]
      exact full_causal bs _ _ i prior

theorem wider_stream : stream T wide bits=stream T bs bits := by
  funext i
  rw [←state_input,←state_input T bs,wider_state]

private theorem wider_history (x : AttentionPrefix.Stream p) (i : ℕ) :
    history wide x i=extendCaches (s:=extra) (fun _ => 0) (fun _ => 0) bs (history bs x i) := by
  induction bs generalizing x with
  | nil => rfl
  | cons B bs ih =>
    apply Prod.ext
    · rfl
    · change history (bs.map (wider extra)) (AttentionBlock.full (wider extra B) x) i =
        extendCaches (s:=extra) (fun _ => 0) (fun _ => 0) bs
          (history bs (AttentionBlock.full B x) i)
      rw [wider_full, ih]

theorem wider_caches (i : ℕ) : (stateAt T wide bits i).caches =
    extendCaches (s:=extra) (fun _ => 0) (fun _ => 0) bs (stateAt T bs bits i).caches := by
  rw [state_history,state_history T bs,wider_stream,wider_history]

theorem wider_mid (last : AttentionBlock.Parameters p H d r) (i : ℕ) :
    let net := wide ++ [wider extra last]
    let old := bs ++ [last]
    terminalMid (wider extra last) wide (stateAt T net bits i).caches (stream T net bits i) =
      terminalMid last bs (stateAt T old bits i).caches (stream T old bits i) := by
  have same := wider_stream extra T (bs++[last]) bits
  rw [List.map_append,List.map_singleton] at same
  dsimp only
  rw [state_history,state_history T (bs++[last]),terminalMid_history,terminalMid_history,
    same,wider_network]
  rfl

private theorem wider_layer (x : AttentionPrefix.Stream p) (j : Fin bs.length) :
    layerInput wide x (Fin.cast (List.length_map (wider extra)).symm j) = layerInput bs x j := by
  induction bs generalizing x with
  | nil => exact Fin.elim0 j
  | cons B bs ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · change layerInput (bs.map (wider extra)) (AttentionBlock.full (wider extra B) x)
        (Fin.cast (List.length_map (wider extra)).symm k) = layerInput bs (AttentionBlock.full B x) k
      rw [wider_full,ih]

theorem wider_input (i : ℕ) (j : Fin bs.length) :
    passInput wide (stateAt T wide bits i).caches (stream T wide bits i)
      (Fin.cast (List.length_map (wider extra)).symm j) =
    passInput bs (stateAt T bs bits i).caches (stream T bs bits i) j := by
  rw [state_history,state_history T bs,passInput_history,passInput_history,wider_stream,wider_layer]

end

/-! ## Common-width access to protected rows and the exit proposal -/

section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
open CausalNetwork NoPEExactPathBridge
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option quotPrecheck false

/-- Pad the terminal side of a common width r+s. In particular s can
include six more gates than the original cleanup. No layer is appended. -/
def widerTerminal {p H d s : ℕ} (r : ℕ) (B : AttentionBlock.Parameters p H d s) :
    AttentionBlock.Parameters p H d (r+s) :=
  (Nat.add_comm s r) ▸ wider r B

theorem widerTerminal_step {p H d s t : ℕ} (r : ℕ) (B : AttentionBlock.Parameters p H d s)
    (past : AttentionBlock.History H t d) (x : Phys p) :
    AttentionBlock.step (widerTerminal r B) past x=AttentionBlock.step B past x := by
  have change_width {a b : ℕ} (e : a=b) (A : AttentionBlock.Parameters p H d a) :
      AttentionBlock.step (show AttentionBlock.Parameters p H d b from e ▸ A) past x =
      AttentionBlock.step A past x := by subst b; rfl
  exact (change_width (Nat.add_comm s r) (wider r B)).trans (wider_step r B past x)

variable {p d r s h k : ℕ} {L : NoPELayout.Layout p}
    {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} (raw : List Bool) (extra : ℕ)
local notation "gs" => frontRows h fit pr
local notation "front" => network L gs eps K hp fs
local notation "g" => commit fit pr
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "wide" => ((front).map (wider extra))
local notation "net" => (wide ++ [wider extra last])
local notation "z" => (fun i => terminalMid (wider extra last) wide
    (stateAt (alphabet L) net raw i).caches (stream (alphabet L) net raw i))
local notation "atRow" => (fun i j => passInput net
    (stateAt (alphabet L) net raw i).caches (stream (alphabet L) net raw i) j)

/-- The row entering the reserve and the proposal before the commit
are invariant under common zero padding of the feed-forward width. -/
theorem Before.widened (w : Before h fit pr eps K hp fs 0 raw.get k) :
    (∀ i<raw.length+2+k, QuietPair L (g).A (z i)) ∧
    (∀ i≤raw.length+2+k, ∀ j : Fin (net).length, j.val=4 → ClearAt fit (atRow i j)) := by
  obtain ⟨quiet,clear⟩ := w.absolute raw
  constructor
  · intro i hi
    dsimp only
    rw [wider_mid]
    exact quiet i hi
  · intro i hi j hj
    have original := clear i hi
    unfold inlet at original
    have transport := wider_input extra (alphabet L) (front ++ [last]) raw i
    let idx : Fin (front ++ [last]).length := ⟨4,by
      simp [network,C7R3ReaderPrefix.net,frontRows,clocks]⟩
    specialize transport idx
    have rewrite_input (xs ys : Network p 2 p (2+hidden d r s+extra)) (eq : xs=ys)
        (a : Fin xs.length) (b : Fin ys.length) (ab : a.val=b.val) :
        passInput xs (stateAt (alphabet L) xs raw i).caches (stream (alphabet L) xs raw i) a =
        passInput ys (stateAt (alphabet L) ys raw i).caches (stream (alphabet L) ys raw i) b := by
      subst ys
      rw [Fin.ext ab]
    dsimp only
    rw [rewrite_input net ((front++[last]).map (wider extra))
      (by rw [List.map_append,List.map_singleton]) j (Fin.cast (List.length_map _).symm idx) hj,
      transport]
    exact original

theorem Pulse.widened (w : Pulse h fit pr eps K hp fs 0 raw.get k) :
    let i := raw.length+2+k
    (∀ j < i, QuietPair L (g).A (z j)) ∧
    (∀ j ≤ i, ∀ l : Fin (net).length, l.val=4 → ClearAt fit (atRow j l)) ∧
    (∃ v, z i=pair v) ∧
    ∃ a : ℝ, 0<a ∧ proposed (g).A (z i)=a • marker L ∧
      proposed (g).A (z i) (exitSlot L)=a ∧ proposed (g).A (z i) (exitSlot L)≠0 := by
  obtain ⟨quiet,clear⟩ := w.before.widened raw extra
  refine ⟨quiet,clear,?_⟩
  dsimp only
  rw [wider_mid]
  exact (w.absolute raw).2.2

end

/-! ## Budget installation and the empty-word pulse -/

section
open G2TerminalTransport C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords G2DeployedParameters
open C7R9Network (width stored Live)
open PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable (H : ℕ) {p q h n : ℕ} {L : NoPELayout.Layout p}
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (old : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "rs" => armedRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "go" => run L (fullRows H fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) (stored d x 0) (ref j).hidden (go j).hidden)
local notation "upto" => Before H fit net eps K hp fs seed raw
variable (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical rs (packet d vals)
local notation "ex" => Execution D work m rs fit eps K hp fs old seed raw rfl
local notation "digital" => (fun i : Fin 35 => NoPELayout.digital L (i.castLE fit.digital))

/-- The budget and round counters are read from the enlarged stack. All
caller registers have a common physical carrier at the end of setup. -/
structure Setup (k : ℕ) (y : List Bool) : Prop where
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

theorem install {C : ℕ} (hK : 0<K) (e : ex C t b c v z) (hn : 0<n) :
    ∃ k y, Setup H D work m safe fit eps K hp P old seed raw t b c v z k y := by
  obtain ⟨k,y,a⟩ := armed_setup D work m safe fit eps K hp P old seed raw t b c v z hK e hn
  have seg := caller_path hK e (k+2) a.live a.selected
  have lift (j : ℕ) (hj : j≤k+2) :=
    mirror_on H fit net eps K hp fs seed raw hK seg (t+2+j) (by omega)
  exact ⟨k,y,a.limit,a.value,a.live,a.selected,
    fun j hj => (lift j hj).frame (a.trace j hj),
    fun j hj i => (lift j hj).read (a.controls j hj i),
    fun i => (lift _ le_rfl).read (a.registers i),
    (lift _ le_rfl).read a.budget,(lift _ le_rfl).read a.round,
    protect H fit net eps K hp fs seed raw hK seg (raw_pass H hK)⟩

local notation "cleared" => BudgetTape.outer d safe (BudgetTape.cleared d vals)

structure Fired : Prop where
  pulse : Pulse H fit net eps K hp fs seed raw (t+3)
  clear : same (t+3) cleared
  pc : reads L (go (t+3)).hidden (controlAt L ((8 : Fin 9).castLE fit.controls)) 1
  tag : reads L (go (t+3)).hidden (callerAt fit (BudgetTape.tag d safe 0)) 1
  low : reads L (go (t+3)).hidden (exitSlot L) 0

theorem fire {C : ℕ} (hK : 0<K) (e : ex C t b c v z) (hn : n=0) :
    Fired H D work m safe fit eps K hp P old seed raw t b c v z := by
  have a := armed_empty D work m safe fit eps K hp P old seed raw t b c v z hK e hn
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
  have seg := caller_path hK e 1 live steps
  have link := mirror_on H fit net eps K hp fs seed raw hK seg (t+3) (by omega)
  obtain ⟨b',pos,eq⟩ := caller_output H hK e 1 live steps
  rw [eq2,flare_image] at eq
  exact ⟨⟨protect H fit net eps K hp fs seed raw hK seg (raw_pass H hK),b',pos,eq⟩,
    link.frame a.clear,link.read a.pc,link.read a.tag,link.read a.low⟩

structure Loaded (C : ℕ) : Prop where
  publication : Publication H D work m rs fit eps K hp fs old seed raw rfl C t b c v z
  release : upto (t+2)
  empty : n=0 → Fired H D work m safe fit eps K hp P old seed raw t b c v z
  nonempty : 0<n → ∃ k y, Setup H D work m safe fit eps K hp P old seed raw t b c v z k y

theorem loaded {C : ℕ} (hK : 0<K) (e : ex C t b c v z) :
    Loaded H D work m safe fit eps K hp P old seed raw t b c v z C :=
  ⟨publish H hK e (release_path e),
    protect H fit net eps K hp fs seed raw hK (release_path e) (raw_pass H hK),
    fire H D work m safe fit eps K hp P old seed raw t b c v z hK e,
    install H D work m safe fit eps K hp P old seed raw t b c v z hK e⟩

end

/-! ## Continuation by a fixed caller -/

section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters G2TerminalTransport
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
local notation "X" => Coupled.logical next (packet d vals)

local notation "J" => (commit fit net).A
variable (H : ℕ)
local notation "fg" => frontRows H fit net
local notation "loop" => feedbackZ L fg (commit fit net) eps K hp fs seed raw
local notation "upto" => Before H fit net eps K hp fs seed raw

/-- A caller may be chosen before deployment. While its reader is idle,
only logical instruction facts are required. The next output may fire. -/
def Continuation (D : C7R6SearchBank.Ports q) (ops : List (Groups.Group q h))
    (M : ℕ) (code : List (Groups.Group (base (C7R4CommonRead.w M q+4)) s))
    (layout : Fits (C7R4CommonRead.w M q+4) L) (epsilon gain : ℚ)
    (pos : 0<epsilon) (fields : List (List Bool)) (init : Phys p) (bits : Fin n→Bool)
    (six : fields.length=6) (time : ℕ) (x y : Bool) (u' w' : List Bool) : Prop :=
  let dim := C7R4CommonRead.w M q+4
  let pr := program D ops M code
  let states := Coupled.logical code (packet dim (data n fields six x u' (y::w')))
  ∀ k, (∀ j≤k, Live dim (states j)) → (∀ j<k, Waiting dim (states j) (states (j+1))) →
    Before H layout pr epsilon gain pos fields init bits (time+2+k) ∧
    ∃ a : ℝ, 0<a ∧ proposed (commit layout pr).A
      (feedbackZ L (frontRows H layout pr) (commit layout pr) epsilon gain pos fields init bits (time+2+k)) =
      a • push (move layout) (stored dim (Groups.run code (states k)) 0)

theorem continue_caller (hK : 0<K) (e : ex) :
    Continuation H P work m next fit eps K hp fs seed raw hf t b c v z := by
  intro k live steps
  exact ⟨protect H fit net eps K hp fs seed raw hK (caller_path hK e k live steps) (raw_pass H hK),
    caller_output H hK e k live steps⟩

theorem caller_pulse (path : Continuation H P work m next fit eps K hp fs seed raw hf t b c v z)
    (k : ℕ) (live : ∀ j≤k, Live d (X j)) (steps : ∀ j<k, Waiting d (X j) (X (j+1)))
    (selected : Groups.run next (X k)=flare d) :
    Pulse H fit net eps K hp fs seed raw (t+2+k) := by
  obtain ⟨pre,a,pos,propEq⟩ := path k live steps
  refine ⟨pre,a,pos,?_⟩
  change proposed J (loop (t+2+k))=a • push (move fit) (stored d (Groups.run next (X k)) 0) at propEq
  rwa [selected,flare_image] at propEq

end

/-! ## Deployment from empty KV -/

section
open C7DeployedLayout C7FixedTrialToRecords
open G2DeployedParameters (groups gain gain_pos config Costs Plan)
open G2TerminalTransport (armedRows shield shield_safe)
open C7R9Tap (base)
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

/-- Generic caller interface. Unlike the specialized budget application,
the caller is arbitrary. Its size enters the table at the start. -/
def WithPrefix : Prop :=
  ∀ (H m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    let net := C7R9Handoff.program (ports B) work m next
    let P := config costs p (H+groups net) eps
    let K : ℚ := gain eps
    Fixed H fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        Publication H (ports B) work m next fit eps K hp P.payloads old seed raw rfl
          publicationCoefficient t b c v z ∧
        Before H fit net eps K hp P.payloads seed raw (t+2) ∧
        Continuation H (ports B) work m next fit eps K hp P.payloads seed raw rfl t b c v z ∧
        Charge P n t ∧ (n≤1 → t=ConstantParserPrefixCost.parserTicks P.payloads) ∧
        (2≤n → ∃ tr, PrefixTrials H B radius m next fit eps K hp P.payloads seed raw t tr)

theorem bind_with (src : ReferenceDispatch prog st pin pout) :
    WithPrefix prog st pin pout := by
  intro H m s next p L fit eps hp costs net P K
  refine ⟨fixed H fit net eps hp costs,?_⟩
  intro old seed n raw
  obtain ⟨t,b,c,v,z,e,charge,small,long⟩ := src H m s next L fit eps hp costs old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  have seg := release_path e
  have real := publish H hK e seg
  refine ⟨t,b,c,v,z,real,protect H fit net eps K hp P.payloads seed raw hK seg (raw_pass H hK),
    continue_caller H hK e,charge,small,?_⟩
  intro hn
  obtain ⟨tr,trial⟩ := long hn
  exact ⟨tr,publish_trials H e real trial⟩

theorem from_empty_kv_with : WithPrefix program entry inputPort outputPort :=
  bind_with program entry inputPort outputPort reference

/-- The table, including H vacant groups, determines the loaded fields before
any word is supplied. Both branches use the same compiled network. -/
def ForPrefix (H m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs) : Prop :=
  let rs := armedRows (rawWidth q k m+4) safe
  let net := C7R9Handoff.program (ports B) work m rs
  let P := config costs p (H+groups net) eps
  let K : ℚ := gain eps
  Fixed H fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        Loaded H (ports B) work m safe fit eps K hp P old seed raw t b c v z publicationCoefficient ∧
        Charge P n t ∧ (n≤1 → t=ConstantParserPrefixCost.parserTicks P.payloads) ∧
        (2≤n → ∃ tr, PrefixTrials H B radius m rs fit eps K hp P.payloads seed raw t tr)

def PrefixDispatch : Prop :=
  ∀ (H m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    ForPrefix prog st pin pout H m safe L fit eps hp costs

theorem bind_prefix (src : ReferenceDispatch prog st pin pout) :
    PrefixDispatch prog st pin pout := by
  intro H m safe p L fit eps hp costs
  unfold ForPrefix
  intro rs net P K
  refine ⟨fixed H fit net eps hp costs,?_⟩
  intro old seed n raw
  obtain ⟨t,b,c,v,z,e,charge,small,long⟩ := src H m _ rs L fit eps hp costs old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  have real := loaded H (ports B) work m safe fit eps K hp P old seed raw t b c v z hK e
  refine ⟨t,b,c,v,z,real,charge,small,?_⟩
  intro hn
  obtain ⟨tr,trial⟩ := long hn
  exact ⟨tr,publish_trials H e real.publication trial⟩

theorem from_empty_kv : PrefixDispatch program entry inputPort outputPort :=
  bind_prefix program entry inputPort outputPort reference

def MachinePrefix : Prop :=
  ∀ (H : ℕ) {mq alphabet : ℕ} (M : Machine.Program mq alphabet) (q₀ : Fin mq)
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
        ForPrefix prog st pin pout H a.m (shield_safe (plan M) q k) L fit eps hp a.costs

theorem machine_prefix (src : PrefixDispatch prog st pin pout) :
    MachinePrefix prog st pin pout := by
  intro H mq alphabet M q₀ plan eps hp a d shape root hr L fit
  have capacity := (square_work d shape root hr).1
  have room : MachineCircuit.width mq alphabet + (width d - 205) ≤ NoPELayout.workCount L :=
    le_trans (Nat.add_le_add_right (Nat.le_add_left _ a.shape.reserve) _) capacity
  refine ⟨a.size.symm,?_,?_,src H a.m (shield_safe (plan M) q k) L fit eps hp a.costs⟩
  · change 24+(numbering q₀ a.shape a.size q₀).val=24
    rw [numbering_first]
  · let e : Fin (MachineCircuit.width mq alphabet) ↪ Fin (root*root) :=
      ⟨extraAt room,extra_injective room⟩
    refine ⟨(MachineCircuit.regIndex mq alphabet).toEmbedding.trans e,fun i => ⟨?_,?_⟩⟩
    · exact NoPELayout.compiled_range L _
    · exact extra_disjoint fit room _

theorem from_empty_kv_machine : MachinePrefix program entry inputPort outputPort :=
  machine_prefix program entry inputPort outputPort from_empty_kv

end

end
end Coconut.G2TargetPrefix
