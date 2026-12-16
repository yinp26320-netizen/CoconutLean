import Coconut.F3PhysicalClock

namespace Coconut.F3DualReturn
open F3CoefficientRun ExecutedPrice.RealClock
open F3CoefficientRun.FrontSpace (Host Aux q k prod rowPort rowRet)
open ProductCell (Word)
open Inlet (Tape)
open ComputedMomentAccumulator (Records)
open NoPECoefficientDivisionTM2Writeback (Sym)
open C7R6StackTable (Config halted)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {D : ℕ}

/-! One multiplier and one accumulator live on the same physical table.
Times below count table instructions, before the three-group expansion. -/
abbrev State (D : ℕ) := Config (q D) 4 k
abbrev Bank := ParallelStore.Bank 4 k
def atTime (P : Host D) (x : State D) (i : ℕ) := (ParallelStore.next P)^[i] x
def apart (D : ℕ) (v : Fin (q D)) := ∀ s, v ≠ (FrontSpace.exit D).tag s

theorem above {i : Fin (q D)} (h : D+3 < i.val) : apart D i := by
  intro s eq
  have : i.val = D+2+(if s then 1 else 0) := congrArg Fin.val eq
  split at this <;> omega

structure Path (P : Host D) (x y : State D) (n : ℕ) : Prop where
  last : atTime P x n = y
  live : ∀ i < n, ¬halted P.control (atTime P x i)
  first : ∀ i < n, apart D (atTime P x i).pc
  save : ∀ i ≤ n, ∀ j : Fin k, j.val ≤ 7 → (atTime P x i).stacks j = x.stacks j

variable {P : Host D} {x y z : State D} {m n : ℕ}
theorem jump (h : atTime P x m = y) (i : ℕ) : atTime P x (m+i) = atTime P y i := by
  unfold atTime at *
  rw [Nat.add_comm,Function.iterate_add_apply,h]

theorem Path.join (a : Path P x y m) (b : Path P y z n) : Path P x z (m+n) := by
  refine ⟨(jump a.last _).trans b.last,?_,?_,?_⟩
  · intro i hi
    by_cases l : i < m
    · exact a.live i l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ i)
    rw [jump a.last]
    exact b.live j (by omega)
  · intro i hi
    by_cases l : i < m
    · exact a.first i l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ i)
    rw [jump a.last]
    exact b.first j (by omega)
  intro i hi j hj
  by_cases l : i ≤ m
  · exact a.save i l j hj
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ i)
  have h := a.save _ le_rfl j hj
  rw [a.last] at h
  rw [jump a.last]
  exact (b.save t (by omega) j hj).trans h

theorem row_external {j : Fin k} (h : j.val ≤ 7) : F3ShiftRow.external (Front.site D) j := by
  intro k e
  have : 89+(36+k.val)=j.val := congrArg Fin.val e
  omega

theorem mul_external {j : Fin k} (h : j.val ≤ 7) : ∀ a, (prod D).lane a ≠ j := by
  intro a e
  have : 89+(0+a.val)=j.val := congrArg Fin.val e
  omega

open C7R6StackTable (run)
open F3ShiftRow (bits)
open Coconut.ExecutedPrice.RealClock.Dual (start input output load cleared tagged scatter run_same ticks)

theorem transfer_path {T : Host D} {x y : State D} {t : ℕ}
    (g : Load.Path T x y t) : Path T x y t := by
  refine ⟨g.last,fun i h => (g.live i h).2,?_,fun i h _ hi => g.save i h _ (row_external hi)⟩
  intro i h
  obtain ⟨j,e⟩ := (g.live i h).1
  have same : (Load.pc D j).val = (atTime T x i).pc.val := congrArg Fin.val e
  have := (Load.bounds D j).1
  exact above (by omega)

/-- After the row's own return there is exactly one continuation
instruction. It leaves stacks 125..130 empty for the next invocation. -/
def head (D : ℕ) (b : Bank) (z : Bool) (word m : Word) : State D :=
  ⟨Front.headPC D z,F3ShiftRow.file (Front.site D) b
    (F3ShiftRow.b8 [] [] [] [] [] [] (bits word) (bits m))⟩

theorem back {P : Host D} {A : Aux D} {b : Bank} {w : Row}
    {n : ℕ} {m y : Word} {z : Bool} {τ : ℕ → ℕ}
    (g : F3ShiftRow.Return (Front.site D) (Front.program P A) b w n m z y τ) :
    Path (Front.program P A) (F3ShiftRow.position (Front.site D) b w)
      (head D b z y (nextMarks m)) (τ n+1) := by
  let T := Front.program P A
  let u := F3ShiftRow.position (Front.site D) b w
  let r := F3ShiftRow.exitFile m z y (Front.site D) b
  let c := atTime T u
  have last : c (τ n) = r := g.run.last
  obtain ⟨st,live,_⟩ := Front.resume P A z r.stacks
  have done : c (τ n+1) = head D b z y (nextMarks m) := by
    change (ParallelStore.next T)^[τ n+1] u = _
    rw [Function.iterate_succ_apply',g.run.last]
    exact st
  refine ⟨done,?_,?_,?_⟩
  · intro i hi
    change ¬halted T.control (c i)
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
    · rw [h,last]; exact live
    exact (g.run.live i h).2
  · intro i hi
    apply above
    change D+3 < (c i).pc.val
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
    · rw [h,last]
      change D+3 < D+2^24+2^23+(if z then 1 else 0)
      omega
    obtain ⟨a,ha⟩ := (g.run.live i h).1
    have e : D+2^24+a.val = (c i).pc.val := congrArg Fin.val ha
    omega
  · intro i hi j hj
    change (c i).stacks j = u.stacks j
    rcases hi.eq_or_lt with rfl|lt
    · have keep : (c (τ n)).stacks j = u.stacks j :=
        g.run.save (τ n) le_rfl j (row_external hj)
      rw [done]
      rw [last] at keep
      exact keep
    exact g.run.save _ (Nat.le_of_lt_succ lt) j (row_external hj)

/-- A Steps witness may end at any time before .out. The same-table
walk to .out bounds that prefix and supplies the missing final label.
The scatter instruction is already counted by the original pair theorem. -/
theorem until_scatter (P : Host D) (A : Aux D) (b : Bank) (s sn sd : Bool)
    (count acc m a x f y : Word) (t : ℕ) :
    let T := Dual.table P A
    let M := ProductBlock.attach (prod D) A
    let u := start D b s sn sd count acc m a x f y
    let c := fun i => (ParallelStore.next T)^[i] u
    ProductBlock.Steps (prod D) M u (c t) (ticks a x f y) t →
    ∀ i ≤ t, D+3 < (c i).pc.val ∧ ∀ j : Fin k, j.val ≤ 7 → (c i).stacks j = b j := by
  intro T M u c short
  let b₀ := load D b sd count acc m
  obtain ⟨d,st,_,_,go,last,_,_,_,_⟩ := run_same (tagged P) A b₀ s sn a x f y
  have le : t ≤ d := by
    by_contra! lt
    obtain ⟨j,ne,hj⟩ := (short.bounds.2.2.2.1 d lt).1
    exact ne ((prod D).pc.injective (hj.symm.trans (congrArg C7R6StackTable.Config.pc last)))
  have eq : ∀ i ≤ d, c i = run M u i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro h
      have hstep : run M u (i+1) = ParallelStore.next T (run M u i) := (go i h).1.symm
      rw [hstep,← ih (by omega)]
      exact Function.iterate_succ_apply' _ _ _
  intro i hi
  rw [eq i (hi.trans le)]
  constructor
  · rcases (hi.trans le).eq_or_lt with e|lt
    · have out : (run M u d).pc = (prod D).pc .out := congrArg C7R6StackTable.Config.pc last
      rw [e,out]
      change D+3 < D+23+(FrontSpace.mulIndex .out).val
      omega
    obtain ⟨j,_,hj⟩ := (st.bounds.2.2.2.1 i lt).1
    have pc : (run M u i).pc = (prod D).pc j := hj
    rw [pc]
    change D+3 < D+23+(FrontSpace.mulIndex j).val
    omega
  intro j hj
  have keep : (run M u i).stacks j = u.stacks j :=
    st.bounds.2.2.2.2 i (hi.trans le) j (mul_external hj)
  rw [keep]
  change ProductBlock.file (prod D) b₀ _ j = _
  rw [ProductBlock.file_off _ _ _ _ (mul_external hj)]
  exact F3ShiftRow.file_off (Front.site D) _ _ (i:=j) (row_external hj)

theorem head_empty (b : Bank) (z : Bool) (y m : Word) (j : Fin k)
    (lo : 125 ≤ j.val) (hi : j.val ≤ 130) :
    (head D b z y m).stacks j = [] := by
  let i : Fin 8 := ⟨j.val-125,by omega⟩
  have lt : i.val < 6 := by dsimp [i]; omega
  have eq : j = (Front.site D).p i := by
    apply Fin.ext
    change j.val = 89+(36+(j.val-125))
    omega
  rw [eq]
  change F3ShiftRow.file (Front.site D) b (F3ShiftRow.b8 [] [] [] [] [] [] (bits y) (bits m)) _ = _
  rw [F3ShiftRow.file_at]
  have blank (r : Fin 8) (hr : r.val < 6) :
      F3ShiftRow.b8 [] [] [] [] [] [] (bits y) (bits m) r = [] := by
    fin_cases r <;> first | rfl | exact (by simp at hr)
  exact blank i lt

open ProductBlock (file pos first)
open C7R6StackTable (pack regIndex data stack values carrier)
open F3ShiftRow (Bank8 external position)

/-- The complete original Dual.pair result plus two observations on the
same prefix and its actual final bank. -/
theorem safe {α : Type} {fetch : α → Request α} {u v : α} {f : Factors}
    {m r w : ℕ} {R : ComputedMomentAccumulator.Records (m+1)} {j : Fin (m+1)}
    (hp : fetch u = .pair v f) (h : FactorsAt R r w j f)
    (inj : Function.Injective R.nodes) (posWeight : 0 < R.weightNumerators j)
    (P : Host D) (A : Aux D) (base : Bank8 k) (s : Bool) (acc marks : Word)
    (counted : marks.length = 2*j.val) (B : ℕ)
    (room : dividerSpan w ≤ B) (width : acc.length ≤ B+3*j.val) :
    ∃ a x b y count : Word, ∃ sn sd : Bool,
      f = ⟨Mul.outer false false [] x a,Mul.outer false false [] y b,
        count.map Sym.digit,sn,sd⟩ ∧
      let T := Dual.table P A
      let M := ProductBlock.attach (prod D) A
      let p := Mul.finishWord x a []
      let d := Mul.finishWord y b []
      let cfg := Shift.atPC .start p count [] d.reverse sn sd
      let l := ticks a x b y
      let r₀ := transfer x y p d + 1
      let e := start D base s sn sd count acc marks a x b y
      let c := fun i => (ParallelStore.next T)^[i] e
      ∃ t n z word τ,
        ProductBlock.Steps (prod D) M e (c t) l t ∧
        c (t+1) = Load.frame (D:=D) (cleared D base) s sn sd count acc marks 0 y x p [] d ∧
        c (t+1+r₀) = position (Front.site D) (cleared D base) (.native cfg s acc marks) ∧
        F3ShiftRow.Return (Front.site D) T (cleared D base) (.native cfg s acc marks)
          n marks z word τ ∧
        l+r₀ ≤ bridgeCap w ∧ n ≤ rowCap B (m+1) ∧
        (step (link fetch))^[l+r₀+1+(n+1)] (.call (.pull u) s acc marks) =
          .call (.pull v) z word (nextMarks marks) ∧
        F3CoefficientRun.signed z word = F3CoefficientRun.signed s acc +
          4^j.val * rowTerm R (ellOf (m+1)) r j ∧
        word.length ≤ B + 3*(j.val+1) ∧
        let k₀ := t+1+(r₀+(τ n+1))
        l+(r₀+(n+1)) ≤ k₀ ∧ k₀ ≤ 17*l+(r₀+(12*n+1)) ∧
        ParallelStore.Walk T c k₀ ∧ (c k₀).pc = Front.headPC D z ∧
        (c k₀).stacks (rowPort 6) = bits word ∧
        (c k₀).stacks (rowPort 7) = bits (nextMarks marks) ∧
        (∀ i, external (Front.site D) i → (c k₀).stacks i = cleared D base i) ∧
        (∀ i<k₀, ∀ g, (c i).pc ≠ Front.headPC D g) ∧
        (ParallelStore.steps T k₀).length = 3*k₀ ∧
        Groups.run (ParallelStore.steps T k₀) (pack e 0) = pack (c k₀) 0 ∧
        (∀ h ≤ 3*k₀, let val := Groups.run ((ParallelStore.steps T k₀).take h) (pack e 0)
          ScaleBounds.Bounded 1 val ∧ val (regIndex (q D) 4 k carrier)=1 ∧
          ∀ i, val (regIndex (q D) 4 k (data i)) = values (c (h/3)) 0 i) ∧
        (∀ i < k₀, (c i).pc.val ≠ D+2 ∧ (c i).pc.val ≠ D+3 ∧
          ∀ j : Fin k, j.val ≤ 7 → (c i).stacks j = base j) ∧
        ∀ j : Fin k, 125 ≤ j.val → j.val ≤ 130 → (c k₀).stacks j = [] := by
  obtain ⟨a,x,b,y,count,sn,sd,fact,t,n,z,word,τ,st,wipe,shift,ret,bridge,cap,
    logical,value,wide,lower,upper,walk,atPC,raw,ks,keep,early,len,run₀,groups⟩ :=
    Dual.pair hp h inj posWeight P A base s acc marks counted B room width
  refine ⟨a,x,b,y,count,sn,sd,fact,?_⟩
  intro T M p d cfg l r₀ e c
  refine ⟨t,n,z,word,τ,st,wipe,shift,ret,bridge,cap,logical,value,wide,?_⟩
  intro k₀
  refine ⟨lower,upper,walk,atPC,raw,ks,keep,early,len,run₀,groups,?_,?_⟩
  · have startSeg := until_scatter P A base s sn sd count acc marks a x b y t st
    let w₀ := Load.frame (D:=D) (cleared D base) s sn sd count acc marks 0 y x p [] d
    have atWipe : c (t+1)=w₀ := wipe
    have pre := transfer_path (Load.prepare (Load.installed (tagged P) A)
      (cleared D base) s sn sd count acc marks p x d y)
    have post := back (P:=Load.attach (tagged P)) (A:=A) ret
    have rest : Path T w₀ (head D (cleared D base) z word (nextMarks marks))
        (r₀+(τ n+1)) := pre.join post
    intro i lt
    by_cases hi : i ≤ t
    · obtain ⟨large,saved⟩ := startSeg _ hi
      change D+3 < (c i).pc.val at large
      exact ⟨by omega,by omega,saved⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ i by omega)
    have hj : j < r₀+(τ n+1) := by unfold k₀ at lt; omega
    have glue : c (t+1+j) = atTime T w₀ j := jump (P:=T) (x:=e) atWipe j
    rw [glue]
    have away := rest.first j hj
    refine ⟨fun eq => away false (Fin.ext eq),fun eq => away true (Fin.ext eq),?_⟩
    intro i hi
    rw [rest.save j hj.le i hi]
    change F3ShiftRow.file (Front.site D) (cleared D base) _ i = _
    rw [F3ShiftRow.file_off (Front.site D) _ _ (i:=i) (row_external hi)]
    exact ProductBlock.file_off _ _ _ _ (mul_external hi)
  · have post := back (P:=Load.attach (tagged P)) (A:=A) ret
    have atShift : atTime T e (t+1+r₀) =
        position (Front.site D) (cleared D base) (.native cfg s acc marks) := shift
    have last : c k₀ = head D (cleared D base) z word (nextMarks marks) := by
      unfold k₀
      rw [← Nat.add_assoc]
      exact (jump atShift _).trans post.last
    rw [last]
    exact head_empty _ _ _ _

end
end Coconut.F3DualReturn
