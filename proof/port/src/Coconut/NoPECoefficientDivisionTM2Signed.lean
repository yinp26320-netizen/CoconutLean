import Coconut.NoPECoefficientDivisionTM2Cursor

/-! A single native TM2 division program. The unsigned halt leaf
jumps into sign correction with the same packed frame and quotient.
Stack projections below are used only in the correctness proof. -/
namespace Coconut.NoPECoefficientDivisionTM2Signed
open Turing
namespace U
export NoPECoefficientDivisionTM2Cursor (Port Reg A PC Cfg Stmt code runs native_row encode)
export NoPECoefficientDivisionTM2Writeback (Sym)
end U
namespace W
export NoPECoefficientDivisionTM2Writeback (Port Reg PC Cfg Stmt code runs encode cursor_to_native)
end W
open NoPECoefficientDivisionBank (Ready rem divisor row)
open NoPECoefficientDivisionWriteback (Frame start num decode entered)
open NoPECoefficientDivisionCursor (ticksRow)

abbrev PC := Sum U.PC W.PC
abbrev Cfg := TM2.Cfg U.A PC U.Reg
abbrev Stmt := TM2.Stmt U.A PC U.Reg

def magPC : Option U.PC → Option PC
  | some l => some (.inl l)
  | none => some (.inr .scanR)

def magCfg (c : U.Cfg) : Cfg := ⟨magPC c.l,c.var,c.stk⟩

def liftMag : U.Stmt → Stmt
  | .push k f q => .push k f (liftMag q)
  | .peek k f q => .peek k f (liftMag q)
  | .pop k f q => .pop k f (liftMag q)
  | .load f q => .load f (liftMag q)
  | .branch f q r => .branch f (liftMag q) (liftMag r)
  | .goto f => .goto (Sum.inl ∘ f)
  | .halt => .goto (fun _ => .inr .scanR)

theorem mag_aux (q : U.Stmt) (v : U.Reg) (s : ∀ k, List (U.A k)) :
    TM2.stepAux (liftMag q) v s = magCfg (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | branch f q r hq hr => cases hf : f v <;> simp [liftMag,hq,hr,hf]
  | push k f q ih | peek k f q ih | pop k f q ih | load f q ih =>
    simp [liftMag,ih]
  | goto f => rfl
  | halt => rfl

def signPort : W.Port → U.Port
  | .rl => .rl
  | .rr => .rr
  | .ql => .ql
  | .qr => .qr

def toCommon (v : W.Reg) : U.Reg := ⟨v.polarity,v.opposite,v.seen,v.carry,v.cell⟩
def toWriteback (v : U.Reg) : W.Reg := ⟨v.polarity,v.opposite,v.a,v.b,v.cell⟩

def signStacks (il ir : List U.Sym) (s : ∀ k, List (NoPECoefficientDivisionTM2Writeback.A k))
    (k : U.Port) : List (U.A k) :=
  match k with
    | .il => il
    | .ir => ir
    | .rl => s .rl
    | .rr => s .rr
    | .ql => s .ql
    | .qr => s .qr

def signCfg (il ir : List U.Sym) (c : W.Cfg) : Cfg :=
  ⟨c.l.map Sum.inr,toCommon c.var,signStacks il ir c.stk⟩

theorem sign_stack_read (il ir : List U.Sym)
    (s : ∀ k, List (NoPECoefficientDivisionTM2Writeback.A k)) (k : W.Port) :
    signStacks il ir s (signPort k) = s k := by cases k <;> rfl

theorem sign_stack_write (il ir : List U.Sym)
    (s : ∀ k, List (NoPECoefficientDivisionTM2Writeback.A k)) (k : W.Port) (x : List U.Sym) :
    Function.update (signStacks il ir s) (signPort k) x =
      signStacks il ir (Function.update s k x) := by
  funext j
  cases k <;> cases j <;> simp [signStacks,signPort,Function.update]

def liftSign : W.Stmt → Stmt
  | .push k f q => .push (signPort k) (f ∘ toWriteback) (liftSign q)
  | .peek k f q => .peek (signPort k) (fun v x => toCommon (f (toWriteback v) x)) (liftSign q)
  | .pop k f q => .pop (signPort k) (fun v x => toCommon (f (toWriteback v) x)) (liftSign q)
  | .load f q => .load (toCommon ∘ f ∘ toWriteback) (liftSign q)
  | .branch f q r => .branch (f ∘ toWriteback) (liftSign q) (liftSign r)
  | .goto f => .goto (Sum.inr ∘ f ∘ toWriteback)
  | .halt => .halt

@[simp] theorem writeback_common (v : W.Reg) : toWriteback (toCommon v) = v := by
  cases v; rfl

theorem sign_aux (q : W.Stmt) (v : W.Reg)
    (s : ∀ k, List (NoPECoefficientDivisionTM2Writeback.A k)) (il ir : List U.Sym) :
    TM2.stepAux (liftSign q) (toCommon v) (signStacks il ir s) =
      signCfg il ir (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih | peek k f q ih | pop k f q ih | load f q ih =>
    simp [liftSign,sign_stack_read,sign_stack_write,ih]
  | branch f q r hq hr => cases hf : f v <;> simp [liftSign,hf,hq,hr]
  | goto f => simp [liftSign,signCfg]
  | halt => rfl

def code : PC → Stmt
  | .inl l => liftMag (U.code l)
  | .inr l => liftSign (W.code l)

def runs : ℕ → Cfg → Option Cfg
  | 0, s => some s
  | i+1, s => (TM2.step code s).bind (runs i)

theorem runs_add (a b : ℕ) (s : Cfg) :
    runs (a+b) s = (runs a s).bind (runs b) := by
  induction a generalizing s with
  | zero => simp [runs]
  | succ a ih =>
    rw [Nat.succ_add,runs,runs]
    cases TM2.step code s <;> simp [ih]

theorem mag_step (s t : U.Cfg) (h : TM2.step U.code s = some t) :
    TM2.step code (magCfg s) = some (magCfg t) := by
  rcases s with ⟨l,v,r⟩
  cases l with
  | none => simp at h
  | some l =>
    change some (TM2.stepAux (U.code l) v r) = some t at h
    rw [← Option.some.inj h]
    simp [magCfg,magPC,code,mag_aux]

theorem sign_step (s t : W.Cfg) (il ir : List U.Sym) (h : TM2.step W.code s = some t) :
    TM2.step code (signCfg il ir s) = some (signCfg il ir t) := by
  rcases s with ⟨l,v,r⟩
  cases l with
  | none => simp at h
  | some l =>
    change some (TM2.stepAux (W.code l) v r) = some t at h
    rw [← Option.some.inj h]
    simp [signCfg,code,sign_aux]

theorem mag_runs (i : ℕ) (s t : U.Cfg) (h : U.runs i s = some t) :
    runs i (magCfg s) = some (magCfg t) := by
  induction i generalizing s with
  | zero =>
    have e : s = t := Option.some.inj h
    subst t
    rfl
  | succ i ih =>
    cases hn : TM2.step U.code s with
    | none => simp [U.runs,hn] at h
    | some n =>
      simp only [U.runs,hn,Option.bind_some] at h
      simp only [runs,mag_step _ _ hn,Option.bind_some]
      exact ih _ h

theorem sign_runs (i : ℕ) (s t : W.Cfg) (il ir : List U.Sym)
    (h : W.runs i s = some t) :
    runs i (signCfg il ir s) = some (signCfg il ir t) := by
  induction i generalizing s with
  | zero =>
    have e : s = t := Option.some.inj h
    subst t
    rfl
  | succ i ih =>
    cases hn : TM2.step W.code s with
    | none => simp [W.runs,hn] at h
    | some n =>
      simp only [W.runs,hn,Option.bind_some] at h
      simp only [runs,sign_step _ _ _ _ hn,Option.bind_some]
      exact ih _ h

theorem zero_copy_boundary (d : Ready) (q l r : List Bool) (o : Bool) :
    magCfg (U.encode o ⟨.halted d,r,l,q⟩) =
      signCfg (l.map (fun b => (.digit b : U.Sym))) (r.map (fun b => (.digit b : U.Sym))) (W.encode (start d o q)) := by
  unfold magCfg signCfg
  congr 1
  funext k
  cases k <;> rfl

def primitiveBound : Stmt → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1+primitiveBound q
  | .branch _ a b => 1+max (primitiveBound a) (primitiveBound b)
  | .goto _ | .halt => 1

theorem primitive_bound (p : PC) :
    primitiveBound (code p) ≤ 6 := by
  cases p with
  | inl u => cases u <;> decide
  | inr s => cases s <;> decide

/-- The same six-stack machine consumes the prepared magnitude,
performs signed floor correction, and first halts at the stated sum
of macro clocks. The boundary has no additional TM2 macro. -/
theorem native_signed (s : Ready) (msb : List Bool) (w : ℕ) (a b : ℤ)
    (hz : rem s = 0) (hb : b ≠ 0) (hw : s.tape.length = w+1)
    (hd : divisor s < 2^w) (hbv : divisor s = b.natAbs)
    (hav : num msb.reverse = a.natAbs) :
    let o := decide ((if b < 0 then -a else a) < 0)
    let u := msb.length*(2*s.tape.length+4)+1
    let t := 2*s.tape.length+2*msb.length+4
    let entry := magCfg (U.encode o ⟨.ready s,msb,[],[]⟩)
    ∃ (d : Ready) (q : List Bool) (neg : Bool),
      runs (u+t) entry =
        some (signCfg (msb.reverse.map (fun b => (.digit b : U.Sym))) []
          (W.encode ⟨.done neg false,d.polarity,o,[],d.tape,[],q⟩)) ∧
      (∀ i < u+t, ∃ live, runs i entry = some live ∧ live.l ≠ none) ∧
      decode neg q = a.fdiv b := by
  dsimp only
  let o := decide ((if b < 0 then -a else a) < 0)
  let u := msb.length*(2*s.tape.length+4)+1
  let t := 2*s.tape.length+2*msb.length+4
  let x := row s msb.reverse
  have hp : 0 < divisor s := hbv ▸ Int.natAbs_pos.mpr hb
  have hm := U.native_row s msb w o hz hp hw hd
  obtain ⟨d,f,q,neg,hu,hf,hs,hl,hval⟩ :=
    W.cursor_to_native s msb w a b hz hb hw hd hbv hav
  have he := (NoPECoefficientDivisionCursor.row_endpoint s msb w hz hp hw hd).1
  dsimp only at hm hu hf he hl hs
  rw [he] at hu hf
  simp only [NoPECoefficientDivisionCursor.Phase.halted.injEq] at hu
  have fEq : f = start x.ready o x.quotientBits := by
    exact (Option.some.inj hf).symm
  have hdispatch :
      runs u (magCfg (U.encode o ⟨.ready s,msb,[],[]⟩)) =
        some (signCfg (msb.reverse.map (fun b => (.digit b : U.Sym))) [] (W.encode f)) := by
    have hbnd := zero_copy_boundary x.ready x.quotientBits msb.reverse [] o
    simp only [List.map_nil] at hbnd
    rw [fEq,← hbnd]
    exact mag_runs _ _ _ hm.1
  refine ⟨d,q,neg,?_,?_,hval⟩
  · rw [runs_add,hdispatch]
    exact sign_runs _ _ _ _ _ hs
  · intro i hi
    by_cases h : i < u
    · obtain ⟨live,hr,_⟩ := hm.2.2 i h
      refine ⟨magCfg live,mag_runs _ _ _ hr,?_⟩
      cases he' : live.l <;> simp [magCfg,magPC,he']
    · have hh : i = u+(i-u) := by omega
      have hj : i-u < t := by omega
      obtain ⟨live,hr,hn⟩ := hl (i-u) hj
      refine ⟨signCfg (msb.reverse.map (fun b => (.digit b : U.Sym))) [] live,?_,?_⟩
      · rw [hh,runs_add,hdispatch]
        exact sign_runs _ _ _ _ _ hr
      · simpa [signCfg] using hn

end Coconut.NoPECoefficientDivisionTM2Signed
