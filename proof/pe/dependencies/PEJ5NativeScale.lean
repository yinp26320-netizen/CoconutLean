import PEJ4NativeRoot

/-!
Native head-scale ports for §J.3–5. The host uses three letters, so its empty
stack must be distinguished from a stored field delimiter (including a
zero birth). The suffix beyond the live cache terminator is not workspace.
-/

namespace CoconutDecember.PEJ5NativeScale

open Turing PEJ5WindowMachineTime MachineCost EntryMachine
open PEJ3ScoreTape (Cursor Cell encodeWord encodeRows)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (fractionOf prepareHead HeadPrepared CacheAt scaleFromCache)
open PEJ3FramedHeadBitTime (FramedInput)
open StoredFrames (wire signedBody fieldCells fieldsCells)
open Function (update)

set_option autoImplicit false
set_option maxHeartbeats 1200000


open PEJ5NativeLayerTail
open ScaleRoot.Physical (cancel cancel_lengths cancel_value cancel_reduced powerWord)
open PEJ3WeightEncode (encode)
open PEJ3WeightBitCost (trimBits trimBits_spec)
open PEJ3PhysicalTableBuild (encode_value_canonical)

namespace Reduce

inductive Key | num | den | tmp | out
  deriving DecidableEq

instance : Fintype Key := ⟨{.num,.den,.tmp,.out}, by intro i; cases i <;> decide⟩

open Key

def bank (n d s result : Tape) : Mem Key
  | num => n
  | den => d
  | tmp => s
  | out => result

variable (n d s o xs : Tape)
@[simp] theorem bank_num : bank n d s o num = n := rfl
@[simp] theorem bank_den : bank n d s o den = d := rfl
@[simp] theorem bank_tmp : bank n d s o tmp = s := rfl
@[simp] theorem bank_out : bank n d s o out = o := rfl
@[simp] theorem putNum : update (bank n d s o) num xs = bank xs d s o := by
  funext i; cases i <;> rfl
@[simp] theorem putDen : update (bank n d s o) den xs = bank n xs s o := by
  funext i; cases i <;> rfl
@[simp] theorem putTmp : update (bank n d s o) tmp xs = bank n d xs o := by
  funext i; cases i <;> rfl
@[simp] theorem putOut : update (bank n d s o) out xs = bank n d s xs := by
  funext i; cases i <;> rfl

abbrev digits (w : List Bool) : Tape := PEJ5NativeLayerTail.field w

def zero (c : Option Symbol) : Bool := c == some (some false)

/-- Stop with both first unmatched bits still on the operand tapes.
The guard is a dedicated one-cell tape, empty again on return. -/
def body : Cmd Key :=
  .test num zero (.test den zero (.seq (.pop num) (.pop den)) (.pop tmp)) (.pop tmp)

def strip : Cmd Key := .loop tmp Option.isSome body

abbrev pending (u v : List Bool) := bank (digits u) (digits v) [none] []
abbrev bare (u v : List Bool) := bank (digits u) (digits v) [] []

theorem strip_exec (u v : List Bool) :
    ∃ t ≤ 5*u.length+5, Exec strip (pending u v) (bare (cancel u v).1 (cancel u v).2) t := by
  have exit (a b : List Bool) (z : zero (digits a).head? = false) :
      Exec strip (pending a b) (bare a b) (1+(1+1)+1) := by
    refine Exec.more (s := 1+1) (t := 1) (by rfl) ?_ (Exec.stop (by rfl))
    refine Exec.no (s := 1) (by exact z) ?_
    simpa only [pending,bare,putTmp,bank_tmp,List.tail_cons] using Exec.pop (pending a b) tmp
  have odd (a b : List Bool) (z : zero (digits b).head? = false) :
      Exec strip (pending (false::a) b) (bare (false::a) b) (1+(1+(1+1))+1) := by
    refine Exec.more (s := 1+(1+1)) (t := 1) (by rfl) ?_ (Exec.stop (by rfl))
    refine Exec.yes (s := 1+1) (by rfl) ?_
    refine Exec.no (s := 1) (by exact z) ?_
    simpa only [pending,bare,putTmp,bank_tmp,List.tail_cons] using Exec.pop (pending (false::a) b) tmp
  induction u generalizing v with
  | nil => exact ⟨4, by simp, exit [] v rfl⟩
  | cons x u ih =>
    cases x with
    | true => exact ⟨4, by omega, exit _ v rfl⟩
    | false =>
      cases v with
      | nil => exact ⟨5, by omega, odd u [] rfl⟩
      | cons y v =>
        cases y with
        | true => exact ⟨5, by omega, odd u _ rfl⟩
        | false =>
          obtain ⟨t,ht,hr⟩ := ih v
          refine ⟨1+(1+(1+(1+1)))+t,by simp; omega,?_⟩
          refine Exec.more (by rfl) ?_ hr
          apply Exec.yes (by rfl)
          apply Exec.yes (by rfl)
          have h := Exec.pop (pending (false::u) (false::v)) num
          simpa only [pending,putNum,putDen,bank_num,bank_den,digits,PEJ5NativeLayerTail.field,List.map_cons,List.cons_append,List.tail_cons] using h.seq (Exec.pop _ den)


private theorem pad (bs : List Bool) : value (bs ++ [false]) = value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append,value,ih]; rfl

theorem encoded_size (bs : List Bool) : (encode (value bs)).length ≤ bs.length := by
  obtain ⟨hv,hc,hl,_⟩ := trimBits_spec bs
  rw [← hv, encode_value_canonical _ hc]
  exact hl

def trim : Cmd Key := .loop tmp zero (.pop tmp)

/-- The tape is reversed here. The same loop handles an all-zero field. -/
theorem trim_exec (bs : List Bool) (m : Mem Key) (hs : m tmp = bs.map some) :
    ∃ t ≤ 2*bs.length+1,
      Exec trim m (update m tmp ((encode (value bs.reverse)).reverse.map some)) t := by
  induction bs generalizing m with
  | nil =>
    refine ⟨1,le_rfl,?_⟩
    have h : (encode (value ([] : List Bool).reverse)).reverse.map some = m tmp := hs.symm
    rw [h,Function.update_eq_self]
    exact .stop (by rw [hs]; rfl)
  | cons b bs ih =>
    cases b with
    | true =>
      refine ⟨1,by omega,?_⟩
      have hc : PEJ3BinaryWidths.Canonical ((true::bs).reverse) :=
        Or.inr ⟨bs.reverse,List.reverse_cons ..⟩
      rw [encode_value_canonical _ hc,List.reverse_reverse,← hs,Function.update_eq_self]
      exact .stop (by rw [hs]; rfl)
    | false =>
      obtain ⟨t,ht,h⟩ := ih (update m tmp (m tmp).tail) (by simp [hs])
      rw [Function.update_idem] at h
      rw [List.reverse_cons,pad]
      exact ⟨1+1+t,by simp; omega,Exec.more (by rw [hs]; rfl) (.pop _ _) h⟩

def emit (i : Key) : Cmd Key :=
  .seq (Read.flip i tmp) (.seq (.pop i) (.seq trim (.seq (.push out none)
    (.seq (Read.flip tmp out) (.push out (some false))))))


def side (first : Bool) := if first then num else den

def chooseBank (first : Bool) (fixed a s o : Tape) :=
  if first then bank a fixed s o else bank fixed a s o

theorem emit_exec (first : Bool) (fixed o : Tape) (bs : List Bool) :
    ∃ t ≤ 10*bs.length+6, Exec (emit (side first))
      (chooseBank first fixed (digits bs) [] o)
      (chooseBank first fixed [] [] (digits (false :: encode (value bs)) ++ o)) t := by
  let m := chooseBank first fixed
  let k := side first
  have start : Exec (Read.flip k tmp)
      (m (digits bs) [] o) (m [none] (bs.reverse.map some) o) (4*bs.length+1) := by
    have h := Read.flip_exec k tmp (by simp only [k,side]; cases first <;> decide) bs (m (digits bs) [] o)
      [none] rfl (by cases first <;> rfl)
    cases first <;> simpa only [bank_num,bank_den,bank_tmp,bank_out,m,k,chooseBank,side,if_true,Bool.false_eq_true,if_false,
      putNum,putDen,putTmp,show ∀ (a b : Tape), bank a b [] o tmp = [] from fun _ _ => rfl,
      List.append_nil] using h
  have pop : Exec (.pop k) (m [none] (bs.reverse.map some) o)
      (m [] (bs.reverse.map some) o) 1 := by
    have h := Exec.pop (m [none] (bs.reverse.map some) o) k
    cases first <;> simpa only [bank_num,bank_den,bank_tmp,bank_out,m,k,chooseBank,side,if_true,Bool.false_eq_true,if_false,
      putNum,putDen,List.tail_cons] using h
  let a := encode (value bs)
  obtain ⟨t,ht,trimmed⟩ := trim_exec bs.reverse (m [] (bs.reverse.map some) o)
    (by cases first <;> rfl)
  rw [List.reverse_reverse] at trimmed
  have finish : Exec trim (m [] (bs.reverse.map some) o) (m [] (a.reverse.map some) o) t := by
    cases first <;> simpa only [bank_num,bank_den,bank_tmp,bank_out,m,chooseBank,if_true,Bool.false_eq_true,if_false,putTmp] using trimmed
  have push : Exec (.push out none) (m [] (a.reverse.map some) o)
      (m [] (a.reverse.map some) (none :: o)) 1 := by
    have h := Exec.push (m [] (a.reverse.map some) o) out none
    cases first <;> simpa only [bank_num,bank_den,bank_tmp,bank_out,m,chooseBank,if_true,Bool.false_eq_true,if_false,putOut,digits,PEJ5NativeLayerTail.field,List.map_cons,List.cons_append] using h
  have back : Exec (Read.flip tmp out) (m [] (a.reverse.map some) (none :: o))
      (m [] [] (digits a ++ o)) (4*a.length+1) := by
    have h := Read.flip_exec tmp out (by decide) a.reverse (m [] (a.reverse.map some) (none :: o))
      [] rfl (by rw [List.append_nil]; cases first <;> rfl)
    cases first <;> simpa only [bank_num,bank_den,bank_tmp,bank_out,m,chooseBank,if_true,Bool.false_eq_true,if_false,putTmp,putOut,
      List.reverse_reverse,List.length_reverse,digits,PEJ5NativeLayerTail.field,
      List.append_assoc,List.cons_append,List.nil_append] using h
  have sign : Exec (.push out (some false)) (m [] [] (digits a ++ o))
      (m [] [] (digits (false :: a) ++ o)) 1 := by
    have h := Exec.push (m [] [] (digits a ++ o)) out (some false)
    cases first <;> simpa only [bank_num,bank_den,bank_tmp,bank_out,m,chooseBank,if_true,Bool.false_eq_true,if_false,putOut,digits,PEJ5NativeLayerTail.field,List.map_cons,List.cons_append] using h
  have le : a.length ≤ bs.length := encoded_size bs
  rw [List.length_reverse] at ht
  refine ⟨_, ?_, start.seq (pop.seq (finish.seq (push.seq (back.seq sign))))⟩
  omega

def start (u v : List Bool) := bank (Static.signed (false,u)) (Static.signed (false,v)) [] []
def finish (x : RationalWord) := bank [] [] [] (Active.word x)

def prepare : Cmd Key := .seq (.pop num) (.seq (.pop den) (.push tmp none))

/-- The quotient has a dyadic numerator before cancellation. The divisor
can have high zero padding, e.g. after an early exact square. -/
def code : Cmd Key := .seq prepare (.seq strip (.seq (emit den) (emit num)))

theorem prepare_exec (u v : List Bool) :
    Exec prepare (start u v) (pending u v) (1+(1+1)) := by
  simpa only [prepare,start,pending,bank_num,bank_den,bank_tmp,putNum,putDen,putTmp,
    digits,Static.signed,PEJ5NativeLayerTail.field,List.map_cons,List.cons_append,
    List.tail_cons] using
    (Exec.pop (start u v) num).seq ((Exec.pop _ den).seq (Exec.push _ tmp none))

def reduced (u v : List Bool) : RationalWord :=
  ⟨(false,encode (value (cancel u v).1)),encode (value (cancel u v).2)⟩

theorem code_exec (u v : List Bool) :
    ∃ t ≤ 15*u.length+10*v.length+20, Exec code (start u v) (finish (reduced u v)) t := by
  let a := (cancel u v).1
  let b := (cancel u v).2
  obtain ⟨t,ht,exec⟩ := strip_exec u v
  obtain ⟨j,hj,hden⟩ := emit_exec false (digits a) [] b
  obtain ⟨i,hi,hnum⟩ := emit_exec true [] (digits (false :: encode (value b))) a
  have ha : a.length ≤ u.length := (cancel_lengths u v).1
  have hb : b.length ≤ v.length := (cancel_lengths u v).2
  refine ⟨(1+(1+1))+(t+(j+i)),by omega,?_⟩
  simp only [chooseBank,Bool.false_eq_true,if_false,if_true,List.append_nil,side] at hden hnum
  rw [finish,Active.word_eq]
  exact (prepare_exec u v).seq (exec.seq (hden.seq hnum))

theorem reduced_fraction (k : ℕ) (d : List Bool) (hd : 0 < value d) :
    reduced (powerWord k) d = fractionOf (ScaleRoot.number (powerWord k) / ScaleRoot.number d) := by
  let p := cancel (powerWord k) d
  have hc : 0 < value p.2 ∧ (value p.1).Coprime (value p.2) := cancel_reduced k d hd
  let a : ℤ := value p.1
  let b : ℤ := value p.2
  have hb : 0 < b := Int.natCast_pos.mpr hc.1
  have hco : a.natAbs.Coprime b.natAbs := hc.2
  have hn := Rat.num_div_eq_of_coprime hb hco
  have hden := Rat.den_div_eq_of_coprime hb hco
  have he : (a:ℚ)/(b:ℚ) = ScaleRoot.number (powerWord k) / ScaleRoot.number d := by
    rw [← cancel_value (powerWord k) d]
    simp [a,b,p,ScaleRoot.number]
  rw [he] at hn hden
  have e : (ScaleRoot.number (powerWord k) / ScaleRoot.number d).den =
      value p.2 := Int.ofNat_inj.mp hden
  simp [reduced,fractionOf,PEJ3ScoreBitInput.encodeSigned,e,hn,a,p]

theorem canonical_exec (k : ℕ) (d : List Bool) (hd : 0 < value d) :
    ∃ t ≤ 15*(k+1)+10*d.length+20, Exec code (start (powerWord k) d)
      (finish (fractionOf (ScaleRoot.number (powerWord k) / ScaleRoot.number d))) t := by
  rw [← reduced_fraction k d hd,← ScaleRoot.Physical.powerWord_length k]
  exact code_exec _ _

end Reduce


open PEJ3BitAdd (add)
open GeometricClock (bits localWork)

/-- This is the head's [1,k+1] bracket, not a layer-normalization
setup. Only the bisection program is shared. -/
def seed (k e : ℕ) : RationalRoot.Seed :=
  ⟨[true], add (encode k) [true], [true], encode k,
    List.replicate (e + Nat.clog 2 k) ()⟩

theorem seed_width (k e : ℕ) : (seed k e).width ≤ (encode k).length+2 := by
  have h := PEJ3BitAdd.add_length_le (encode k) [true]
  simp only [seed,RationalRoot.Seed.width,List.length_cons,List.length_nil] at *
  omega

theorem seed_answer (k e : ℕ) :
    let a := (seed k e).answer
    0 < value a.top ∧ ∃ j ≤ e+Nat.clog 2 k,
      a.grid = powerWord j ∧ a.top.length ≤ (encode k).length+2+(e+Nat.clog 2 k) := by
  have hp : (seed k e).Positive := by
    refine ⟨show 0 < value [true] by decide,?_,show 0 < value [true] by decide⟩
    change 0 < value (add (encode k) [true])
    rw [PEJ3BitAdd.add_value]
    have : value [true] = 1 := rfl
    omega
  refine ⟨(RationalRoot.seed_inverse _ hp).1,?_⟩
  have h := PEJ3BitAdd.add_length_le (encode k) [true]
  simp only [List.length_cons,List.length_nil] at h
  have sizes := ScaleRoot.Physical.bisect_sizes (seed k e).fuel [true] (add (encode k) [true])
    (encode k) ((encode k).length+2) 0 (by simp) (by omega)
  simpa only [RationalRoot.Seed.answer,seed,List.length_replicate,Nat.zero_add,
    ScaleRoot.Physical.powerWord] using sizes

theorem same_scale (k : ℕ) (positive : 0 < k) (τ V D : ℚ) :
    let a := (seed k (ScalePrecision.exponent τ V D)).answer
    ScaleRoot.number a.grid / ScaleRoot.number a.top =
      J3.headScale k (J3.scoreTolerance τ V) D := by
  let s := seed k (ScalePrecision.exponent τ V D)
  have h : s.fuel.length = PEJ3ScaleBits.scaleFuel (value (encode k)) (J3.scoreTolerance τ V) D := by
    rw [PEJ3WeightEncode.encode_value,ScalePrecision.scaleFuel_eq _ _ _ _ positive]
    exact List.length_replicate
  have result := ScaleRoot.run_reciprocal s.fuel (encode k) _ _ h
  rw [PEJ3WeightEncode.encode_value] at result
  exact result

/-- Start at the two actual signed output fields of the common bisection.
All scratch and both consumed operands are empty on return. -/
theorem reduce_exec (k : ℕ) (positive : 0 < k) (τ V D : ℚ) :
    let e := ScalePrecision.exponent τ V D
    let a := (seed k e).answer
    ∃ t ≤ 25*(e+Nat.clog 2 k)+10*(encode k).length+55,
      Exec Reduce.code (Reduce.start a.grid a.top)
        (Reduce.finish (fractionOf (J3.headScale k (J3.scoreTolerance τ V) D))) t := by
  intro e a
  obtain ⟨pos,j,bound,eq,len⟩ := seed_answer k e
  have hv : ScaleRoot.number a.grid / ScaleRoot.number a.top =
      J3.headScale k (J3.scoreTolerance τ V) D := same_scale _ positive _ _ _
  rw [← hv]
  change a.grid = powerWord j at eq
  rw [eq]
  obtain ⟨t,ht,hr⟩ := Reduce.canonical_exec j a.top pos
  change a.top.length ≤ _ at len
  exact ⟨t,by omega,hr⟩


namespace Receipt

open PEJ3FramedHeadBitTime PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3ScoreDenominatorFrame (magnitudeCells)
open PEJ3FixedTape.Threshold (Context buffer unsigned)
open ScaleRoot.Physical (Initial Frame Tapes canonicalBound)

def banks : Product.Banks := Product.Banks.ofTapes (fun _ => PEJ3FixedStack.Physical.ofStack [] [])

theorem clean : ∀ i, PEJ3FixedStack.Physical.Represents (banks.read i) [] := by
  intro i
  rw [banks, Product.Banks.read_ofTapes]
  exact PEJ3FixedStack.Physical.represents_ofStack [] [] (by simp [PEJ3FixedStack.Physical.BlankTail])

def dotWork : PhysicalHead.Workspace :=
  let b := buffer [] []
  let z : DotTape.Context := ⟨[],[]⟩
  let p : FactorProduct.Span := ⟨[],[]⟩
  ⟨⟨⟨⟨b,b,b,b,b,b⟩,b,⟨b,b,b,b,b,b,banks⟩,b,b⟩,⟨z,z,z,z,z⟩,
    ⟨[],[]⟩,b,b,[],⟨b,b,b,b,b,banks⟩,⟨b,b,b,b,b,b,b,b,b,b⟩⟩,⟨p,p,p⟩,b⟩

def caps {n k d : ℕ} (f : FramedInput n k d) (B : ℕ) : PhysicalHead.Limits :=
  let m := magnitudeCells (Sources.factorWords f)
  ⟨⟨⟨[],[],0,0⟩,CacheBirthScan.clock (List.ofFn f.rows),
    List.replicate (max (DotTape.clockBound B) (Product.ticksBound (3*B+k) f.scaleNum.2.length)) (),
    PEJ3FixedScoreSelection.cappedClock n (3*B+k+2*f.scaleNum.2.length+f.scoreGrid.commonBirth)⟩,
    List.replicate (Product.ticksBound (1+2*m) m) ()⟩

def layout : ScaleSearch.Layout :=
  let e : Context := ⟨[],[]⟩
  ⟨e,e,e,e,e,e⟩

def reserve (W : ℕ) : List PEJ3ScoreTape.Cell := List.replicate (5*W+3) .origin

def products (W : ℕ) : ScaleProducts.Work Context :=
  let e : Context := ⟨[],[]⟩
  ⟨e,e,e,e,⟨reserve W,[]⟩⟩

def initial (k : ℕ) : Tapes :=
  let b := buffer [] []
  ⟨b,b,b,unsigned (encode k) [] [],b,b,b,b,b,b,banks⟩

theorem initial_ok (k : ℕ) : Initial (initial k) (encode k) :=
  ⟨⟨[],[],rfl⟩,⟨[],[],rfl⟩,⟨[],[],rfl⟩,⟨[],[],rfl⟩,⟨[],[],rfl⟩,
    ⟨[],[],rfl⟩,⟨[],[],rfl⟩,⟨[],[],rfl⟩,⟨[],[],rfl⟩,⟨[],[],rfl⟩,clean⟩

def cap (W : ℕ) := ThresholdSearch.tickBound (5*W+3) (5*W) 1 (5*W+3)

def fuel (W : ℕ) := List.replicate (ScaleProducts.fixedClock W) ()

def rootClock (k W : ℕ) :=
  let F := 5*W+3+Nat.clog 2 k
  let z := (encode k).length+2+2*F+1
  List.replicate (Product.ticksBound z z) ()

def workspace (k W : ℕ) : ScalePlan.Workspace :=
  ⟨buffer [] [],buffer [] [],(products W).buffers,buffer [] [],initial k⟩

private theorem clockLe (q : ℕ) : q ≤ (List.replicate q ()).length := by simp

/-- Specialize the physical cursor algorithm to fresh buffers, the actual
dimension and explicit sufficient clocks. No successful execution is an input.
These are logical traffic counters, separate from the TM2 runs below. -/
theorem runCache_ready {n k d : ℕ} (f : FramedInput n k d) (unit : f.scale = 1)
    (τ V : RationalWord) (B W : ℕ) (hDim : 0 < k)
    (hQuery : ∀ w ∈ Sources.queryWords f, w.2.length ≤ B)
    (hKey : ∀ i j, ((f.rows i).keys j).2.length ≤ B)
    (hτ : 0 < τ.getValue) (hτd : 0 < value τ.denominator) (hVd : 0 < value V.denominator)
    (hτnW : τ.numerator.2.length ≤ W) (hτdW : τ.denominator.length ≤ W)
    (hVnW : V.numerator.2.length ≤ W) (hVdW : V.denominator.length ≤ W)
    (hSumW : ScaleDot.rawWidth f B+(n+1) ≤ W)
    (hDenW : (encode f.scoreGrid.denominator).length ≤ W) :
    ∃ out num den,
      ScalePlan.runCache n k d (Nat.clog 2 k) (rootClock k W) (caps f B)
        f.cacheEnd f.nums f.factors f.scaleCursor banks banks dotWork
        (ScalePlan.Layout.control layout τ V [] [] (cap W) (fuel W)) (workspace k W) = some out ∧
      out.first.births.cacheEnd = f.cacheEnd ∧ out.first.words.cacheEnd = f.cacheEnd ∧
      Frame num out.planned.root.result.tapes.grid ∧ Frame den out.planned.root.result.tapes.upper ∧
      0 < value num ∧ 0 < value den ∧
      scaleFromCache n d τ.getValue V.getValue f.query f.cacheEnd =
        some ⟨ScaleRoot.number num / ScaleRoot.number den,f.cacheEnd,
          2*f.cells.length,f.cells.length+1⟩ ∧
      (num,den) = ((fractionOf (ScaleRoot.number num / ScaleRoot.number den)).numerator.2,
        (fractionOf (ScaleRoot.number num / ScaleRoot.number den)).denominator) ∧
      out.bound.addScans ≤ (n+1)*(ScaleDot.rawWidth f B+(n+1)) ∧
      out.planned.search.formed.productTicks ≤ 4*ScaleProducts.fixedClock W ∧
      out.planned.search.threshold.ticks ≤ cap W ∧
      out.planned.root.charge ≤ canonicalBound (encode k).length (5*W+3) (Nat.clog 2 k) := by
  have reserveLe : 5*W+3 ≤ (reserve W).length+1 := by
    rw [reserve,List.length_replicate]
    exact Nat.le_succ _
  let s := Product.ticksBound (3*B+k) f.scaleNum.2.length
  have clk := clockLe (max (DotTape.clockBound B) s)
  exact ScalePlan.runCache_framed f unit dotWork banks banks (caps f B) B W
    le_rfl (clockLe _) ((le_max_left _ _).trans clk) ((le_max_right _ _).trans clk)
    rfl hQuery hKey rfl rfl rfl clean clean τ V hτ hτd hVd hτnW hτdW hVnW hVdW hSumW hDenW
    layout (products W) (initial k) (cap W) (reserve W) [] [] [] [] [] (fuel W) (rootClock k W)
    (clockLe _) (List.append_nil (reserve W)).symm le_rfl reserveLe (encode k) hDim
    (PEJ3WeightEncode.encode_value k) (initial_ok k) (clockLe _)

end Receipt

namespace Scale

open PEJ4NativeRoot (pos marks high)
open PEJ4NativeRoot.Work
open PEJ4NativeRoot.Bisection (Reg)
open PEJ3FramedHeadBitTime.Precision (rangeTop rangeSelect rangeTop_width)
open PEJ3BitMultiply (mul mul_length_le)
open ScaleProducts (targetBits baseBits)
open ScalePrecision (exponent)
open RationalRoot (count)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

/-- Compare the signed numerator against the positive denominator.
At equality keep the actual numerator word, including any padding. -/
def select {R : Type} (a b c : R) : Code R :=
  .test (arg a) high (copy b c) (lt a b (copy b c) (copy a c))

theorem select_run {R : Type} [DecidableEq R] (a b c : R) (ac : a ≠ c) (bc : b ≠ c)
    (x : RationalWord) (m : Mem R) (ha : m a = Static.signed x.numerator)
    (hb : m b = pos x.denominator) (hc : m c = []) (hd : 0 < value x.denominator) :
    Run (select a b c) m (update m c (pos (rangeTop x)))
      (100*(x.numerator.2.length+x.denominator.length+2)) := by
  rcases x with ⟨⟨s,u⟩,v⟩
  change 0 < value v at hd
  cases s with
  | true =>
    have e : rangeTop ⟨(true,u),v⟩ = v := by
      unfold rangeTop
      rw [if_neg]
      unfold rangeSelect
      rw [PEJ3SignedCompare.le_iff]
      simp [PEJ3SignedSubtract.decode]
      omega
    rw [e]
    have h := copy_run b c bc (false,v) m hb hc
    exact (Run.yes (k := a) (p := high) (d := lt a b (copy b c) (copy a c))
      (by rw [ha]; rfl) h).bound rfl (by dsimp only; omega)
  | false =>
    have h : Run (if value u < value v then copy b c else copy a c) m
        (update m c (pos (if value v ≤ value u then u else v))) (9*(u.length+v.length)+12) := by
      rcases lt_or_ge (value u) (value v) with h|h
      · rw [if_pos h,if_neg (not_le.mpr h)]
        exact (copy_run b c bc (false,v) m hb hc).bound rfl (by dsimp only; omega)
      · rw [if_neg (not_lt.mpr h),if_pos h]
        exact (copy_run a c ac (false,u) m ha hc).bound rfl (by dsimp only; omega)
    have r := lt_run a b u v m _ ha hb _ _ _ h
    have test := Run.no (k := a) (p := high) (c := copy b c) (by rw [ha]; rfl) r
    have e : rangeTop ⟨(false,u),v⟩ = if value v ≤ value u then u else v := by
      have eq : rangeSelect ⟨(false,u),v⟩ = true ↔ value v ≤ value u := by
        rw [rangeSelect,PEJ3SignedCompare.le_iff]
        simp [PEJ3SignedSubtract.decode]
      unfold rangeTop
      by_cases h : value v ≤ value u
      · rw [if_pos (eq.mpr h),if_pos h]
      · rw [if_neg (mt eq.mp h),if_neg h]
    rw [e]
    exact test.bound rfl (by dsimp only; omega)

theorem count_eq (τ V D : RationalWord) (ht : 0 < τ.getValue)
    (pt : 0 < value τ.denominator) (pv : 0 < value V.denominator)
    (pd : 0 < value D.denominator) :
    let x := targetBits τ V D
    let y := baseBits τ V D
    0 < value y ∧ (count x y).markers.length = exponent τ.getValue V.getValue D.getValue ∧
      exponent τ.getValue V.getValue D.getValue ≤ x.length := by
  intro x y
  obtain ⟨hx,hy,ratio⟩ := ScaleProducts.ratio τ V D ht pt pv pd
  have hp : (0:ℚ) < value y := Nat.cast_pos.mpr hy
  obtain ⟨_,me,le,_⟩ := RationalRoot.count_spec x y hp
  have h : (count x y).markers.length = exponent τ.getValue V.getValue D.getValue := by
    apply Nat.le_antisymm
    all_goals
      have both (i : ℕ) : (count x y).markers.length ≤ i ↔
          exponent τ.getValue V.getValue D.getValue ≤ i := by
        rw [me,J5.guardBits_le_iff,ScalePrecision.exponent_le_iff _ _ _ ht
          (value x) (value y) i hx ratio,ScaleRoot.number,ScaleRoot.number,div_le_iff₀ hp,mul_comm]
        norm_cast
      first | exact (both _).mpr le_rfl | exact (both _).mp le_rfl
  exact ⟨hy,h,h ▸ le⟩

abbrev Slot := Fin 6 ⊕ Reg
abbrev Port := Key Slot
abbrev Program := Code Slot

def fields (τ V D : RationalWord) : Mem (Fin 6) :=
  ![Static.signed τ.numerator,pos τ.denominator,Static.signed V.numerator,
    pos V.denominator,Static.signed D.numerator,pos D.denominator]

def init (a : Mem (Fin 6)) : Mem Slot := Sum.elim a (fun _ => [])

local notation "N₀" => (Sum.inl 0 : Slot)
local notation "D₀" => (Sum.inl 1 : Slot)
local notation "N₁" => (Sum.inl 2 : Slot)
local notation "D₁" => (Sum.inl 3 : Slot)
local notation "N₂" => (Sum.inl 4 : Slot)
local notation "D₂" => (Sum.inl 5 : Slot)
local notation "V₁" => (Sum.inr Reg.mid : Slot)
local notation "V₂" => (Sum.inr Reg.square : Slot)
local notation "X" => (Sum.inr Reg.left : Slot)
local notation "Y" => (Sum.inr Reg.rad : Slot)
local notation "G" => (Sum.inr Reg.low : Slot)
local notation "F" => (Sum.inr Reg.fuel : Slot)
local infixr:55 " ⋄ " => Cmd.seq

def marked (a : Mem (Fin 6)) (e : ℕ) : Mem Slot := update (init a) F (marks e)

def thresholds : Program :=
  select N₁ D₁ V₁ ⋄ select N₂ D₂ V₂ ⋄ product D₀ V₁ X ⋄ product X V₂ X ⋄
    twiceAt X ⋄ twiceAt X ⋄ twiceAt X ⋄ product N₀ D₁ Y ⋄ product Y D₂ Y ⋄
    countCode X Y F G ⋄ clear X ⋄ clear V₁ ⋄ clear V₂


theorem threshold_run (τ V D : RationalWord) (ht : 0 < τ.getValue)
    (pt : 0 < value τ.denominator) (pv : 0 < value V.denominator)
    (pd : 0 < value D.denominator) (B : ℕ) (hb : ScaleProducts.Fits τ V D B) :
    let e := exponent τ.getValue V.getValue D.getValue
    let a := fields τ V D
    e ≤ 5*B+3 ∧ Run thresholds (init a) (marked a e) (30000*(B+1)^2) := by
  intro e a
  obtain ⟨py,eq,he⟩ := count_eq τ V D ht pt pv pd
  obtain ⟨t₁,t₂,v₁,v₂,d₁,d₂⟩ := hb
  have hv : (rangeTop V).length ≤ B := (rangeTop_width V).trans (max_le v₁ v₂)
  have hd : (rangeTop D).length ≤ B := (rangeTop_width D).trans (max_le d₁ d₂)
  let x := mul τ.denominator (rangeTop V)
  let y := mul τ.numerator.2 V.denominator
  have hx : x.length ≤ 3*B := (mul_length_le _ _).trans (by omega)
  have hy : y.length ≤ 3*B := (mul_length_le _ _).trans (by omega)
  have hX : (targetBits τ V D).length ≤ 5*B+3 := by
    have h := mul_length_le x (rangeTop D)
    change (List.replicate 3 false ++ mul x (rangeTop D)).length ≤ _
    rw [List.length_append,List.length_replicate]
    omega
  have hY : (baseBits τ V D).length ≤ 5*B :=
    (mul_length_le y D.denominator).trans (by omega)
  refine ⟨he.trans hX,?_⟩
  have hτ : init a N₀ = pos τ.numerator.2 := by
    change Static.signed τ.numerator = _
    simp [Static.signed,pos,(PEJ3FramedHeadBitTime.Precision.positiveNumerator τ pt ht).1]
  have run :=
    (select_run N₁ D₁ V₁ (by decide) (by decide) V (init a) rfl rfl rfl pv).seq (
    (select_run N₂ D₂ V₂ (by decide) (by decide) D _ rfl rfl rfl pd).seq (
    (product_run D₀ V₁ X τ.denominator (rangeTop V) _ rfl rfl).seq (
    (product_run X V₂ X x (rangeTop D) _ rfl rfl).seq (
    (twice_run X (mul x (rangeTop D)) _ rfl).seq (
    (twice_run X (ScaleRoot.twice (mul x (rangeTop D))) _ rfl).seq (
    (twice_run X (ScaleRoot.twice (ScaleRoot.twice (mul x (rangeTop D)))) _ rfl).seq (
    (product_run N₀ D₁ Y τ.numerator.2 V.denominator _ (by exact hτ) rfl).seq (
    (product_run Y D₂ Y y D.denominator _ rfl rfl).seq (
    (count_run X Y F G (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ (targetBits τ V D) (baseBits τ V D) rfl rfl rfl rfl py).seq (
    (clear_run X _).seq ((clear_run V₁ _).seq (clear_run V₂ _))))))))))))
  refine run.bound ?_ ?_
  · rw [eq]
    funext r
    rcases r with i|i
    · rfl
    · cases i <;> rfl
  · change 100*(V.numerator.2.length+V.denominator.length+2)+
      (100*(D.numerator.2.length+D.denominator.length+2)+
      (100*(τ.denominator.length+(rangeTop V).length+1)^2+2*0+20+
      (100*(x.length+(rangeTop D).length+1)^2+2*(pos x).length+20+
      (3+(3+(3+(100*(τ.numerator.2.length+V.denominator.length+1)^2+2*0+20+
      (100*(y.length+D.denominator.length+1)^2+2*(pos y).length+20+
      (200*((targetBits τ V D).length+(baseBits τ V D).length+1)^2+
      (2*(pos (targetBits τ V D)).length+1+
      (2*(pos (rangeTop V)).length+1+(2*(pos (rangeTop D)).length+1)))))))))))) ≤ _
    simp only [PEJ4NativeRoot.pos_len]
    have p₁ := Nat.pow_le_pow_left (by omega :
      τ.denominator.length+(rangeTop V).length+1 ≤ 2*B+1) 2
    have p₂ := Nat.pow_le_pow_left (by omega : x.length+(rangeTop D).length+1 ≤ 4*B+1) 2
    have p₃ := Nat.pow_le_pow_left (by omega : τ.numerator.2.length+V.denominator.length+1 ≤ 2*B+1) 2
    have p₄ := Nat.pow_le_pow_left (by omega : y.length+D.denominator.length+1 ≤ 4*B+1) 2
    have p₅ := Nat.pow_le_pow_left (by omega :
      (targetBits τ V D).length+(baseBits τ V D).length+1 ≤ 10*B+4) 2
    ring_nf at p₁ p₂ p₃ p₄ p₅ ⊢
    omega


/-- Only constants of the head are literals. The variable number of marks
comes from the comparison loop and is never part of the program. -/
def literal (i : Slot) (w : Tape) : Program := Active.literal (arg i) w

theorem literal_run (i : Slot) (w : Tape) (m : Mem Slot) :
    Run (literal i w) m (update m i (w ++ m i)) (w.length+1) := by
  refine ⟨_,le_rfl,?_⟩
  rw [ready,ready,← bank_write]
  exact Active.literal_exec _ _ _

def seedCode (k : ℕ) : Program :=
  literal (.inr .lo) (pos [true]) ⋄ literal (.inr .hi) (pos (add (encode k) [true])) ⋄
  literal (.inr .grid) (pos [true]) ⋄ literal (.inr .target) (pos (encode k)) ⋄
  literal F (marks (Nat.clog 2 k))

def loaded (a : Mem (Fin 6)) (s : RationalRoot.Seed) :=
  Sum.elim a (PEJ4NativeRoot.Bisection.initial s)

theorem seed_run (a : Mem (Fin 6)) (k e : ℕ) :
    Run (seedCode k) (marked a e) (loaded a (seed k e))
      (2*(encode k).length+Nat.clog 2 k+20) := by
  have r :=
    (literal_run (.inr .lo) (pos [true]) (marked a e)).seq (
    (literal_run (.inr .hi) (pos (add (encode k) [true])) _).seq (
    (literal_run (.inr .grid) (pos [true]) _).seq (
    (literal_run (.inr .target) (pos (encode k)) _).seq
    (literal_run F (marks (Nat.clog 2 k)) _))))
  refine r.bound ?_ ?_
  · funext i
    rcases i with i|i
    · rfl
    cases i <;> first | rfl | exact List.append_nil (pos (add (encode k) [true])) | exact List.append_nil (pos (encode k)) | skip
    change marks (Nat.clog 2 k) ++ marks e =
      marks (List.replicate (e + Nat.clog 2 k) ()).length
    rw [List.length_replicate,Nat.add_comm e,marks,marks,marks,List.replicate_add]
  · have h := PEJ3BitAdd.add_length_le (encode k) [true]
    simp only [PEJ4NativeRoot.pos_len,PEJ4NativeRoot.marks_len,List.length_cons,List.length_nil] at *
    omega

def rootPorts : PEJ4NativeRoot.Bisection.Key ↪ Port :=
  ⟨Sum.map Sum.inr id,by
    rintro (i|i) (j|j) h <;> simp_all⟩

def result (a : Mem (Fin 6)) (s : RationalRoot.Seed) :=
  Sum.elim a (PEJ4NativeRoot.Bisection.final s s.answer)

def rootCode : Program := PEJ4NativeRoot.Bisection.code.rename rootPorts

theorem root_run (a : Mem (Fin 6)) (s : RationalRoot.Seed) :
    Run rootCode (loaded a s) (result a s)
      (13000*(s.width+s.fuel.length+1)^3) := by
  obtain ⟨t,ht,h⟩ := PEJ4NativeRoot.Bisection.bisect_exec s
  have map (m : Mem Reg) :
      overlay rootPorts (ready (init a)) (ready m) = ready (Sum.elim a m) := by
    funext i
    rcases i with (i|i)|p
    · rw [overlay_away]
      · rfl
      · rintro (j|j) h <;> cases h
    · exact overlay_at rootPorts (ready (init a)) (ready m) (.inl i)
    · exact overlay_at rootPorts (ready (init a)) (ready m) (.inr p)
  refine ⟨_,ht,?_⟩
  have r := h.rename rootPorts (ready (init a))
  rw [PEJ4NativeRoot.Bisection.start,PEJ4NativeRoot.Bisection.finish,map,map] at r
  exact r

def release : Program := clear (.inr .lo) ⋄ clear (.inr .hi) ⋄ clear (.inr .grid) ⋄
  clear (.inr .target) ⋄ clear F

def pair (a : Mem (Fin 6)) (s : RationalRoot.Seed) : Mem Slot :=
  Sum.elim a fun
    | .num => pos s.answer.grid
    | .den => pos s.answer.top
    | _ => []

theorem release_run (a : Mem (Fin 6)) (s : RationalRoot.Seed) :
    Run release (result a s) (pair a s) (8*s.width+2*s.fuel.length+21) := by
  have r :=
    (clear_run (.inr .lo) (result a s)).seq (
    (clear_run (.inr .hi) _).seq (
    (clear_run (.inr .grid) _).seq (
    (clear_run (.inr .target) _).seq (clear_run F _))))
  refine r.bound ?_ ?_
  · funext i
    rcases i with i|i
    · rfl
    cases i <;> rfl
  · change 2*(pos s.lo).length+1+(2*(pos s.hi).length+1+(2*(pos s.grid).length+1+
      (2*(pos s.target).length+1+(2*(marks s.fuel.length).length+1)))) ≤ _
    simp only [PEJ4NativeRoot.pos_len,PEJ4NativeRoot.marks_len,RationalRoot.Seed.width]
    omega

def reducePorts : Reduce.Key ↪ Port where
  toFun
    | .num => arg (.inr .num)
    | .den => arg (.inr .den)
    | .tmp => arg (.inr .low)
    | .out => arg (.inr .left)
  inj' := by intro i j; cases i <;> cases j <;> simp [arg]

def reduceCode : Program := Reduce.code.rename reducePorts

def done (a : Mem (Fin 6)) (w : RationalWord) : Mem Slot := update (init a) X (Active.word w)

theorem reduce_run (a : Mem (Fin 6)) (k : ℕ) (hk : 0 < k) (τ V D : ℚ) :
    let e := exponent τ V D
    Run reduceCode (pair a (seed k e))
      (done a (fractionOf (J3.headScale k (J3.scoreTolerance τ V) D)))
      (25*(e+Nat.clog 2 k)+10*(encode k).length+55) := by
  intro e
  let s := seed k e
  let w := fractionOf (J3.headScale k (J3.scoreTolerance τ V) D)
  have on (m : Mem Reduce.Key) (r : Mem Slot)
      (ok : ∀ i, m i = ready r (reducePorts i))
      (outside : ∀ i, (∀ j, reducePorts j ≠ i) → ready (init a) i = ready r i) :
      overlay reducePorts (ready (init a)) m = ready r := by
    funext i
    by_cases h : ∃ j, reducePorts j = i
    · obtain ⟨j,rfl⟩ := h
      exact (overlay_at ..).trans (ok j)
    · have off : ∀ j, reducePorts j ≠ i := fun j eq => h ⟨j,eq⟩
      exact (overlay_away _ _ _ off).trans (outside i off)
  have src : overlay reducePorts (ready (init a)) (Reduce.start s.answer.grid s.answer.top) =
      ready (pair a s) := by
    apply on (ok := by intro i; cases i <;> rfl)
    rintro ((i|i)|p) off
    · rfl
    · cases i <;> first | rfl | exact (off .num rfl).elim | exact (off .den rfl).elim
    · rfl
  have dst : overlay reducePorts (ready (init a)) (Reduce.finish w) = ready (done a w) := by
    apply on (ok := by intro i; cases i <;> rfl)
    rintro ((i|i)|p) off
    · rfl
    · cases i <;> first | rfl | exact (off .out rfl).elim
    · rfl
  obtain ⟨t,ht,h⟩ := reduce_exec k hk τ V D
  refine ⟨t,ht,?_⟩
  change Exec reduceCode (ready (pair a s)) (ready (done a w)) t
  rw [← src,← dst]
  exact h.rename reducePorts (ready (init a))


/-- No parameter of this table is chosen by an input or a time bound. -/
def code (k : ℕ) : Program := thresholds ⋄ seedCode k ⋄ rootCode ⋄ release ⋄ reduceCode

def start (τ V D : RationalWord) : Mem Port := ready (init (fields τ V D))
def finish (τ V D w : RationalWord) : Mem Port := ready (done (fields τ V D) w)

theorem returned (τ V D w : RationalWord) :
    finish τ V D w (arg X) = wire (encodeRational w) ∧
    ∀ p, p ≠ arg X → finish τ V D w p = start τ V D p := by
  refine ⟨rfl,?_⟩
  rintro (i|p) h
  · exact Function.update_of_ne (show i ≠ X from fun e => h (congrArg arg e)) _ _
  · rfl

def size (k B : ℕ) := (encode k).length+Nat.clog 2 k+5*B+8

theorem scale_exec (k : ℕ) (hk : 0 < k) (τ V D : RationalWord)
    (ht : 0 < τ.getValue) (pt : 0 < value τ.denominator)
    (pv : 0 < value V.denominator) (pd : 0 < value D.denominator)
    (B : ℕ) (hb : ScaleProducts.Fits τ V D B) :
    ∃ t ≤ 44000*size k B^3,
      Exec (code k) (start τ V D)
        (finish τ V D (fractionOf
          (J3.headScale k (J3.scoreTolerance τ.getValue V.getValue) D.getValue))) t := by
  let e := exponent τ.getValue V.getValue D.getValue
  let a := fields τ V D
  let s := seed k e
  obtain ⟨he,r⟩ := threshold_run τ V D ht pt pv pd B hb
  have h := r.seq ((seed_run a k e).seq ((root_run a s).seq
    ((release_run a s).seq (reduce_run a k hk τ.getValue V.getValue D.getValue))))
  refine h.bound rfl ?_
  have hw : s.width ≤ (encode k).length+2 := seed_width _ _
  have hf : s.fuel.length = e+Nat.clog 2 k := List.length_replicate
  change e ≤ _ at he
  let z := size k B
  have h₁ : s.width+s.fuel.length+1 ≤ z := by unfold z size; omega
  have h₂ : B+1 ≤ z := by unfold z size; omega
  have h₃ := Nat.pow_le_pow_left h₁ 3
  have h₄ := (Nat.pow_le_pow_left h₂ 2).trans
    (Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 2 ≤ 3))
  have h₅ : z ≤ z^3 := Nat.le_self_pow (by decide) _
  change _ ≤ 44000*z^3
  have hz : z = (encode k).length+Nat.clog 2 k+5*B+8 := rfl
  change 30000*(B+1)^2+(2*(encode k).length+Nat.clog 2 k+20+
    (13000*(s.width+s.fuel.length+1)^3+(8*s.width+2*s.fuel.length+21+
    (25*(e+Nat.clog 2 k)+10*(encode k).length+55)))) ≤ _
  omega

theorem local_clock (k B J Q c : ℕ) (hj : 0 < J) (hb : B ≤ c*J*bits J Q) :
    44000*size k B^3 ≤
      (44000*((encode k).length+Nat.clog 2 k+5*c+8)^3)*localWork J Q := by
  let z := (encode k).length+Nat.clog 2 k+8
  have hp : 0 < bits J Q := by unfold bits; omega
  have h₁ := Nat.mul_le_mul_left z (show 1 ≤ J*bits J Q from Nat.mul_pos hj hp)
  have hsize : size k B ≤ ((encode k).length+Nat.clog 2 k+5*c+8)*J*bits J Q := by
    have eq : ((encode k).length+Nat.clog 2 k+5*c+8)*J*bits J Q =
        z*(J*bits J Q)+5*(c*J*bits J Q) := by unfold z; ring
    rw [eq]
    unfold size
    rw [Nat.mul_one] at h₁
    unfold z at h₁ ⊢
    omega
  have hw : J^3*bits J Q^3 ≤ localWork J Q :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide : 3 ≤ 4))).trans
      (Nat.le_add_left _ _)
  refine (Nat.mul_le_mul_left 44000 (Nat.pow_le_pow_left hsize 3)).trans ?_
  rw [mul_pow,mul_pow, Nat.mul_assoc _ (J^3),← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hw


end Scale

/-- No assumption about lowest terms of the query. The real appended row
and the old rows together determine the same numerical D used by the head. -/
theorem from_prepared {d n : ℕ} (W : I4.HeadWeights d) (bits : ℕ)
    (hidden : Fin d → RationalWord) (x : Fin d → ℚ)
    (den : ∀ i, 0 < value (hidden i).denominator)
    (values : ∀ i, (hidden i).getValue = x i) (src : Cursor)
    (past : Fin n → I10.KV W.qkDim W.valueDim) (birth : Fin n → ℕ) (old : CacheAt src past birth)
    (p : HeadPrepared W.qkDim W.valueDim) (prepared : prepareHead W bits hidden src = some p) :
    let stored := I10.writeCache bits past (I10.projectKV W x)
    let born := PEJ3BornWords.writeBirths bits birth
    p.query = I10.projectQuery W x ∧ CacheAt p.appended.appended.tape stored born ∧
    ∃ f : FramedInput n W.qkDim W.valueDim, f.scale = 1 ∧ f.query = p.query ∧
      f.stored = stored ∧ f.birth = born ∧ f.cacheEnd = p.appended.appended.tape ∧
      f.rows (Fin.last n) = p.appended.readback.row ∧
      f.nums = (PEJ5FramedRowAndCache.scoreFrames p.query 1).numerators.input ∧
      f.factors = (PEJ5FramedRowAndCache.scoreFrames p.query 1).factors.input := by
  intro stored born
  obtain ⟨older,tail,rfl,rep⟩ := old
  obtain ⟨p',hp,hq,cache,hrep⟩ := PEJ5FramedRowAndCache.prepareHead_framed W bits hidden x
    den values older birth past rep tail
  obtain rfl : p' = p := Option.some.inj (hp.symm.trans prepared)
  let rows := Fin.snoc (α := fun _ => CacheRow W.qkDim W.valueDim) older p'.appended.readback.row
  let suffix := tail.drop (encodeRecord p'.appended.readback.row).length
  have hrows : List.ofFn rows = List.ofFn older ++ [p'.appended.readback.row] := by
    rw [List.ofFn_succ_last]; simp [rows]
  have parked : p'.appended.appended.tape =
      ⟨(cacheCells (List.ofFn rows)).reverse,.endRows::suffix⟩ := hrows.symm ▸ cache
  let unit : PEJ5FramedRowAndCache.ScaleResult := ⟨1,p'.appended.appended.tape,0,0⟩
  have inputs := HeadScoreHandoff.inputFor_sources p'.query unit stored born rows suffix hrep parked
  refine ⟨hq,⟨rows,suffix,parked,hrep⟩,HeadScoreHandoff.inputFor p'.query 1 stored born
    rows suffix hrep,rfl,rfl,rfl,rfl,parked.symm,?_,inputs.2.2.2.1,inputs.2.2.2.2.1⟩
  change rows (Fin.last n) = _
  simp [rows]

open Schedule145
set_option synthInstance.maxSize 512

section Installation
variable {d L : ℕ} {net : Fin L → I4.LayerWeights d}
variable {I W R Y C : Type}
variable [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    [Fintype R] [Fintype Y] [Fintype C]

variable (cfg : Recognizer net) (entry : R) (resume : Option (Fin L) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage L (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage L (R ⊕ Y))) (Driver.CellStore C))

/-- Native suffix. The two fields for D must be present. In particular
this lemma does not obtain them by looking up an Option-level receipt. -/
theorem scaleFromDot_runs {k v n : ℕ} (hk : 0 < k)
    (p : HeadPrepared k v) (stored : Fin (n+1) → I10.KV k v) (birth : Fin (n+1) → ℕ)
    (inclusive : CacheAt p.appended.appended.tape stored birth)
    (τ V D : RationalWord) (ht : 0 < τ.getValue) (pt : 0 < value τ.denominator)
    (pv : 0 < value V.denominator) (pd : 0 < value D.denominator)
    (dot : D.getValue = J3.dotBound p.query stored)
    (B J Q c : ℕ) (hj : 0 < J) (hb : B ≤ c*J*bits J Q)
    (fits : ScaleProducts.Fits τ V D B)
    (ports : Scale.Port ↪ W) (tags : Fin (Scale.code k).span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage L (R ⊕ Y))))
    (installed : ∀ j, layer (tags j) = Native.instructions ports (Scale.code k) tags ret j)
    (ambient : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C) :
    ∃ s t, scaleFromCache n v τ.getValue V.getValue p.query p.appended.appended.tape = some s ∧
      s.cacheAfter = p.appended.appended.tape ∧
      t ≤ (44000*((encode k).length+Nat.clog 2 k+5*c+8)^3)*localWork J Q ∧
      Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
        (Cmd.atPC (A := Bank.Aux net I W) (Native.ports ports) ambient saved
          (Bank.layer (D := L) (R := R) (tags ⟨0,(Scale.code k).span_pos⟩)) (Scale.start τ V D))
        (Cmd.atPC (A := Bank.Aux net I W) (Native.ports ports) ambient saved ret
          (Scale.finish τ V D (fractionOf s.scale))) t := by
  obtain ⟨rows,tail,cache,rep⟩ := inclusive
  have hs := PEJ5FramedRowAndCache.scaleFromCache_framed τ.getValue V.getValue
    p.query rows birth stored rep tail
  dsimp only at hs
  rw [← dot] at hs
  obtain ⟨t,htime,exec⟩ := Scale.scale_exec k hk τ V D ht pt pv pd B fits
  rw [cache]
  exact ⟨_,t,hs,rfl,htime.trans (Scale.local_clock k B J Q c hj hb),
    Native.installed_runs cfg entry resume init test pos layer ports (Scale.code k)
      tags ret installed ambient saved exec⟩

end Installation

namespace Dot

open PEJ3AffineToBirthCache (affineCoordinate affineCoordinate_spec)
open PEJ5FramedRowAndCache (fractionOf_positive fractionOf_value)
open PEJ3CacheBirthWrite (Represents decodeAt)
open ScaleRoot.Physical (powerWord_value powerWord_length)
open LayerFrames (absoluteWord absoluteWord_value)
open LayerOutputResidual (Fits maxWidth affine_scan_bound)
open PEJ3BirthValueTape (SignedWord)
open PEJ3BitMultiply (mul mul_value mul_length_le)
open PEJ3BitAdd (add add_value add_length_le)

variable {k v : ℕ}

def keyWord (row : CacheRow k v) (i : Fin k) : RationalWord :=
  ⟨row.keys i, powerWord row.birth⟩

def contribution (q : Fin k → RationalWord) (row : CacheRow k v) : RationalWord :=
  absoluteWord (affineCoordinate q (keyWord row) (fractionOf 0)).word

theorem contribution_value {birth : ℕ} (q : Fin k → RationalWord)
    (row : CacheRow k v) (stored : I10.KV k v) (rep : Represents row birth stored)
    (hq : ∀ i, 0 < value (q i).denominator) :
    0 < value (contribution q row).denominator ∧
    (contribution q row).getValue = |J3.rationalDot (fun i => (q i).getValue) stored.key| := by
  have hp (i : Fin k) : 0 < value (keyWord row i).denominator := by
    change 0 < value (powerWord row.birth)
    rw [powerWord_value]
    positivity
  have he (i : Fin k) : (keyWord row i).getValue = stored.key i := by
    rw [← rep.2.1 i]
    simp [keyWord,RationalWord.getValue,powerWord_value,rep.1,decodeAt]
  have h := affineCoordinate_spec q (keyWord row) (fractionOf 0) hq hp (fractionOf_positive 0)
  refine ⟨h.1,?_⟩
  rw [contribution,absoluteWord_value,h.2]
  simp only [he,fractionOf_value,add_zero,J3.rationalDot]

theorem contribution_fits {B : ℕ} (q : Fin k → RationalWord) (row : CacheRow k v)
    (hq : ∀ i, Fits (q i) B) (hk : ∀ i, (row.keys i).2.length ≤ B)
    (hb : row.birth+1 ≤ B) : Fits (contribution q row) ((4^k*6)*B) := by
  have keys (i : Fin k) : Fits (keyWord row i) B := by
    refine ⟨hk i,?_⟩
    change (powerWord row.birth).length ≤ B
    rwa [powerWord_length]
  have z : Fits (fractionOf 0) 1 := by unfold Fits; decide
  have zB : Fits (fractionOf 0) B := ⟨z.1.trans (by omega),z.2.trans (by omega)⟩
  have w := (affine_scan_bound q (keyWord row) (fractionOf 0) B hq keys zB).1
  have le : maxWidth B k ≤ (4^k*6)*B := by
    rw [maxWidth,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨w.1.trans le,w.2.trans le⟩

/-- Keep the growing accumulator on the left of all three products.
This makes the width recurrence additive even when no query is reduced. -/
def plus (x y : RationalWord) : RationalWord :=
  ⟨(false, add (mul x.numerator.2 y.denominator) (mul x.denominator y.numerator.2)),
    mul x.denominator y.denominator⟩

theorem plus_den {x y : RationalWord} (dx : 0 < value x.denominator)
    (dy : 0 < value y.denominator) : 0 < value (plus x y).denominator := by
  change 0 < value (mul x.denominator y.denominator)
  rw [mul_value]
  exact Nat.mul_pos dx dy

theorem plus_value {x y : RationalWord} (sx : x.numerator.1 = false)
    (sy : y.numerator.1 = false) (dx : 0 < value x.denominator)
    (dy : 0 < value y.denominator) : (plus x y).getValue = x.getValue + y.getValue := by
  have px : (value x.denominator : ℚ) ≠ 0 := by exact_mod_cast dx.ne'
  have py : (value y.denominator : ℚ) ≠ 0 := by exact_mod_cast dy.ne'
  simp [plus, RationalWord.getValue, PEJ3BirthValueTape.decodeSigned,
    PEJ3BitDivision.signedWord, sx, sy, add_value, mul_value]
  field_simp

theorem plus_fit {x y : RationalWord} {M B : ℕ} (hx : Fits x M) (hy : Fits y B) :
    Fits (plus x y) (M+2*B+1) := by
  obtain ⟨xn,xd⟩ := hx
  obtain ⟨yn,yd⟩ := hy
  have a : (mul x.numerator.2 y.denominator).length ≤ M+2*B :=
    (mul_length_le _ _).trans (by omega)
  have b : (mul x.denominator y.numerator.2).length ≤ M+2*B :=
    (mul_length_le _ _).trans (by omega)
  exact ⟨(add_length_le _ _).trans (Nat.succ_le_succ (max_le a b)),
    (mul_length_le x.denominator y.denominator).trans (by omega)⟩

theorem plus_program {X : Type} {f g : (X → SignedWord) → RationalWord}
    (a : Static.WordProgram f) (b : Static.WordProgram g) :
    Static.WordProgram (fun μ => plus (f μ) (g μ)) := by
  have l := Static.both (Static.clearSign a.1) b.2 Static.mul_gate
  have r := Static.both a.2 (Static.clearSign b.1) Static.mul_gate
  have n := Static.both l r Static.add_gate
  have d := Static.both a.2 b.2 Static.mul_gate
  exact ⟨n,d⟩

def advance (q : Fin k → RationalWord) (x : RationalWord) (r : CacheRow k v) :=
  plus x (contribution q r)

def total (q : Fin k → RationalWord) (rs : List (CacheRow k v)) :=
  rs.foldl (advance q) (fractionOf 0)

theorem total_spec {n : ℕ} (q : Fin k → RationalWord) (rows : Fin n → CacheRow k v)
    (birth : Fin n → ℕ) (stored : Fin n → I10.KV k v)
    (rep : ∀ i, Represents (rows i) (birth i) (stored i))
    (hq : ∀ i, 0 < value (q i).denominator) :
    let z := total q (List.ofFn rows)
    z.numerator.1 = false ∧ 0 < value z.denominator ∧
    z.getValue = J3.dotBound (fun i => (q i).getValue) stored := by
  induction n with
  | zero =>
    simp only [total,List.ofFn_zero,List.foldl_nil,J3.dotBound,Finset.univ_eq_empty,
      Finset.sum_empty,fractionOf_value]
    exact ⟨rfl,fractionOf_positive _,trivial⟩
  | succ n ih =>
    obtain ⟨s,h,e⟩ := ih (fun i => rows i.castSucc) (fun i => birth i.castSucc)
      (fun i => stored i.castSucc) (fun i => rep i.castSucc)
    obtain ⟨hr,er⟩ := contribution_value q (rows (Fin.last n)) _ (rep _) hq
    rw [List.ofFn_succ_last]
    simp only [total,List.foldl_append,List.foldl_cons,List.foldl_nil,advance]
    refine ⟨rfl,plus_den h hr,?_⟩
    unfold total at s h e
    rw [plus_value s rfl h hr,e,er,J3.dotBound, J3.dotBound,Fin.sum_univ_castSucc]

def increment (k B : ℕ) := 2*((4^k*6)*B)+1

theorem total_width (q : Fin k → RationalWord) (rs : List (CacheRow k v)) (B : ℕ)
    (hq : ∀ i, Fits (q i) B)
    (rows : ∀ r ∈ rs, (∀ i, (r.keys i).2.length ≤ B) ∧ r.birth+1 ≤ B) :
    Fits (total q rs) (1+rs.length*increment k B) := by
  induction rs using List.reverseRecOn with
  | nil => simp only [total,List.foldl_nil,List.length_nil,zero_mul,add_zero]; unfold Fits; decide
  | append_singleton rs r ih =>
    have p := rows r (by simp)
    have recFit := ih (fun x h => rows x (by simp [h]))
    have next := plus_fit recFit (contribution_fits q r hq p.1 p.2)
    rw [List.length_append,List.length_singleton,Nat.succ_mul,← Nat.add_assoc]
    unfold total
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    simpa only [advance,total,increment,Nat.add_assoc] using next


inductive Lane (k : ℕ)
  | qNum (i : Fin k) | qDen (i : Fin k) | key (i : Fin k)
  | gridD | num | den
  deriving DecidableEq

open Lane

def rowInput (q : Fin k → RationalWord) (z : RationalWord) (r : CacheRow k v) :
    Lane k → SignedWord
  | qNum i => (q i).numerator
  | qDen i => (false,(q i).denominator)
  | key i => r.keys i
  | gridD => (false,powerWord r.birth)
  | num => z.numerator
  | den => (false,z.denominator)

def rowNext (x : Lane k → SignedWord) : RationalWord :=
  plus (Static.readWord num den x)
    (absoluteWord (affineCoordinate (fun i => Static.readWord (qNum i) (qDen i) x)
      (fun i => Static.readWord (key i) gridD x) (fractionOf 0)).word)

theorem rowNext_eq (q : Fin k → RationalWord) (z : RationalWord) (r : CacheRow k v) :
    rowNext (rowInput q z r) = advance q z r := rfl

/-- A single finite pair of programs for all birth widths, with no
lowest-terms hypothesis on the query, key or intermediate sum. -/
theorem row_program (k : ℕ) :
    Static.VectorProgram fun b (x : Lane k → SignedWord) => Static.splitWord (rowNext x) b := by
  have p := Static.affine (n := k)
    (fun x (i : Fin k) => Static.readWord (qNum i) (qDen i) x)
    (fun x (i : Fin k) => Static.readWord (key i) gridD x) (fun _ => fractionOf 0)
    (fun i => Static.read_word _ _) (fun i => Static.read_word _ _) (Static.fixed _)
  have ab : Static.WordProgram (fun x : Lane k → SignedWord =>
      absoluteWord (affineCoordinate (fun i => Static.readWord (qNum i) (qDen i) x)
        (fun i => Static.readWord (key i) gridD x) (fractionOf 0)).word) :=
    ⟨Static.clearSign p.1,p.2⟩
  have prog : Static.WordProgram (@rowNext k) :=
    plus_program (Static.read_word num den) ab
  apply Static.vector
  intro b
  cases b
  · exact prog.1
  · exact prog.2

theorem native_step (k : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (dst : Bool ↪ T) (C : ℕ),
    ∀ (K : Type) [DecidableEq K] (src : Lane k → K) (p : T ↪ K),
    (∀ i l, src i ≠ p l) →
    ∃ code : Cmd K, ∀ (v : ℕ) (q : Fin k → RationalWord) (z : RationalWord)
      (r : CacheRow k v) (m : Mem K) (B : ℕ),
      (∀ i, Fits (q i) B) → Fits z B → r.birth+1 ≤ B →
      (∀ i, (r.keys i).2.length ≤ B) →
      (∀ i, m (src i) = Static.signed (rowInput q z r i)) → (∀ l, m (p l) = []) →
      ∃ t ≤ C*(B+1)^2,
        Exec code m (overlay (dst.trans p) m
          (fun b => Static.signed (Static.splitWord (advance q z r) b))) t := by
  obtain ⟨T,iT,dst,C,h⟩ := row_program k
  refine ⟨T,iT,dst,C,?_⟩
  intro K inst src p apart
  obtain ⟨c,hc⟩ := h K src p apart
  refine ⟨c,?_⟩
  intro v q z r m B hq hz hb hk read fresh
  have width : ∀ i, (rowInput q z r i).2.length ≤ B := by
    intro j
    cases j with
    | qNum i => exact (hq i).1
    | qDen i => exact (hq i).2
    | key i => exact hk i
    | gridD => simpa only [rowInput,powerWord_length] using hb
    | num => exact hz.1
    | den => exact hz.2
  exact (hc (rowInput q z r) m B width read fresh).2

end Dot


namespace Dot

open LayerOutputResidual (Fits)

def factor (k c : ℕ) := c + 2*(4^k*6)*c + 2

theorem fits_width {c J Q B n : ℕ} (k : ℕ) (hj : n+1 ≤ J) (hb : B ≤ c*bits J Q) :
    B+(1+(n+1)*increment k B) ≤ factor k c*J*bits J Q := by
    let C := factor k c
    change _ ≤ C*J*bits J Q
    have jp : 1 ≤ J := by omega
    have bp : 1 ≤ bits J Q := by unfold bits; omega
    have a : B ≤ J*(c*bits J Q) := hb.trans (Nat.le_mul_of_pos_left _ jp)
    have b := Nat.mul_le_mul hj (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (4^k*6) hb)) 1)
    have j := Nat.le_mul_of_pos_right J bp
    have e : C*J*bits J Q = J*(c*bits J Q) + J*(2*(4^k*6*(c*bits J Q))+1) +
        (2*(J*bits J Q)-J) := by
      have e' : C*J*bits J Q + J =
          J*(c*bits J Q) + J*(2*(4^k*6*(c*bits J Q))+1) + 2*(J*bits J Q) := by
        unfold C factor
        ring
      omega
    rw [e]
    unfold increment
    omega

/-- The last native reduction accepts the actual, potentially unreduced,
words of the linear-growth fold. Neither a host-computed rational D nor
a supplied exponent occurs in the program. The starting fields here are
the **output** of the fold, not a claim to have run the cache loop. -/
theorem total_to_scale {k v n : ℕ} (hk : 0 < k)
    (p : HeadPrepared k v) (q : Fin k → RationalWord)
    (qpos : ∀ i, 0 < value (q i).denominator) (qval : ∀ i, (q i).getValue = p.query i)
    (rows : Fin (n+1) → CacheRow k v) (birth : Fin (n+1) → ℕ)
    (stored : Fin (n+1) → I10.KV k v) (tail : List PEJ3ScoreTape.Cell)
    (rep : ∀ i, PEJ3CacheBirthWrite.Represents (rows i) (birth i) (stored i))
    (parked : p.appended.appended.tape =
      ⟨(cacheCells (List.ofFn rows)).reverse,.endRows::tail⟩)
    (τ V : RationalWord) (ht : 0 < τ.getValue) (pt : 0 < value τ.denominator)
    (pv : 0 < value V.denominator)
    (B J Q c : ℕ) (hj : n+1 ≤ J) (hb : B ≤ c*bits J Q)
    (tFit : Fits τ B) (vFit : Fits V B) (qw : ∀ i, Fits (q i) B)
    (rw : ∀ j, (∀ i, ((rows j).keys i).2.length ≤ B) ∧ (rows j).birth+1 ≤ B) :
    let D := total q (List.ofFn rows)
    let C := c + 2*(4^k*6)*c + 2
    ∃ s t, scaleFromCache n v τ.getValue V.getValue p.query p.appended.appended.tape = some s ∧
      s.cacheAfter = p.appended.appended.tape ∧
      t ≤ (44000*((encode k).length+Nat.clog 2 k+5*C+8)^3)*localWork J Q ∧
      Exec (Scale.code k) (Scale.start τ V D) (Scale.finish τ V D (fractionOf s.scale)) t := by
  intro D C
  have hfit := total_width q (List.ofFn rows) B qw (by
    intro r h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact rw i)
  rw [List.length_ofFn] at hfit
  let W := B+(1+(n+1)*increment k B)
  have fits : ScaleProducts.Fits τ V D W :=
    ⟨tFit.1.trans (Nat.le_add_right ..),tFit.2.trans (Nat.le_add_right ..),
      vFit.1.trans (Nat.le_add_right ..),vFit.2.trans (Nat.le_add_right ..),
      hfit.1.trans (Nat.le_add_left ..),hfit.2.trans (Nat.le_add_left ..)⟩
  have hW : W ≤ C*J*bits J Q := fits_width k hj hb
  obtain ⟨_,hd,hD⟩ := total_spec q rows birth stored rep qpos
  rw [funext qval] at hD
  have same := PEJ5FramedRowAndCache.scaleFromCache_framed τ.getValue V.getValue
    p.query rows birth stored rep tail
  dsimp only at same
  rw [← hD] at same
  obtain ⟨t,h,run⟩ := Scale.scale_exec k hk τ V D ht pt pv hd W fits
  rw [parked]
  exact ⟨_,t,same,rfl,h.trans (Scale.local_clock k W J Q C (by omega) hW),run⟩

end Dot

namespace Cache
open Dot Dot.Lane
open LayerOutputResidual (Fits)
open PEJ5NativeLayerTail
open PEJ3BirthValueTape (SignedWord)
open PEJ4NativeRoot (pos marks)
variable {k v : ℕ}

section
variable {K : Type} [DecidableEq K]

/-- Rows have fixed field count, but no separate row terminator inside
the cache. Leave the next birth untouched even if its first cell is none. -/
def pull (a b : K) : List K → Cmd K
  | [] => .skip
  | i :: is => .seq (Scatter.splitField a b i) (pull a b is)

def block (w : K → List Bool) (is : List K) := is.flatMap fun i => field (w i)

theorem pull_exec (a b : K) (ab : a ≠ b) (is : List K) (w : K → List Bool)
    (nd : is.Nodup) (away : a ∉ is) (privateB : b ∉ is)
    (m n : Mem K) (tail : Tape) (ha : m a = block w is ++ tail) (hb : m b = [])
    (clean : ∀ i ∈ is, m i = []) (he : n a = tail)
    (written : ∀ i ∈ is, n i = field (w i))
    (keep : ∀ i, i ≠ a → i ∉ is → n i = m i) :
    Exec (pull a b is) m n (Scatter.scans w is) := by
  induction is generalizing m with
  | nil =>
    have eq : m = n := by
      funext i
      by_cases h : i = a
      · subst i; rw [ha,he]; rfl
      exact (keep _ h (by simp)).symm
    subst n
    exact .skip m
  | cons i is ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at away privateB
    let z := update (update m a (block w is ++ tail)) i (field (w i))
    have first : Exec (Scatter.splitField a b i) m z (8*(w i).length+4) :=
      Scatter.splitField_exec a b i ab away.1 privateB.1 (w i) m (block w is ++ tail)
        (by simp [ha,block,List.append_assoc]) hb (clean i (by simp))
    have rest : Exec (pull a b is) z n (Scatter.scans w is) := by
      refine ih nodup away.2 privateB.2 z (by simp [z,away.1])
        (by simp [z,privateB.1,ab.symm,hb]) ?_ (fun j hj => written j (by simp [hj])) ?_
      · intro j hj
        have ja : j ≠ a := by rintro rfl; exact away.2 hj
        have ji : j ≠ i := by rintro rfl; contradiction
        simp [z,ja,ji,clean j (by simp [hj])]
      · intro j ja nj
        by_cases e : j = i
        · subst j; simp [z,written i (by simp)]
        · simp [z,e,ja,keep j ja (by simp [e,nj])]
    simpa only [pull,Scatter.scans,List.map_cons,List.sum_cons,add_assoc] using first.seq rest

omit [DecidableEq K] in
theorem pull_cost (is : List K) (w : K → List Bool) (B : ℕ)
    (hw : ∀ i ∈ is, (w i).length ≤ B) :
    Scatter.scans w is ≤ is.length*(8*B+4)+1 := by
  induction is with
  | nil => simp [Scatter.scans]
  | cons i is ih =>
    specialize ih (fun j h => hw j (by simp [h]))
    have h := hw i (by simp)
    simp only [Scatter.scans,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul] at *
    omega

end

inductive Key (k v : ℕ)
  | src | tmp | port (i : Lane k) | val (j : Fin v)
  deriving DecidableEq

open Key

def order (k v : ℕ) : List (Key k v) :=
  (List.finRange k).map (fun i => port (key i)) ++ (List.finRange v).map val

theorem unique (k v : ℕ) : (order k v).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨(List.nodup_finRange k).map (by intro i j e; simpa using e),
    (List.nodup_finRange v).map (by intro i j e; simpa using e),
    by intro i h j hj; simp at h hj; obtain ⟨_,rfl⟩ := h; obtain ⟨_,rfl⟩ := hj; simp⟩

def payload (r : CacheRow k v) : Key k v → List Bool
  | port (key i) => signedBody (r.keys i)
  | val j => signedBody (r.values j)
  | _ => []

theorem segment {d : ℕ} (w : Fin d → SignedWord) :
    wire (encodeRows (List.ofFn w)) =
      (List.finRange d).flatMap (fun i => field (signedBody (w i))) := by
  have f (xs : List SignedWord) :
      wire (encodeRows xs) = xs.flatMap (fun x => field (signedBody x)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change wire (encodeWord x ++ encodeRows xs) = _
      rw [show ∀ a b, wire (a++b) = wire a ++ wire b from fun _ _ => List.map_append,
        StoredFrames.wire_word,ih]
      rfl
  rw [f,List.ofFn_eq_map,List.flatMap_map]

theorem body_wire (r : CacheRow k v) :
    wire (encodeRecord r) =
      field (List.replicate r.birth true) ++ block (payload r) (order k v) := by
  have birth : wire (PEJ3BirthValueTape.encodeBirth r.birth) =
      field (List.replicate r.birth true) := by
    simp [wire,PEJ3BirthValueTape.encodeBirth,field]
  have split (a b : List PEJ3ScoreTape.Cell) : wire (a++b) = wire a ++ wire b := List.map_append
  rw [encodeRecord,split,split,birth,segment,segment,List.append_assoc]
  simp only [block,order,List.flatMap_append,List.flatMap_map]
  rfl

def blank (q : Fin k → RationalWord) (z : RationalWord) (tail : Tape) : Mem (Key k v)
  | src => tail
  | port (qNum i) => Static.signed (q i).numerator
  | port (qDen i) => pos (q i).denominator
  | port num => Static.signed z.numerator
  | port den => pos z.denominator
  | _ => []

def readyRow (q : Fin k → RationalWord) (z : RationalWord) (r : CacheRow k v)
    (tail : Tape) : Mem (Key k v)
  | src => tail
  | tmp => []
  | port i => Static.signed (rowInput q z r i)
  | val j => Static.signed (r.values j)


def zerosFromField {K : Type} (a b : K) : Cmd K :=
  .loop a (fun x => x.join.isSome) (.seq (.pop a) (.push b (some false)))

def powerFromField {K : Type} (a b : K) : Cmd K :=
  .seq (.seq (.push b none) (.push b (some true)))
    (.seq (zerosFromField a b) (.seq (.pop a) (.push b (some false))))

private theorem zerosFromField_exec {K : Type} [DecidableEq K] (a b : K) (ab : a ≠ b)
    (u : ℕ) (tail : Tape) (m : Mem K) (ha : m a = field (List.replicate u true) ++ tail) :
    Exec (zerosFromField a b) m
      (update (update m a (none :: tail)) b (List.replicate u (some false) ++ m b))
      (3*u+1) := by
  induction u generalizing m with
  | zero =>
    have h : update (update m a (none :: tail)) b (m b) = m := by
      simp [← show m a = none :: tail from ha]
    rw [List.replicate_zero, List.nil_append, h]
    exact Exec.stop (by simp [ha,field])
  | succ u ih =>
    let n := update m a (m a).tail
    let z := update n b (some false :: n b)
    have rest := ih z (by simp [z,n,ab,ha,field,List.replicate_succ])
    have run := Exec.more (pred := fun x => x.join.isSome) (k := a)
      (by simp [ha,field,List.replicate_succ]) (.seq (.pop m a) (.push n b (some false))) rest
    have e : update (update z a (none :: tail)) b (List.replicate u (some false) ++ z b) =
        update (update m a (none :: tail)) b (List.replicate (u+1) (some false) ++ m b) := by
      funext i
      by_cases h : i = b
      · subst i; simp [z,n,ab.symm,List.replicate_add,List.append_assoc]
      by_cases g : i = a
      · subst i; simp [ab]
      simp [z,n,h,g]
    rw [e] at run
    rw [show 3*(u+1)+1 = 1+(1+1)+(3*u+1) by omega]
    exact run

theorem powerFromField_exec {K : Type} [DecidableEq K] (a b : K) (ab : a ≠ b)
    (u : ℕ) (tail : Tape) (m : Mem K) (ha : m a = field (List.replicate u true) ++ tail)
    (hb : m b = []) :
    Exec (powerFromField a b) m
      (update (update m a tail) b (Static.signed (false,powerWord u))) (3*u+5) := by
  let n := update m b [some true,none]
  have seedRun : Exec (.seq (.push b none) (.push b (some true))) m n (1+1) := by
    simpa [n,hb] using Exec.seq (Exec.push m b none) (Exec.push _ b (some true))
  have loop := zerosFromField_exec a b ab u tail n (by simp [n,ab,ha])
  let z := update (update n a (none :: tail)) b (List.replicate u (some false) ++ n b)
  have finish := Exec.seq (Exec.pop z a) (Exec.push _ b (some false))
  have eq (j : ℕ) : powerWord j = List.replicate j false ++ [true] := by
    induction j with
    | zero => rfl
    | succ j ih => rw [powerWord,ih,List.replicate_succ]; rfl
  have e : update (update z a (z a).tail) b (some false :: update z a (z a).tail b) =
      update (update m a tail) b (Static.signed (false,powerWord u)) := by
    funext i
    by_cases h : i = b
    · subst i; simp [z,n,ab.symm,Static.signed,field,eq,List.append_assoc]
    by_cases g : i = a
    · subst i; simp [z,ab]
    simp [z,n,h,g]
  rw [e] at finish
  rw [show 3*u+5 = 1+1+(3*u+1+(1+1)) by omega]
  exact .seq seedRun (.seq loop finish)

def readRow (k v : ℕ) : Cmd (Key k v) :=
  .seq (powerFromField src (port gridD)) (pull src tmp (order k v))

def readCost (r : CacheRow k v) := 3*r.birth+5 + Scatter.scans (payload r) (order k v)

theorem read_exec (q : Fin k → RationalWord) (z : RationalWord) (r : CacheRow k v) (tail : Tape) :
    Exec (readRow k v) (blank q z (wire (encodeRecord r) ++ tail))
      (readyRow q z r tail) (readCost r) := by
  let m : Mem (Key k v) := blank q z (wire (encodeRecord r) ++ tail)
  have power := powerFromField_exec src (port gridD) (by simp) r.birth
    (block (payload r) (order k v) ++ tail) m (by simp [m,blank,body_wire,List.append_assoc]) rfl
  refine power.seq (pull_exec src tmp (by simp) (order k v) (payload r)
    (unique k v) (by simp [order]) (by simp [order]) _ _ tail (by simp) rfl ?_ rfl ?_ ?_)
  · intro i h
    simp [order] at h
    rcases h with ⟨j,rfl⟩|⟨j,rfl⟩ <;> rfl
  · intro i h
    simp [order] at h
    rcases h with ⟨j,rfl⟩|⟨j,rfl⟩ <;> rfl
  · intro i hi hx
    cases i with
    | port p => cases p <;> first | rfl | simp [order] at hx
    | _ => first | rfl | contradiction | simp [order] at hx

theorem read_bound (r : CacheRow k v) (B : ℕ)
    (hu : r.birth + 1 ≤ B) (hk : ∀ i, (r.keys i).2.length ≤ B)
    (hv : ∀ j, (r.values j).2.length ≤ B) :
    readCost r ≤ 3*B+5+(k+v)*(8*(B+1)+4)+1 := by
  have h := pull_cost (order k v) (payload r) (B+1) (by
    intro i mem
    simp [order] at mem
    rcases mem with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Nat.succ_le_succ (hk j)
    · exact Nat.succ_le_succ (hv j))
  rw [show (order k v).length = k+v by simp [order]] at h
  unfold readCost
  omega

end Cache

namespace Clone
variable {K : Type}

def put (d : Bool) (b c : K) (x : Option Bool) : Cmd K :=
  .seq (.push b x) (if d then .push c x else .skip)

def chooseTop (d : Bool) (a b c : K) : Cmd K :=
  .test a (fun z => z == some none)
    (.test a (fun _ => true) (put d b c none) .skip)
    (.test a (fun z => z == some (some true))
      (put d b c (some true)) (put d b c (some false)))

def pass (d : Bool) (a b c : K) : Cmd K :=
  .loop a Option.isSome (.seq (chooseTop d a b c) (.pop a))

def cloneStack (a b c : K) : Cmd K :=
  .seq (pass true a b c) (pass false b a c)

variable [DecidableEq K]

theorem pass_exec {a b c : K} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (d : Bool) (m : Mem K) (xs : Tape) (h : m a = xs) :
    Exec (pass d a b c) m
      (update (update (update m a []) b (xs.reverse ++ m b)) c
        (if d then xs.reverse ++ m c else m c)) (6*xs.length+1) := by
  induction xs generalizing m with
  | nil =>
    have e : update m a [] = m := by rw [← h,Function.update_eq_self]
    rw [e]
    simp only [List.reverse_nil,List.nil_append,ite_self,Function.update_eq_self]
    exact .stop (by simp [h])
  | cons x xs ih =>
    let n := update m b (x :: m b)
    let v := if d then update n c (x :: n c) else n
    have send : Exec (put d b c x) m v (1+1) := by
      cases d
      · exact .seq (.push _ _ _) (.skip _)
      · exact .seq (.push _ _ _) (.push _ _ _)
    have first : Exec (chooseTop d a b c) m v (1+(1+(1+1))) := by
      cases x with
      | none => exact .yes (by simp [h]) (.yes rfl send)
      | some y =>
        cases y
        · exact .no (by simp [h]) (.no (by simp [h]) send)
        · exact .no (by simp [h]) (.yes (by simp [h]) send)
    have rest := ih (update v a (v a).tail) (by cases d <;> simp [v,n,ab,ac,h])
    have step := Exec.more (k := a) (pred := Option.isSome) (by simp [h])
      (.seq first (.pop _ a)) rest
    rw [show 6*(x::xs).length+1 = 1+(1+(1+(1+1))+1)+(6*xs.length+1) by simp; omega]
    apply Eq.mp (congrArg (fun z => Exec (pass d a b c) m z
      (1+(1+(1+(1+1))+1)+(6*xs.length+1))) ?_) step
    funext i
    by_cases ic : i = c
    · subst i; cases d <;> simp [v,n,bc.symm,ac.symm]
    by_cases ib : i = b
    · subst i; cases d <;> simp [v,n,bc,ab.symm]
    by_cases ia : i = a
    · subst i; simp [ac,ab]
    cases d <;> simp [ia,ib,ic,v,n]

theorem cloneStack_exec {a b c : K} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xs : Tape) (m : Mem K) (ha : m a = xs.reverse) (hb : m b = []) (hc : m c = []) :
    Exec (cloneStack a b c) m (update m c xs) (12*xs.length+2) := by
  have fst := pass_exec ab ac bc true m xs.reverse ha
  simp only [List.reverse_reverse,List.length_reverse,hb,hc,List.append_nil] at fst
  let n := update (update (update m a []) b xs) c xs
  have snd := pass_exec ab.symm bc ac false n xs (by simp [n,bc])
  have run := Exec.seq fst snd
  rw [show 12*xs.length+2 = 6*xs.length+1+(6*xs.length+1) by omega]
  apply Eq.mp (congrArg (fun z => Exec (cloneStack a b c) m z
    (6*xs.length+1+(6*xs.length+1))) ?_) run
  funext i
  by_cases ic : i = c
  · subst i; simp [n]
  by_cases ia : i = a
  · subst i; simp [n,ac,ab,ha]
  by_cases ib : i = b
  · subst i; simp [n,bc,ab.symm,hb]
  simp [n,ia,ib,ic]

end Clone

namespace Cache

open Dot Dot.Lane Key
open LayerOutputResidual (Fits)

variable {k v : ℕ}

section Wipe
variable {K : Type} [DecidableEq K]

def wipe : List K → Cmd K
  | [] => .skip
  | i::is => .seq (Static.erase i) (wipe is)

theorem wipe_exec (is : List K) (m n : Mem K) (B : ℕ)
    (bound : ∀ i ∈ is, (m i).length ≤ B)
    (post : ∀ i ∈ is, n i = []) (other : ∀ i ∉ is, n i = m i) :
    ∃ t ≤ is.length*(2*B+1)+1, Exec (wipe is) m n t := by
  induction is generalizing m with
  | nil =>
    have e : n = m := funext fun i => other i (by simp)
    subst n
    exact ⟨1,by simp,.skip m⟩
  | cons i is ih =>
    have he := Static.erase_exec m i
    obtain ⟨t,ht,h⟩ := ih (update m i []) (by
      intro j hj
      by_cases e : j = i
      · subst j; simp
      · rw [Function.update_of_ne e]
        exact bound _ (by simp [hj])) (fun j hj => post _ (by simp [hj])) (by
      intro j hj
      by_cases e : j = i
      · subst j; rw [Function.update_self]; exact post i (by simp)
      · rw [Function.update_of_ne e]
        exact other _ (by simp [e,hj]))
    refine ⟨_,?_,he.seq h⟩
    have := bound i (by simp)
    rw [List.length_cons,Nat.succ_mul is.length]
    omega

end Wipe

def dirty (k v : ℕ) : List (Key k v) :=
  port num :: port den :: port gridD :: order k v

def emptyZ (q : Fin k → RationalWord) (tail : Tape) : Mem (Key k v)
  | src => tail
  | port (qNum i) => Static.signed (q i).numerator
  | port (qDen i) => PEJ4NativeRoot.pos (q i).denominator
  | _ => []

theorem wipe_ready (q : Fin k → RationalWord) (z : RationalWord) (r : CacheRow k v)
    (tail : Tape) (B : ℕ) (hz : Fits z B)
    (hb : r.birth+1 ≤ B) (hk : ∀ i, (r.keys i).2.length ≤ B)
    (hv : ∀ i, (r.values i).2.length ≤ B) :
    ∃ t ≤ (k+v+3)*(2*(B+2)+1)+1,
      Exec (wipe (dirty k v)) (readyRow q z r tail) (emptyZ q tail) t := by
  rw [show k+v+3 = (dirty k v).length by simp [dirty,order]]
  refine wipe_exec _ _ _ _ ?_ ?_ ?_
  · intro i h
    simp [dirty,order] at h
    have width (w : PEJ3BirthValueTape.SignedWord) (hw : w.2.length ≤ B) :
        (Static.signed w).length ≤ B+2 := by simp [Static.signed,field]; omega
    rcases h with rfl|rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · exact width z.numerator hz.1
    · exact width (false,z.denominator) hz.2
    · exact width (false,powerWord r.birth) (by simpa only [ScaleRoot.Physical.powerWord_length] using hb)
    · exact width (r.keys j) (hk j)
    · exact width (r.values j) (hv j)
  · intro i h
    simp [dirty,order] at h
    rcases h with rfl|rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩ <;> rfl
  · intro i h
    cases i with
    | port p => cases p <;> first | rfl | simp [dirty,order] at h
    | _ => first | rfl | simp [dirty,order] at h

end Cache

namespace Cache

open Dot Dot.Lane Key
open LayerOutputResidual (Fits)
variable {k v : ℕ} {T : Type}

abbrev Slots (k v : ℕ) (T : Type) := Key k v ⊕ T

def join (a : Mem (Key k v)) (b : Mem T) : Mem (Slots k v T) := Sum.elim a b

def front (a : Mem (Key k v)) : Mem (Slots k v T) := join a (fun _ => [])

noncomputable def written (a : Mem (Key k v)) (dst : Bool ↪ T) (w : RationalWord) :=
  join a (overlay dst (fun _ => []) (fun i => Static.signed (Static.splitWord w i)))

theorem placed (a : Mem (Key k v)) (dst : Bool ↪ T) (w : RationalWord) :
    overlay (dst.trans Function.Embedding.inr) (front a)
      (fun i => Static.signed (Static.splitWord w i)) = written a dst w := by
  funext i
  rcases i with i|j
  · rw [overlay_away _ _ _ (by intro l h; cases h)]
    rfl
  by_cases h : ∃ i, dst i = j
  · obtain ⟨i,rfl⟩ := h
    exact (overlay_at (dst.trans Function.Embedding.inr) _ _ i).trans (overlay_at dst (fun _ => []) (fun b => Static.signed (Static.splitWord w b)) i).symm
  have hj : ∀ i, dst i ≠ j := fun i e => h ⟨i,e⟩
  rw [overlay_away _ _ _ (fun i eq => hj i (Sum.inr.inj eq))]
  exact (overlay_away dst (fun _ => []) (fun b => Static.signed (Static.splitWord w b)) hj).symm

variable [DecidableEq T]

theorem extend {c : Cmd (Key k v)} {m n : Mem (Key k v)} {t : ℕ}
    (run : Exec c m n t) (other : Mem T) :
    Exec (c.rename Function.Embedding.inl) (join m other) (join n other) t := by
  let u : Mem (Slots k v T) := join m other
  have eq (a : Mem (Key k v)) : overlay Function.Embedding.inl u a = join a other := by
    funext i
    cases i with
    | inl i => exact overlay_at Function.Embedding.inl u a i
    | inr j => exact overlay_away Function.Embedding.inl u a (fun i h => by cases h)
  rw [← eq,← eq]
  exact run.rename Function.Embedding.inl u

def back (k v : ℕ) (dst : Bool ↪ T) : Cmd (Slots k v T) :=
  .seq (Scatter.splitField (.inr (dst false)) (.inl tmp) (.inl (port num)))
    (Scatter.splitField (.inr (dst true)) (.inl tmp) (.inl (port den)))

theorem back_exec (q : Fin k → RationalWord) (v : ℕ) (z : RationalWord) (tail : Tape)
    (dst : Bool ↪ T) :
    Exec (back k v dst) (written (emptyZ q tail) dst z) (front (blank q z tail))
      (8*(z.numerator.2.length+1)+4+(8*(z.denominator.length+1)+4)) := by
  let m := written (emptyZ (v := v) q tail) dst z
  have fieldAt (j : Bool) : m (.inr (dst j)) = Static.signed (Static.splitWord z j) :=
    overlay_at dst (fun _ => []) (fun b => Static.signed (Static.splitWord z b)) j
  let u := signedBody z.numerator
  let d := signedBody (false,z.denominator)
  have f := Scatter.splitField_exec (.inr (dst false)) (.inl tmp) (.inl (port num))
    (by simp) (by simp) (by simp) u m [] (by rw [fieldAt,List.append_nil]; rfl) rfl rfl
  let n := update (update m (.inr (dst false)) []) (.inl (port num)) (field u)
  have g := Scatter.splitField_exec (.inr (dst true)) (.inl tmp) (.inl (port den))
    (by simp) (by simp) (by simp) d n [] (by simp [n,fieldAt]; rfl) rfl rfl
  have eq : update (update n (.inr (dst true)) []) (.inl (port den)) (field d) =
      front (blank q z tail) := by
    funext i
    rcases i with i|j
    · cases i with
      | port i => cases i <;> rfl
      | _ => rfl
    by_cases e : j = dst true
    · subst j; simp [front,join]
    by_cases h : j = dst false
    · subst j; simp [front,join,n]
    have away : ∀ b, dst b ≠ j := by intro b; cases b; exact Ne.symm h; exact Ne.symm e
    simp [n,h,e]
    exact overlay_away dst (fun _ => []) (fun b => Static.signed (Static.splitWord z b)) away
  rw [eq] at g
  exact f.seq g

end Cache

namespace Cache

open Dot Dot.Lane Key
open LayerOutputResidual (Fits)
variable {k v : ℕ} {T : Type} [DecidableEq T]

def loopBody (core : Cmd (Slots k v T)) (dst : Bool ↪ T) :=
  Cmd.seq ((readRow k v).rename Function.Embedding.inl)
    (.seq core (.seq ((wipe (dirty k v)).rename Function.Embedding.inl) (back k v dst)))

def loop (core : Cmd (Slots k v T)) (dst : Bool ↪ T) :=
  Cmd.loop (.inl src) Option.isSome (loopBody core dst)

def cost (k v C M : ℕ) :=
  (3*M+5+(k+v)*(8*(M+1)+4)+1) + (C*(M+1)^2 +
    ((k+v+3)*(2*(M+2)+1)+1 + (16*(M+1)+8)))

def FitsRow (r : CacheRow k v) (B : ℕ) : Prop :=
  r.birth+1 ≤ B ∧ (∀ i, (r.keys i).2.length ≤ B) ∧ (∀ j, (r.values j).2.length ≤ B)

theorem fold_program (k v : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (dst : Bool ↪ T)
      (core : Cmd (Slots k v T)) (C : ℕ),
    ∀ (q : Fin k → RationalWord) (rs : List (CacheRow k v)) (z : RationalWord) (B W M : ℕ),
      (∀ i, Fits (q i) B) → (∀ r ∈ rs, FitsRow r B) → Fits z W → B ≤ M →
      W + rs.length*increment k B ≤ M →
      ∃ t ≤ rs.length*(cost k v C M+1)+1,
        Exec (loop core dst) (front (blank q z (wire (cacheCells rs))))
          (front (blank q (rs.foldl (advance q) z) [])) t := by
  classical
  obtain ⟨T,iT,dst,C,h⟩ := native_step k
  let _ : DecidableEq T := Classical.typeDecidableEq T
  obtain ⟨core,step⟩ := h (Slots k v T) (fun j => .inl (port j)) Function.Embedding.inr
    (by intro i j e; cases e)
  refine ⟨T,iT,inferInstance,dst,core,C,?_⟩
  intro q rs z B W M hq hrows hz hB hM
  have widen {w : RationalWord} {m : ℕ} (hw : Fits w m) (le : m ≤ M) : Fits w M :=
    ⟨hw.1.trans le,hw.2.trans le⟩
  induction rs generalizing z W with
  | nil => exact ⟨1,by simp,.stop rfl⟩
  | cons r rs ih =>
    rw [List.length_cons,Nat.succ_mul rs.length] at hM
    obtain ⟨b,keys,vals⟩ := hrows r (by simp)
    let next := advance q z r
    have hn : Fits next (W+increment k B) := by
      have a := plus_fit hz (contribution_fits q r hq keys b)
      simpa only [next,advance,increment,add_assoc] using a
    have zn := widen hn (by omega)
    have zm := widen hz (by omega)
    let tail := wire (cacheCells rs)
    let m : Mem (Slots k v T) := front (readyRow q z r tail)
    have read := extend (read_exec q z r tail) (fun _ : T => [])
    obtain ⟨t,ht,run⟩ := step v q z r m M (fun i => widen (hq i) hB) zm (b.trans hB)
      (fun i => (keys i).trans hB) (fun _ => rfl) (fun _ => rfl)
    change Exec core (front (readyRow q z r tail)) (overlay (dst.trans Function.Embedding.inr)
      (front (readyRow q z r tail)) (fun i => Static.signed (Static.splitWord next i))) t at run
    rw [placed] at run
    obtain ⟨u,hu,clean⟩ := wipe_ready q z r tail M zm (b.trans hB)
      (fun i => (keys i).trans hB) (fun i => (vals i).trans hB)
    have write := back_exec q v next tail dst
    have cycle := read.seq (run.seq ((extend clean _).seq write))
    obtain ⟨a,ha,rest⟩ := ih next (W+increment k B)
      (fun i hi => hrows i (by simp [hi])) hn (by omega)
    have tap : wire (cacheCells (r::rs)) = wire (encodeRecord r) ++ tail := List.map_append
    rw [tap,List.foldl_cons]
    have test : (wire (encodeRecord r) ++ tail).head?.isSome = true := by
      rw [body_wire]
      cases r.birth <;> simp [field,List.replicate_succ]
    have runAll := Exec.more (pred := Option.isSome) (k := Sum.inl (src : Key k v))
      (by exact test) cycle rest
    refine ⟨_,?_,runAll⟩
    have tmax := read_bound r M (b.trans hB)
      (fun i => (keys i).trans hB) (fun i => (vals i).trans hB)
    have a₁ := zn.1
    have a₂ := zn.2
    rw [List.length_cons,Nat.succ_mul rs.length]
    unfold cost at *
    omega

end Cache

namespace Repack

open Scatter
open Read (flip flip_exec)
variable {K : Type} {d : ℕ}

def unscan (a b : K) : List K → Cmd K
  | [] => .push a none
  | k :: ks => .seq (unscan a b ks) (splitField k b a)

section
variable [DecidableEq K]

theorem prepend_exec (a b o : K) (ab : a ≠ b) (ao : a ≠ o) (bo : b ≠ o)
    (xs : List Bool) (m : Mem K) (ha : m a = field xs)
    (hb : m b = []) :
    Exec (splitField a b o) m (update (update m a []) o (field xs ++ m o))
      (8*xs.length+4) := by
  let n := update (update m a [none]) b (xs.reverse.map some ++ m b)
  let z := update n a (n a).tail
  let y := update z o (none :: z o)
  have f : Exec (flip a b) m n (4*xs.length+1) :=
    flip_exec a b ab xs m [none] rfl (by simp [ha,field])
  have r := flip_exec b o bo xs.reverse y [] rfl (by simp [y,z,n,bo,ab.symm,hb])
  have q := Exec.seq f (.seq (.pop n a) (.seq (.push z o none) r))
  have e : update (update y b []) o (xs.reverse.reverse.map some ++ y o) =
      update (update m a []) o (field xs ++ m o) := by
    funext k
    by_cases h : k = o
    · subst k; simp [y,z,n,ao.symm,bo.symm,field,List.append_assoc]
    by_cases g : k = b
    · subst k; simp [bo,ab.symm,hb]
    by_cases u : k = a
    · subst k; simp [y,z,n,ao,ab]
    simp [y,z,n,h,g,u]
  rw [e,List.length_reverse] at q
  rw [show 8*xs.length+4 = 4*xs.length+1+(1+(1+(4*xs.length+1))) by omega]
  exact q

theorem unscan_exec (a b : K) (ab : a ≠ b) (ks : List K) (w : K → List Bool)
    (nd : ks.Nodup) (away : a ∉ ks) (privateB : b ∉ ks)
    (m n : Mem K) (tail : Tape) (ha : m a = stream w ks ++ tail) (hb : m b = [])
    (clean : ∀ k ∈ ks, m k = []) (he : n a = tail)
    (written : ∀ k ∈ ks, n k = field (w k))
    (keep : ∀ k, k ≠ a → k ∉ ks → n k = m k) :
    Exec (unscan a b ks) n m (scans w ks) := by
  induction ks generalizing m with
  | nil =>
    have eq : update n a (none :: n a) = m := by
      funext k
      by_cases h : k = a
      · subst k; simp [ha,he,stream]
      simp [h,keep k h (by simp)]
    rw [← eq]
    exact Exec.push _ _ _
  | cons k ks ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at away privateB
    let z := update (update m a (stream w ks ++ tail)) k (field (w k))
    have r : Exec (unscan a b ks) n z (scans w ks) := by
      refine ih nodup away.2 privateB.2 z (by simp [z,away.1])
        (by simp [z,privateB.1,ab.symm,hb]) ?_ (fun j hj => written j (by simp [hj])) ?_
      · intro j hj
        have ja : j ≠ a := by rintro rfl; exact away.2 hj
        have jk : j ≠ k := by rintro rfl; contradiction
        simp [z,ja,jk,clean j (by simp [hj])]
      · intro j ja nj
        by_cases e : j = k
        · subst j; simp [z,written k (by simp)]
        · simp [z,e,ja,keep j ja (by simp [e,nj])]
    have p := prepend_exec k b a (Ne.symm privateB.1) (Ne.symm away.1) ab.symm (w k) z
      (by simp [z]) (by simp [z,privateB.1,ab.symm,hb])
    have e : update (update z k []) a (field (w k) ++ z a) = m := by
      funext j
      by_cases ja : j = a
      · subst j; simp [z,away.1,ha,stream,List.append_assoc]
      by_cases jk : j = k
      · subst j; simp [(Ne.symm away.1),clean k (by simp)]
      simp [ja,jk,z]
    rw [e] at p
    rw [show scans w (k::ks) = scans w ks + (8*(w k).length+4) by
      simp only [scans,List.map_cons,List.sum_cons]; omega]
    exact Exec.seq r p

end

def pack (d : ℕ) : Cmd (Key d) := unscan .right .spare (order d)


theorem pack_exec (w : Fin d → RationalWord) (past tail : Tape) :
    Exec (pack d) (loaded w past tail) (source w past tail) (cost w) := by
  refine unscan_exec .right .spare (by simp) (order d) (fields w) (order_nodup d)
    (by simp [order,ports]) (by simp [order,ports]) (source w past tail)
    (loaded w past tail) tail ?_ rfl ?_ rfl ?_ ?_
  · rw [stream_storage]; rfl
  · intro k hk
    cases k <;> simp [order,ports,source] at *
  · intro k hk
    cases k <;> simp [order,ports,loaded,fields] at *
  · intro k h hk
    cases k <;> simp [order,ports,loaded,source] at *

end Repack

namespace Cache
open GeometricClock (localWork bits)

theorem cache_clock (k v C c : ℕ) :
    ∃ K : ℕ, ∀ M n J Q : ℕ, n+1 ≤ J → M ≤ c*J*bits J Q →
      (n+1)*(cost k v C M+1)+1+(k+v+20)*100*(J+1)*(M+2) ≤ K*localWork J Q := by
  let A := C+10*(k+v)+25
  let D := (k+v+20)*100
  refine ⟨(A+1+2*D)*(c+2)^2, ?_⟩
  intro M n J Q hj hm
  let b := bits J Q
  have hb : 0 < b := by unfold b bits; omega
  have hJ : 0 < J := by omega
  have hx : 0 < J*b := Nat.mul_pos hJ hb
  change M ≤ c*J*b at hm
  have hw : M+2 ≤ (c+2)*(J*b) := by
    rw [add_mul, ← mul_assoc c J b]
    omega
  have hc : cost k v C M+1 ≤ A*(M+2)^2 := by
    unfold cost A
    ring_nf
    omega
  have hp : 1 ≤ J*(M+2)^2 := Nat.mul_pos hJ (by positivity)
  have hs : M+2 ≤ (M+2)^2 := Nat.le_self_pow (by decide) _
  have hu : J^3*b^2 ≤ localWork J Q :=
    (Nat.mul_le_mul_left (J^3) (Nat.pow_le_pow_right hb (by decide : 2 ≤ 4))).trans
      (Nat.le_add_left _ _)
  calc
    _ ≤ J*(A*(M+2)^2) + J*(M+2)^2 + D*(2*J)*(M+2)^2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hj hc) hp)
        (Nat.mul_le_mul (Nat.mul_le_mul_left D (by omega : J+1 ≤ 2*J)) hs)
    _ = (A+1+2*D)*J*(M+2)^2 := by ring
    _ ≤ (A+1+2*D)*J*((c+2)*(J*b))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = ((A+1+2*D)*(c+2)^2)*(J^3*b^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu

end Cache

namespace Bus

open Cache Dot Dot.Lane Cache.Key
open LayerOutputResidual (Fits)
variable {k v : ℕ} {T : Type}
set_option synthInstance.maxSize 1024

abbrev Full (k v : ℕ) (T : Type) := Slots k v T ⊕ (Fin 3 ⊕ Scale.Port)

def state (u : Mem (Key k v)) (left query : Tape) (s : Mem Scale.Port) : Mem (Full k v T) :=
  Sum.elim (front u) (Sum.elim ![left,query,[]] s)

def qMap : Scatter.Key k → Full k v T
  | .left => .inr (.inl 0)
  | .right => .inr (.inl 1)
  | .spare => .inr (.inl 2)
  | .num i => .inl (.inl (port (qNum i)))
  | .den i => .inl (.inl (port (qDen i)))

def qPorts : Scatter.Key k ↪ Full k v T where
  toFun := qMap
  inj' := by
    intro i j h
    cases i <;> cases j <;> simp [qMap] at h <;> first | rfl | simp [h]

def left : Full k v T := .inr (.inl 0)
def query : Full k v T := .inr (.inl 1)
def spool : Full k v T := .inl (.inl src)
def work : Full k v T := .inl (.inl tmp)
def numerator : Full k v T := .inl (.inl (port num))
def denominator : Full k v T := .inl (.inl (port den))
def top : Scale.Port := .inl (.inl 4)
def bottom : Scale.Port := .inl (.inl 5)
def result : Scale.Port := .inl (.inr .left)
def output : Full k v T := .inr (.inr result)

def sMap (i : Scale.Port) : Full k v T :=
  if i = top then numerator else if i = bottom then denominator else .inr (.inr i)

def sPorts : Scale.Port ↪ Full k v T where
  toFun := sMap
  inj' := by
    intro i j h
    unfold sMap at h
    split_ifs at h <;> first | assumption | subst_vars; rfl | cases h <;> rfl

def backing (τ V : RationalWord) (out : Tape) : Mem Scale.Port :=
  Sum.elim (Sum.elim ![Static.signed τ.numerator,PEJ4NativeRoot.pos τ.denominator,
    Static.signed V.numerator,PEJ4NativeRoot.pos V.denominator,[],[]]
    (fun i => if i = .left then out else [])) (fun _ => [])

def packed (q : Fin k → RationalWord) (l tail : Tape) (s : Mem Scale.Port) :
    Mem (Full k v T) := state (fun _ => []) l (StoredFrames.storage q ++ tail) s

def opened (q : Fin k → RationalWord) (l tail : Tape) (s : Mem Scale.Port) :
    Mem (Full k v T) := state (emptyZ q []) l tail s

def live (q : Fin k → RationalWord) (z : RationalWord) (cells l tail : Tape)
    (s : Mem Scale.Port) : Mem (Full k v T) := state (blank q z cells) l tail s

variable [DecidableEq T]

omit [DecidableEq T] in
theorem mapped {A D : Type} [DecidableEq A] [DecidableEq D]
    {cmd : Cmd A} {u w : Mem A} {t : ℕ} (run : Exec cmd u w t)
    (p : A ↪ D) (m n : Mem D)
    (initial : ∀ i, m (p i) = u i) (final : ∀ i, n (p i) = w i)
    (apart : ∀ i, (∀ j, p j ≠ i) → n i = m i) :
    Exec (cmd.rename p) m n t := by
  have h : overlay p m u = m := by rw [← show m ∘ p = u from funext initial,overlay_self]
  have g : overlay p m w = n := by
    funext i
    by_cases ex : ∃ j, p j = i
    · obtain ⟨j,rfl⟩ := ex
      exact (overlay_at p m w j).trans (final j).symm
    · have away : ∀ j, p j ≠ i := fun j e => ex ⟨j,e⟩
      exact (overlay_away p m w away).trans (apart i away).symm
  simpa only [h,g] using run.rename p m

omit [DecidableEq T] in
theorem outside (q : Fin k → RationalWord) (l tail : Tape) (s : Mem Scale.Port)
    (i : Full k v T) (away : ∀ j, qPorts j ≠ i) :
    opened q l tail s i = packed q l tail s i := by
  rcases i with ((i|_)|(_|_))
  · cases i with
    | port p =>
      cases p with
      | qNum j => exact (away (.num j) rfl).elim
      | qDen j => exact (away (.den j) rfl).elim
      | _ => rfl
    | _ => rfl
  · rfl
  · rename_i i
    fin_cases i
    · rfl
    · exact (away .right rfl).elim
    · rfl
  · rfl

theorem open_exec (q : Fin k → RationalWord) (l tail : Tape) (s : Mem Scale.Port) :
    Exec ((Scatter.ingest k).rename qPorts) (packed (v := v) (T := T) q l tail s)
      (opened q l tail s) (Scatter.cost q) :=
  mapped (Scatter.ingest_exec q l tail) qPorts _ _ (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (outside q l tail s)

theorem close_exec (q : Fin k → RationalWord) (l tail : Tape) (s : Mem Scale.Port) :
    Exec ((Repack.pack k).rename qPorts) (opened (v := v) (T := T) q l tail s)
      (packed q l tail s) (Scatter.cost q) :=
  mapped (Repack.pack_exec q l tail) qPorts _ _ (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (fun i away => (outside q l tail s i away).symm)

end Bus

namespace Bus

open Cache Dot Dot.Lane Cache.Key
open LayerOutputResidual (Fits)
variable {k v : ℕ} {T : Type}
set_option synthInstance.maxSize 1024
variable [DecidableEq T]

local infixr:55 " ⋄ " => Cmd.seq

def zero : Cmd (Full k v T) :=
  Active.literal numerator (Static.signed (fractionOf 0).numerator) ⋄
  Active.literal denominator (PEJ4NativeRoot.pos (fractionOf 0).denominator)

theorem zero_exec (q : Fin k → RationalWord) (l tail : Tape) (s : Mem Scale.Port) :
    Exec zero (opened (v := v) (T := T) q l tail s)
      (live q (fractionOf 0) [] l tail s) 7 := by
  let m : Mem (Full k v T) := opened q l tail s
  let a := Static.signed (fractionOf 0).numerator
  let b := PEJ4NativeRoot.pos (fractionOf 0).denominator
  have e : update (update m numerator a) denominator b =
      live q (fractionOf 0) [] l tail s := by
    funext i
    rcases i with ((i|_)|_)
    · cases i with
      | port p => cases p <;> rfl
      | _ => rfl
    · rfl
    · rfl
  have x := Active.literal_exec numerator a m
  have y := Active.literal_exec denominator b (update m numerator a)
  rw [show m numerator = [] from rfl,List.append_nil] at x
  rw [show update m numerator a denominator = [] from rfl,List.append_nil,e] at y
  exact x.seq y

theorem clone_exec (q : Fin k → RationalWord) (z : RationalWord)
    (cells tail : Tape) (s : Mem Scale.Port) :
    Exec (Clone.cloneStack left work spool)
      (live (v := v) (T := T) q z [] cells.reverse tail s)
      (live q z cells cells.reverse tail s) (12*cells.length+2) := by
  let m : Mem (Full k v T) := live q z [] cells.reverse tail s
  have e : update m spool cells = live q z cells cells.reverse tail s := by
    funext i
    rcases i with ((i|_)|_)
    · cases i with
      | port p => cases p <;> rfl
      | _ => rfl
    · rfl
    · rfl
  rw [← e]
  exact Clone.cloneStack_exec (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h) cells m rfl rfl rfl

theorem loop_exec {q : Fin k → RationalWord} {z y : RationalWord} {cells : Tape}
    {cmd : Cmd (Slots k v T)} {t : ℕ}
    (run : Exec cmd (front (blank q z cells)) (front (blank q y [])) t)
    (l tail : Tape) (s : Mem Scale.Port) :
    Exec (cmd.rename Function.Embedding.inl) (live q z cells l tail s)
      (live q y [] l tail s) t := by
  apply mapped run _ _ _ (fun _ => rfl) (fun _ => rfl)
  rintro (i|i) h
  · exact (h i rfl).elim
  · rfl

omit [DecidableEq T] in
theorem scale_read (q : Fin k → RationalWord) (D τ V : RationalWord) (l tail : Tape) :
    ∀ i, live (v := v) (T := T) q D [] l tail (backing τ V []) (sPorts i) =
      Scale.start τ V D i := by
  rintro ((i|j)|p)
  · fin_cases i <;> rfl
  · change (if j = PEJ4NativeRoot.Bisection.Reg.left then ([] : Tape) else []) = []
    exact ite_self ..
  · rfl

theorem scale_exec {τ V D w : RationalWord} {t : ℕ}
    (run : Exec (Scale.code k) (Scale.start τ V D) (Scale.finish τ V D w) t)
    (q : Fin k → RationalWord) (l tail : Tape) :
    Exec ((Scale.code k).rename sPorts)
      (live (v := v) (T := T) q D [] l tail (backing τ V []))
      (live q D [] l tail (backing τ V (Active.word w))) t := by
  let m : Mem (Full k v T) := live q D [] l tail (backing τ V [])
  have e : live q D [] l tail (backing τ V (Active.word w)) = update m output (Active.word w) := by
    funext i
    rcases i with _|(_|((_|j)|_))
    · rfl
    · rfl
    · rfl
    · by_cases hj : j = .left
      · subst j; rfl
      · rw [Function.update_of_ne (by simpa [output,result] using hj)]
        simp [m,live,state,backing,hj]
    · rfl
  rw [e]
  apply mapped run _ _ _ (scale_read q D τ V l tail)
  · intro i
    by_cases hi : i = result
    · subst i
      change update m output (Active.word w) output = _
      rw [Function.update_self]
      exact (Scale.returned τ V D w).1.symm
    · have ne : sPorts i ≠ (output : Full k v T) := fun h => hi (sPorts.injective
        (show sPorts i = (sPorts result : Full k v T) from h))
      rw [Function.update_of_ne ne,(Scale.returned τ V D w).2 i hi]
      exact scale_read q D τ V l tail i
  · intro i h
    exact Function.update_of_ne (Ne.symm (h result)) _ _

def clear : Cmd (Full k v T) := Static.erase numerator ⋄ Static.erase denominator

theorem clear_exec (q : Fin k → RationalWord) (D : RationalWord) (l tail : Tape)
    (s : Mem Scale.Port) (M : ℕ) (hd : Fits D M) :
    ∃ t ≤ 4*M+10, Exec clear (live (v := v) (T := T) q D [] l tail s)
      (opened q l tail s) t := by
  let m : Mem (Full k v T) := live q D [] l tail s
  have e : update (update m numerator []) denominator [] = opened q l tail s := by
    funext i
    rcases i with ((i|_)|_)
    · cases i with
      | port p => cases p <;> rfl
      | _ => rfl
    · rfl
    · rfl
  have run := (Static.erase_exec m numerator).seq (Static.erase_exec _ denominator)
  rw [e] at run
  refine ⟨_,?_,run⟩
  change 2*(Static.signed D.numerator).length+1+
    (2*(Static.signed (false,D.denominator)).length+1) ≤ _
  simp only [Static.signed,field,List.length_append,List.length_cons,List.length_map,List.length_nil]
  obtain ⟨_,_⟩ := hd
  omega

end Bus

namespace Cache

variable {k v : ℕ}

theorem cache_length (rs : List (CacheRow k v)) (M : ℕ)
    (h : ∀ r ∈ rs, FitsRow r M) :
    (wire (cacheCells rs)).length ≤ rs.length*((k+v+1)*(M+2)) := by
  induction rs with
  | nil => simp [cacheCells,wire]
  | cons r rs ih =>
    obtain ⟨birth,keys,vals⟩ := h r (by simp)
    have blockBound (is : List (Key k v)) (mem : ∀ i ∈ is, i ∈ order k v) :
        (block (payload r) is).length ≤ is.length*(M+2) := by
      induction is with
      | nil => simp [block]
      | cons i is sub =>
        have hi := mem i (by simp)
        have head : (payload r i).length ≤ M+1 := by
          simp [order] at hi
          rcases hi with ⟨j,rfl⟩|⟨j,rfl⟩
          · exact Nat.succ_le_succ (keys j)
          · exact Nat.succ_le_succ (vals j)
        have rest := sub (fun j hj => mem j (by simp [hj]))
        change (field (payload r i) ++ block (payload r) is).length ≤ _
        simp only [List.length_append,field,List.length_map,List.length_cons,List.length_nil,
          Nat.succ_mul]
        omega
    have b := blockBound (order k v) (fun _ hi => hi)
    rw [show (order k v).length = k+v by simp [order]] at b
    have prev := ih (fun j hj => h j (by simp [hj]))
    rw [show wire (cacheCells (r::rs)) = wire (encodeRecord r) ++ wire (cacheCells rs)
      from List.map_append,body_wire]
    simp only [List.length_append,field,List.length_map,List.length_replicate,List.length_cons,
      List.length_nil,Nat.succ_mul]
    rw [Nat.succ_mul (k+v)] at prev
    omega

end Cache

deriving instance Fintype for Dot.Lane
deriving instance Fintype for Cache.Key

namespace Bus

open Cache Dot
open GeometricClock (bits localWork)
open LayerOutputResidual (Fits)
open PEJ5FramedRowAndCache (fractionOf_positive fractionOf_value)
open PEJ3WeightEncode (encode)

variable {k v : ℕ} {T : Type}
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def queryWords (p : HeadPrepared k v) (i : Fin k) := fractionOf (p.query i)

def frame (p : HeadPrepared k v) (tail : Tape) (τ V : RationalWord) (out : Tape) :
    Mem (Full k v T) :=
  packed (queryWords p) (wire p.appended.appended.tape.left) tail (backing τ V out)

theorem frame_ports (p : HeadPrepared k v) (tail : Tape) (τ V w : RationalWord) :
    let m : Mem (Full k v T) := frame p tail τ V []
    let n : Mem (Full k v T) := frame p tail τ V (Active.word w)
    m left = wire p.appended.appended.tape.left ∧
    m query = StoredFrames.storage (fun i => fractionOf (p.query i)) ++ tail ∧
    m output = [] ∧ n output = wire (encodeRational w) ∧
    ∀ i, i ≠ output → n i = m i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rintro (_|(_|((_|j)|_))) h
  · rfl
  · rfl
  · rfl
  · have hj : j ≠ .left := by rintro rfl; exact h rfl
    simp [frame,packed,state,backing,hj]
  · rfl

local infixr:55 " ⋄ " => Cmd.seq

def program (core : Cmd (Slots k v T)) (dst : Bool ↪ T) : Cmd (Full k v T) :=
  (Scatter.ingest k).rename qPorts ⋄ zero ⋄ Clone.cloneStack left work spool ⋄
    (loop core dst).rename Function.Embedding.inl ⋄ (Scale.code k).rename sPorts ⋄
    clear ⋄ (Repack.pack k).rename qPorts

theorem overhead (k v M n J : ℕ) (hj : n+1 ≤ J) :
    2*(k*(16*M+24)+1)+7+(12*((n+1)*((k+v+1)*(M+2)))+2)+(4*M+10) ≤
      (k+v+20)*100*(J+1)*(M+2) := by
  apply le_trans (b := (k+v+20)*100*((n+1)+1)*(M+2))
  · ring_nf
    omega
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hj 1))

end Bus

namespace Bus

open Cache Dot
open GeometricClock (bits localWork)
open LayerOutputResidual (Fits)
open PEJ5FramedRowAndCache (fractionOf_positive fractionOf_value)
open PEJ3WeightEncode (encode)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- One table and one coefficient for all clocks and all inclusive histories.
The tape at the right of endRows is never used as a reserve. -/
theorem program_exec (k v c : ℕ) (hk : 0 < k) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (cmd : Cmd (Full k v T)) (K : ℕ),
    ∀ {n : ℕ} (p : HeadPrepared k v)
      (rows : Fin (n+1) → CacheRow k v) (birth : Fin (n+1) → ℕ)
      (stored : Fin (n+1) → I10.KV k v) (tail : List PEJ3ScoreTape.Cell),
      (∀ i, PEJ3CacheBirthWrite.Represents (rows i) (birth i) (stored i)) →
      p.appended.appended.tape = ⟨(cacheCells (List.ofFn rows)).reverse,.endRows::tail⟩ →
      ∀ (suffix : Tape) (τ V : RationalWord), 0 < τ.getValue →
      0 < value τ.denominator → 0 < value V.denominator →
      ∀ B J Q : ℕ, n+1 ≤ J → B ≤ c*bits J Q →
      Fits τ B → Fits V B → (∀ i, Fits (queryWords p i) B) → (∀ i, FitsRow (rows i) B) →
      ∃ s t, scaleFromCache n v τ.getValue V.getValue p.query p.appended.appended.tape = some s ∧
        s.cacheAfter = p.appended.appended.tape ∧ t ≤ K*localWork J Q ∧
        Exec cmd (frame p suffix τ V []) (frame p suffix τ V (Active.word (fractionOf s.scale))) t := by
  obtain ⟨T,iT,dec,dst,core,C,fold⟩ := fold_program k v
  obtain ⟨K,clock⟩ := cache_clock k v C (factor k c)
  let H := 44000*((encode k).length+Nat.clog 2 k+5*factor k c+8)^3
  refine ⟨T,iT,dec,program core dst,K+H,?_⟩
  intro n p rows birth stored tail rep parked suffix τ V ht pt pv B J Q hj hb ht' hv hq hw
  let rs := List.ofFn rows
  let q := queryWords p
  let D := total q rs
  let M := B+(1+(n+1)*increment k B)
  let cells := wire (cacheCells rs)
  let l := cells.reverse
  have leftEq : wire p.appended.appended.tape.left = l := by
    rw [parked]
    exact List.map_reverse
  have len : rs.length = n+1 := List.length_ofFn
  have bm : B ≤ M := Nat.le_add_right ..
  have row : ∀ r ∈ rs, FitsRow r B := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hw i
  have hd : Fits D M := by
    have h := total_width q rs B hq (fun r hr => ⟨(row r hr).2.1,(row r hr).1⟩)
    rw [len] at h
    exact ⟨h.1.trans (Nat.le_add_left ..),h.2.trans (Nat.le_add_left ..)⟩
  have size := cache_length rs M (by
    intro r hr
    obtain ⟨b,keys,vals⟩ := row r hr
    exact ⟨b.trans bm,fun i => (keys i).trans bm,fun j => (vals j).trans bm⟩)
  rw [len] at size
  have costQ := Scatter.cost_bound q M (fun i =>
    ⟨(hq i).1.trans bm,(hq i).2.trans bm⟩)
  obtain ⟨t,htime,scan⟩ := fold q rs (fractionOf 0) B 1 M hq row
    (by unfold Fits; decide) bm (by rw [len]; exact Nat.le_add_left ..)
  rw [len] at htime
  obtain ⟨s,u,ret,same,hu,scale⟩ := total_to_scale hk p q (fun i => fractionOf_positive _)
    (fun i => fractionOf_value _) rows birth stored tail rep parked τ V ht pt pv
    B J Q c hj hb ht' hv hq (fun i => ⟨(hw i).2.1,(hw i).1⟩)
  change u ≤ H*localWork J Q at hu
  let a := backing τ V []
  let b := backing τ V (Active.word (fractionOf s.scale))
  obtain ⟨g,hg,clean⟩ := clear_exec (v := v) (T := T) q D l suffix b M hd
  have run := (open_exec (v := v) (T := T) q l suffix a).seq
    ((zero_exec q l suffix a).seq ((clone_exec q (fractionOf 0) cells suffix a).seq
    ((loop_exec scan l suffix a).seq ((scale_exec scale q l suffix).seq
    (clean.seq (close_exec q l suffix b))))))
  refine ⟨s,Scatter.cost q + (7 + (12*cells.length+2 + (t + (u + (g + Scatter.cost q))))),
    ret,same,?_,?_⟩
  · have h := clock M n J Q hj (fits_width k hj hb)
    have overheadBound := overhead k v M n J hj
    change cells.length ≤ _ at size
    rw [add_mul]
    omega
  · unfold frame
    rw [leftEq]
    exact run

end Bus

open GeometricClock (bits localWork)
open Schedule145
open FixedWindow (HeadIndex)
open LayerOutputResidual (Fits)
open Bus (Full frame queryWords)
open Cache (FitsRow)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- A table fixed before the caller and before the input. The right
stack is on Bank.cache. The matching left stack, query and scalar
fields are the ports of frame. Only the initially empty output changes. -/
theorem scaleFromCache_runs (k v c : ℕ) (hk : 0 < k) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (cmd : Cmd (Full k v T)) (K : ℕ),
    ∀ {d L : ℕ} {net : Fin L → I4.LayerWeights d} {I W R Y C : Type}
      [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
      [Fintype R] [Fintype Y] [Fintype C]
      (cfg : Recognizer net) (entry : R) (resume : Option (Fin L) → Y)
      (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
      (pos : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage L (R ⊕ Y))) (Driver.CellStore C))
      (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage L (R ⊕ Y))) (Driver.CellStore C))
      (ports : Full k v T ↪ W) (tags : Fin cmd.span ↪ Y)
      (ret : Driver.Addr (Driver.Loop (Plan.Stage L (R ⊕ Y)))),
      (∀ j, layer (tags j) = Native.instructions ports cmd tags ret j) →
    ∀ {n : ℕ} (p : HeadPrepared k v)
      (rows : Fin (n+1) → CacheRow k v) (birth : Fin (n+1) → ℕ)
      (stored : Fin (n+1) → I10.KV k v) (tail : List PEJ3ScoreTape.Cell),
      (∀ i, PEJ3CacheBirthWrite.Represents (rows i) (birth i) (stored i)) →
      p.appended.appended.tape = ⟨(cacheCells (List.ofFn rows)).reverse,.endRows::tail⟩ →
      ∀ (suffix : Tape) (τ V : RationalWord), 0 < τ.getValue →
      0 < value τ.denominator → 0 < value V.denominator →
      ∀ B J Q : ℕ, n+1 ≤ J → B ≤ c*bits J Q →
      Fits τ B → Fits V B → (∀ i, Fits (queryWords p i) B) → (∀ i, FitsRow (rows i) B) →
      ∀ (ambient : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C) (head : HeadIndex net),
      ambient (.inr (Bank.cache head)) = wire p.appended.appended.tape.right →
      ∃ s t, scaleFromCache n v τ.getValue V.getValue p.query p.appended.appended.tape = some s ∧
        s.cacheAfter = p.appended.appended.tape ∧ t ≤ K*localWork J Q ∧
        overlay (Native.ports ports) ambient (frame p suffix τ V (Active.word (fractionOf s.scale)))
          (.inr (Bank.cache head)) = wire s.cacheAfter.right ∧
        Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
          (Cmd.atPC (A := Bank.Aux net I W) (Native.ports ports) ambient saved
            (Bank.layer (D := L) (R := R) (tags ⟨0,cmd.span_pos⟩)) (frame p suffix τ V []))
          (Cmd.atPC (A := Bank.Aux net I W) (Native.ports ports) ambient saved ret
            (frame p suffix τ V (Active.word (fractionOf s.scale)))) t := by
  obtain ⟨T,iT,de,cmd,K,run⟩ := Bus.program_exec k v c hk
  refine ⟨T,iT,de,cmd,K,?_⟩
  intro d L net I W R Y C _ _ _ _ _ _ _ cfg entry resume init test pos layer ports tags
    ret installed n p rows birth stored tail rep parked suffix τ V ht pt pv B J Q hj hb
    ht' hv hq hw ambient saved head right
  obtain ⟨s,t,h,e,b,r⟩ := run p rows birth stored tail rep parked suffix τ V ht pt pv
    B J Q hj hb ht' hv hq hw
  refine ⟨s,t,h,e,b,?_,Native.installed_runs cfg entry resume init test pos layer
    ports cmd tags ret installed ambient saved r⟩
  rw [Native.cache_preserved,e,right]

end CoconutDecember.PEJ5NativeScale
