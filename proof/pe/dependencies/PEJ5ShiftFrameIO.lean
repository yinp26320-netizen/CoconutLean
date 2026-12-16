import PEJ5NativeLayerTail

/-!
# Native two-frame adapter for a fixed panel
The two source stacks have independent, opaque suffixes. Only the input frames
are consumed. Sign cells, zero-extensions and delimiters are moved literally.
The result stack starts empty and receives one frame, including its end marker.
-/

namespace CoconutDecember.PEJ5ShiftFrameIO.Pack

open PEJ5NativeLayerTail PEJ5WindowMachineTime StoredFrames
open PEJ3CacheRoundCodes (RationalWord)
open LayerOutputResidual (Fits)
open Function (update)

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable {d : ℕ} {K : Type}

open Scatter
open Read (flip flip_exec)

/-- Process the fields from right to left so the next reader sees the
numerator sign of coordinate zero first, or just the row end in dimension zero. -/
def gather (a b : K) : List K → Cmd K
  | [] => .push a none
  | k :: ks => .seq (gather a b ks) (splitField k b a)

def purge : List K → Cmd K
  | [] => .skip
  | k :: ks => .seq (Static.erase k) (purge ks)

section
variable [DecidableEq K]

/-- The same two flips as a split, with an arbitrary destination suffix. -/
theorem prepend_exec (a b o : K) (ab : a ≠ b) (ao : a ≠ o) (bo : b ≠ o)
    (xs : List Bool) (m : Mem K) (ha : m a = field xs) (hb : m b = []) :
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
    · subst k; simp [y,z,n,ao.symm,bo.symm,field]
    by_cases g : k = b
    · subst k; simp [bo,ab.symm,hb]
    by_cases u : k = a
    · subst k; simp [y,z,n,ao,ab]
    simp [y,z,n,h,g,u]
  rw [e,List.length_reverse] at q
  rw [show 8*xs.length+4 = 4*xs.length+1+(1+(1+(4*xs.length+1))) by omega]
  exact q

theorem gather_exec (a b : K) (ab : a ≠ b) (ks : List K) (w : K → List Bool)
    (nd : ks.Nodup) (away : a ∉ ks) (privateB : b ∉ ks)
    (m n : Mem K) (ha : m a = []) (hb : m b = [])
    (filled : ∀ k ∈ ks, m k = field (w k)) (he : n a = stream w ks)
    (clean : ∀ k ∈ ks, n k = [])
    (keep : ∀ k, k ≠ a → k ∉ ks → n k = m k) :
    Exec (gather a b ks) m n (scans w ks) := by
  induction ks generalizing n with
  | nil =>
    have eq : update m a (none :: m a) = n := by
      funext k
      by_cases h : k = a
      · subst k; simp [ha,he,stream]
      simp [h,keep k h (by simp)]
    rw [← eq]
    exact Exec.push _ _ _
  | cons k ks ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at away privateB
    let z := update (update n a (stream w ks)) k (field (w k))
    have first : Exec (gather a b ks) m z (scans w ks) := by
      refine ih nodup away.2 privateB.2 z (fun j hj => filled j (by simp [hj]))
        (by simp [z,away.1]) ?_ ?_
      · intro j hj
        have ja : j ≠ a := by rintro rfl; exact away.2 hj
        have jk : j ≠ k := by rintro rfl; contradiction
        simp [z,ja,jk,clean j (by simp [hj])]
      · intro j ja nj
        by_cases e : j = k
        · subst j; simp [z,filled k (by simp)]
        simp [z,e,ja,keep j ja (by simp [e,nj])]
    have keepB := keep b ab.symm (by simp [privateB])
    have last := prepend_exec k b a (Ne.symm privateB.1) (Ne.symm away.1) ab.symm (w k) z
      (by simp [z]) (by simp [z,privateB.1,ab.symm,keepB,hb])
    have eq : update (update z k []) a (field (w k) ++ z a) = n := by
      funext j
      by_cases e : j = a
      · subst j; simp [z,away.1,he,stream]
      by_cases g : j = k
      · subst j; simp [e,clean k (by simp)]
      simp [e,g,z]
    rw [eq] at last
    have clock : scans w (k::ks) = scans w ks + (8*(w k).length+4) := by
      simp only [scans,List.map_cons,List.sum_cons]
      omega
    rw [gather,clock]
    exact .seq first last

theorem purge_exec (ks : List K) (w : K → List Bool) (nd : ks.Nodup)
    (m n : Mem K) (filled : ∀ k ∈ ks, m k = field (w k))
    (clean : ∀ k ∈ ks, n k = []) (keep : ∀ k, k ∉ ks → n k = m k) :
    ∃ t ≤ scans w ks, Exec (purge ks) m n t := by
  induction ks generalizing m with
  | nil =>
    have eq : n = m := funext fun k => keep k (by simp)
    rw [eq]
    exact ⟨1,le_rfl,.skip _⟩
  | cons k ks ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have rest : ∃ t ≤ scans w ks, Exec (purge ks) (update m k []) n t := by
      refine ih nodup _ ?_ (fun j hj => clean j (by simp [hj])) ?_
      · intro j hj
        have jk : j ≠ k := by rintro rfl; contradiction
        simp [jk,filled j (by simp [hj])]
      · intro j hj
        by_cases e : j = k
        · subst j; simp [clean k (by simp)]
        simp [e,keep j (by simp [e,hj])]
    obtain ⟨t,ht,h⟩ := rest
    refine ⟨_,?_,.seq (Static.erase_exec m k) h⟩
    rw [filled k (by simp)]
    simp only [field,List.length_append,List.length_map,List.length_cons,List.length_nil,
      scans,List.map_cons,List.sum_cons] at ht ⊢
    omega

end

def idle (d : ℕ) (tail : Tape) : Mem (Key d)
  | .right => tail
  | _ => []

def emit (d : ℕ) : Cmd (Key d) := gather .right .spare (order d)

theorem emit_exec (w : Fin d → RationalWord) :
    Exec (emit d) (loaded w [] []) (source w [] []) (cost w) := by
  refine gather_exec .right .spare (by simp) (order d) (fields w) (order_nodup d)
    (by simp [order,ports]) (by simp [order,ports]) (loaded w [] []) (source w [] []) rfl rfl ?_ ?_ ?_ ?_
  · intro k hk
    cases k <;> simp [order,ports,loaded,fields] at *
  · rw [stream_storage]; simp [source]
  · intro k hk
    cases k <;> simp [order,ports,source] at *
  · intro k h hk
    cases k <;> simp [order,ports,loaded,source] at *

theorem clear_exec (w : Fin d → RationalWord) (tail : Tape) :
    ∃ t ≤ cost w, Exec (purge (order d)) (loaded w [] tail) (idle d tail) t := by
  refine purge_exec (order d) (fields w) (order_nodup d) _ _ ?_ ?_ ?_
  · intro k hk
    cases k <;> simp [order,ports,loaded,fields] at *
  · intro k hk
    cases k <;> simp [order,ports,idle] at *
  · intro k hk
    cases k <;> simp [order,ports,loaded,idle] at *

end CoconutDecember.PEJ5ShiftFrameIO.Pack

namespace CoconutDecember.PEJ5ShiftFrameIO

open PEJ5NativeLayerTail PEJ5WindowMachineTime StoredFrames
open PEJ3CacheRoundCodes (RationalWord)
open LayerOutputResidual (Fits)
open Function (update)

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable {d : ℕ} {K : Type}
variable {f : (Option (Fin d) → RationalWord) → Fin d → RationalWord}
    (P : Static.Panel f)

open private spread from PEJ5NativeLayerTail

/-- Hidden row, singleton offset, panel workspace, and the three additional
stacks of the output serializer. Its field ports are exactly the panel's
destination ports, so no copy of the panel's answer is needed. -/
abbrev Key := Scatter.Key d ⊕ Scatter.Key 1 ⊕ P.T ⊕ Option Bool

def hidden : Key P := .inl .right
def offset : Key P := .inr (.inl .right)
def result : Key P := .inr (.inr (.inr none))

def hPorts : Scatter.Key d ↪ Key P := ⟨Sum.inl,Sum.inl_injective⟩
def oPorts : Scatter.Key 1 ↪ Key P :=
  ⟨fun k => .inr (.inl k),by intro i j h; simpa using h⟩

def panelPorts : ((Option (Fin d) × Bool) ⊕ P.T) ↪ Key P where
  toFun
    | .inl (none,false) => .inr (.inl (.num 0))
    | .inl (none,true) => .inr (.inl (.den 0))
    | .inl (some i,false) => .inl (.num i)
    | .inl (some i,true) => .inl (.den i)
    | .inr k => .inr (.inr (.inl k))
  inj' := by
    rintro (⟨_|i,_|_⟩|k) (⟨_|j,_|_⟩|l) <;> simp

def emitPorts : Scatter.Key d ↪ Key P where
  toFun
    | .num i => .inr (.inr (.inl (P.dst (i,false))))
    | .den i => .inr (.inr (.inl (P.dst (i,true))))
    | .right => result P
    | .spare => .inr (.inr (.inr (some false)))
    | .left => .inr (.inr (.inr (some true)))
  inj' := by
    intro a b
    cases a <;> cases b <;> simp [result]

def join (h : Mem (Scatter.Key d)) (o : Mem (Scatter.Key 1))
    (z : Mem (P.T ⊕ Option Bool)) : Mem (Key P) := Sum.elim h (Sum.elim o z)

def input (x : Fin d → RationalWord) (off : RationalWord) : Option (Fin d) → RationalWord
  | none => off
  | some i => x i

def start (x : Fin d → RationalWord) (off : RationalWord) (tail tail₂ : Tape) : Mem (Key P) :=
  join P (Scatter.source x [] tail) (Scatter.source (fun _ => off) [] tail₂) (fun _ => [])

def finish (y : Fin d → RationalWord) (tail tail₂ : Tape) : Mem (Key P) :=
  join P (Pack.idle d tail) (Pack.idle 1 tail₂)
    (Sum.elim (fun _ => []) (fun j => if j = none then storage y else []))

theorem start_eq (x : Fin d → RationalWord) (off : RationalWord) (tail tail₂ : Tape)
    (k : Key P) :
    start P x off tail tail₂ k =
      if k = hidden P then storage x ++ tail
      else if k = offset P then storage (fun _ : Fin 1 => off) ++ tail₂ else [] := by
  rcases k with (k|k|k) <;> cases k <;>
    simp [start,join,Scatter.source,hidden,offset]

theorem finish_eq (y : Fin d → RationalWord) (tail tail₂ : Tape) (k : Key P) :
    finish P y tail tail₂ k =
      if k = hidden P then tail else if k = offset P then tail₂
      else if k = result P then storage y else [] := by
  rcases k with (k|k|k|k)
  · cases k <;> simp [finish,join,Pack.idle,hidden,offset,result]
  · cases k <;> simp [finish,join,Pack.idle,hidden,offset,result]
  · simp [finish,join,hidden,offset,result]
  · cases k <;> simp [finish,join,hidden,offset,result]

theorem h_exec {c : Cmd (Scatter.Key d)} {m n : Mem (Scatter.Key d)} {t : ℕ}
    (o : Mem (Scatter.Key 1)) (z : Mem (P.T ⊕ Option Bool)) (h : Exec c m n t) :
    Exec (c.rename (hPorts P)) (join P m o z) (join P n o z) t := by
  refine spread _ _ _ h (fun _ => rfl) (fun _ => rfl) ?_
  rintro (k|k) away
  · exact (away k rfl).elim
  · rfl

theorem o_exec {c : Cmd (Scatter.Key 1)} {m n : Mem (Scatter.Key 1)} {t : ℕ}
    (x : Mem (Scatter.Key d)) (z : Mem (P.T ⊕ Option Bool)) (h : Exec c m n t) :
    Exec (c.rename (oPorts P)) (join P x m z) (join P x n z) t := by
  refine spread _ _ _ h (fun _ => rfl) (fun _ => rfl) ?_
  rintro (k|k|k) away
  · rfl
  · exact (away k rfl).elim
  · rfl

noncomputable def answer (y : Fin d → RationalWord) : Mem (P.T ⊕ Option Bool) :=
  Sum.elim (overlay P.dst (fun _ => []) (Static.fields y)) (fun _ => [])

theorem panel_exec (x : Fin d → RationalWord) (off : RationalWord)
    (tail tail₂ : Tape) {t : ℕ}
    (h : Exec P.code (Sum.elim (Static.fields (input x off)) (fun _ => []))
      (Sum.elim (Static.fields (input x off))
        (overlay P.dst (fun _ => []) (Static.fields (f (input x off))))) t) :
    let state := join P (Scatter.loaded x [] tail) (Scatter.loaded (fun _ => off) [] tail₂)
    Exec (P.code.rename (panelPorts P)) (state (fun _ => []))
      (state (answer P (f (input x off)))) t := by
  dsimp only
  refine spread _ _ _ h ?_ ?_ ?_
  · rintro (⟨_|i,_|_⟩|k) <;> rfl
  · rintro (⟨_|i,_|_⟩|k) <;> rfl
  · rintro (k|k|k|k) away
    · rfl
    · rfl
    · exact (away (.inr k) rfl).elim
    · rfl

theorem emit_exec (y : Fin d → RationalWord) (tail tail₂ : Tape) :
    Exec ((Pack.emit d).rename (emitPorts P))
      (join P (Pack.idle d tail) (Pack.idle 1 tail₂) (answer P y))
      (finish P y tail tail₂) (Scatter.cost y) := by
  refine spread _ _ _ (Pack.emit_exec y) ?_ ?_ ?_
  · intro k
    cases k with
    | num i => exact overlay_at P.dst (fun _ => []) (Static.fields y) (i,false)
    | den i => exact overlay_at P.dst (fun _ => []) (Static.fields y) (i,true)
    | _ => rfl
  · intro k
    cases k with
    | right => exact (List.append_nil (storage y)).symm
    | _ => rfl
  · rintro (k|k|k|k) away
    · rfl
    · rfl
    · change overlay P.dst (fun _ => []) (Static.fields y) k = []
      apply overlay_away
      rintro ⟨i,b⟩ eq
      cases b
      · exact away (.num i) (by subst k; rfl)
      · exact away (.den i) (by subst k; rfl)
    · cases k with
      | none => exact (away .right rfl).elim
      | some b => rfl

end CoconutDecember.PEJ5ShiftFrameIO

namespace CoconutDecember.PEJ5ShiftFrameIO

open PEJ5NativeLayerTail PEJ5WindowMachineTime StoredFrames
open PEJ3CacheRoundCodes (RationalWord)
open LayerOutputResidual (Fits)
open Function (update)

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable {d : ℕ} {K : Type}
variable {f : (Option (Fin d) → RationalWord) → Fin d → RationalWord}
    (P : Static.Panel f)

/-- All six blocks use the same finite port set. The panel is invoked once. -/
def code : Cmd (Key P) :=
  .seq ((Scatter.ingest d).rename (hPorts P))
    (.seq ((Scatter.ingest 1).rename (oPorts P))
      (.seq (P.code.rename (panelPorts P))
        (.seq ((Pack.purge (Scatter.order d)).rename (hPorts P))
          (.seq ((Pack.purge (Scatter.order 1)).rename (oPorts P))
            ((Pack.emit d).rename (emitPorts P))))))

def linear (d : ℕ) := 24*d+1

def C := 2*(linear d+linear 1)+P.C+linear d*(P.C+1)

theorem linear_bound (x : Fin d → RationalWord) (B : ℕ) (hx : ∀ i, Fits (x i) B) :
    Scatter.cost x ≤ linear d*(B+1) := by
  refine (Scatter.cost_bound x B hx).trans ?_
  unfold linear
  nlinarith

/-- Input width alone suffices, even if the panel output is wider. The clock
includes both input purges and the complete output write. -/
theorem run (x : Fin d → RationalWord) (off : RationalWord) (tail tail₂ : Tape)
    (B : ℕ) (hx : ∀ i, Fits (x i) B) (ho : Fits off B) :
    (∀ i, Fits (f (input x off) i) (P.C*(B+1))) ∧
    ∃ t ≤ C P * (B+1)^2, Exec (code P) (start P x off tail tail₂)
      (finish P (f (input x off)) tail tail₂) t := by
  let o : Fin 1 → RationalWord := fun _ => off
  let y := f (input x off)
  obtain ⟨fit,t,ht,h⟩ := P.run (input x off) B (by rintro (_|i); exact ho; exact hx i)
  obtain ⟨u,hu,cleanX⟩ := Pack.clear_exec x tail
  obtain ⟨v,hv,cleanO⟩ := Pack.clear_exec o tail₂
  have first := h_exec P (Scatter.source o [] tail₂) (fun _ => [])
    (Scatter.ingest_exec x [] tail)
  have second := o_exec P (Scatter.loaded x [] tail) (fun _ => [])
    (Scatter.ingest_exec o [] tail₂)
  have mid := panel_exec P x off tail tail₂ h
  have clearX := h_exec P (Scatter.loaded o [] tail₂) (answer P y) cleanX
  have clearO := o_exec P (Pack.idle d tail) (answer P y) cleanO
  have last := emit_exec P y tail tail₂
  refine ⟨fit,_,?_,.seq first (.seq second (.seq mid (.seq clearX (.seq clearO last))))⟩
  have sq : B+1 ≤ (B+1)^2 := by nlinarith
  have a := (linear_bound x B hx).trans (Nat.mul_le_mul_left _ sq)
  have b := (linear_bound o B (fun _ => ho)).trans (Nat.mul_le_mul_left _ sq)
  have c : Scatter.cost y ≤ linear d*(P.C+1)*(B+1)^2 := by
    refine (linear_bound y _ fit).trans ?_
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ sq) (by omega)
  unfold C
  rw [add_mul,add_mul,Nat.mul_assoc 2,add_mul]
  omega

/-- Arbitrary injection into the caller's tape family. Off-image tapes are
the same `other` on both sides, without any emptiness requirement. -/
theorem run_at [DecidableEq K] (p : Key P ↪ K) (other : Mem K)
    (x : Fin d → RationalWord) (off : RationalWord) (tail tail₂ : Tape)
    (B : ℕ) (hx : ∀ i, Fits (x i) B) (ho : Fits off B) :
    (∀ i, Fits (f (input x off) i) (P.C*(B+1))) ∧
    ∃ t ≤ C P * (B+1)^2, Exec ((code P).rename p)
      (overlay p other (start P x off tail tail₂))
      (overlay p other (finish P (f (input x off)) tail tail₂)) t := by
  obtain ⟨fit,t,ht,h⟩ := run P x off tail tail₂ B hx ho
  exact ⟨fit,t,ht,h.rename p other⟩

open private spread from PEJ5NativeLayerTail

/-- In-place form. The final memory is just three stack updates to the
actual starting memory, even when the two tails are nonempty. -/
theorem run_on [DecidableEq K] (p : Key P ↪ K) (m : Mem K)
    (x : Fin d → RationalWord) (off : RationalWord) (tail tail₂ : Tape)
    (B : ℕ) (hx : ∀ i, Fits (x i) B) (ho : Fits off B)
    (ready : ∀ k, m (p k) = start P x off tail tail₂ k) :
    (∀ i, Fits (f (input x off) i) (P.C*(B+1))) ∧
    ∃ t ≤ C P * (B+1)^2, Exec ((code P).rename p) m
      (update (update (update m (p (hidden P)) tail) (p (offset P)) tail₂)
        (p (result P)) (storage (f (input x off)))) t := by
  obtain ⟨fit,t,ht,h⟩ := run P x off tail tail₂ B hx ho
  refine ⟨fit,t,ht,?_⟩
  refine spread p _ _ h ready ?_ ?_
  · intro k
    rw [finish_eq]
    by_cases hh : k = hidden P
    · subst k; simp [hidden,result,offset]
    by_cases ho' : k = offset P
    · subst k; simp [hidden,result,offset]
    by_cases hr : k = result P
    · subst k; simp [hidden,result,offset]
    simp [hh,ho',hr,ready,start_eq]
  · intro k away
    simp [(away (hidden P)).symm,(away (offset P)).symm,(away (result P)).symm]

open EntryMachine Schedule145
variable {D : ℕ} {net : Fin D → I4.LayerWeights d} {I : Type}

/-- Route the offset directly from J.11. All other active ports lie in
the work bank. The unused work slot and every KV stack remain external. -/
def ports (slot : I) (place : Key P ↪ K) : Key P ↪ Ports (Bank.Aux net I K) where
  toFun k := if k = offset P then Bank.positions slot else Bank.work (place k)
  inj' := by
    intro a b h
    dsimp only at h
    by_cases ha : a = offset P <;> by_cases hb : b = offset P
    · exact ha.trans hb.symm
    · rw [if_pos ha,if_neg hb] at h; cases h
    · rw [if_neg ha,if_pos hb] at h; cases h
    · rw [if_neg ha,if_neg hb] at h
      exact place.injective (Bank.work.injective h)

@[simp] theorem ports_offset (slot : I) (place : Key P ↪ K) :
    ports (net := net) P slot place (offset P) = Bank.positions slot := by
  rfl

theorem ports_work (slot : I) (place : Key P ↪ K) (k : Key P) (h : k ≠ offset P) :
    ports (net := net) P slot place k = Bank.work (place k) := by
  exact if_neg h

/-- A specialization with the two work stacks and the position stack
explicit. In particular the caller never has to move the offset into work. -/
theorem run_positions [DecidableEq I] [DecidableEq K]
    (slot : I) (place : Key P ↪ K) (m : Mem (Ports (Bank.Aux net I K)))
    (x : Fin d → RationalWord) (off : RationalWord) (tail tail₂ : Tape)
    (B : ℕ) (hx : ∀ i, Fits (x i) B) (ho : Fits off B)
    (ready : ∀ k, m (ports P slot place k) = start P x off tail tail₂ k) :
    (∀ i, Fits (f (input x off) i) (P.C*(B+1))) ∧
    ∃ t ≤ C P * (B+1)^2, Exec ((code P).rename (ports P slot place)) m
      (update (update (update m (Bank.work (place (hidden P))) tail)
        (Bank.positions slot) tail₂) (Bank.work (place (result P)))
        (storage (f (input x off)))) t := by
  have h := run_on P (ports P slot place) m x off tail tail₂ B hx ho ready
  rw [ports_offset,ports_work P slot place (hidden P) (by simp [hidden,offset]),
    ports_work P slot place (result P) (by simp [result,offset])] at h
  exact h

end CoconutDecember.PEJ5ShiftFrameIO
