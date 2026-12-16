module

public import BitTapeChronoStrict

@[expose] public section

/-! Consume one tally mark per reply. The tally is at least the reply
count. A leftover mark invalidates the batch and clears all replies. -/
namespace BitTape.Chrono.Finish
open Strict (tally)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
abbrev L := List Cell

inductive Stack where
  | count | rows | tmp | flag
  deriving DecidableEq
instance : Fintype Stack := ⟨{.count,.rows,.tmp,.flag},by intro i;cases i <;> simp⟩

def bank {α : Type} (c x t f : α) : Stack → α
  | .count => c
  | .rows => x
  | .tmp => t
  | .flag => f

def setup (c x f : L) : Store Stack Cell := bank c x [] f
inductive PC where
  | scan | test | clear | discard | restore | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.scan,.test,.clear,.discard,.restore,.done},by intro i;cases i <;> simp⟩

def idle : Stack → Cmd Cell := fun _=>.stay

def rule : Rule Stack Cell PC
  | .scan,h =>
    match h .rows with
    | some .mark => (.scan,bank .pop .pop (.push .mark) .stay)
    | some d => (.scan,bank .stay .pop (.push d) .stay)
    | none => (.test,idle)
  | .test,h =>
    match h .count with
    | none => (.restore,bank .stay .stay .stay (.push .mark))
    | some _ => (.clear,idle)
  | .clear,h =>
    match h .count with
    | some _ => (.clear,bank .pop .stay .stay .stay)
    | none => (.discard,idle)
  | .discard,h =>
    match h .tmp with
    | some _ => (.discard,bank .stay .stay .pop .stay)
    | none => (.done,idle)
  | .restore,h =>
    match h .tmp with
    | some d => (.restore,bank .stay (.push d) .pop .stay)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem read (u x c t : L) (safe : Cell.mark ∉ u) :
    Runs rule .scan (bank c (u++x) t []) .scan (bank c x (u.reverse++t) []) u.length := by
  induction u generalizing t with
  | nil => exact .refl _ _
  | cons d u ih =>
    have nd : d ≠ Cell.mark := fun h=>safe (List.mem_cons.mpr (.inl h.symm))
    have h : Runs rule .scan (bank c (d::(u++x)) t []) .scan (bank c (u++x) (d::t) []) 1 := by
      cases d <;> first | contradiction | exact .one rfl (by intro i; cases i <;> rfl)
    simp only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    exact (h.trans (ih (d::t) (fun m=>safe (List.mem_cons_of_mem _ m)))).mono (by omega)

theorem one (w : ℕ) (v : Row) (x c t : L) :
    Runs rule .scan (bank (.mark::c) (ready w v++x) t []) .scan
      (bank c x ((ready w v).reverse++t) []) (ready w v).length := by
  obtain ⟨i,z⟩ := v
  let b := Merge.body i w z
  have safe : Cell.mark ∉ b := by simp [b,Merge.body,Merge.key,bits,Merge.tailBits]
  have h : Runs rule .scan (bank (.mark::c) (.mark::(b++x)) t [])
      .scan (bank c (b++x) (.mark::t) []) 1 :=
    .one rfl (by intro a;cases a <;> rfl)
  rw [show ready w (i,z)=.mark::b from rfl,List.reverse_cons,List.append_assoc,List.length_cons]
  exact (h.trans (read b x c (.mark::t) safe)).mono (by omega)

theorem scan (w : ℕ) (vs : List Row) (t : L) {n : ℕ} (le : vs.length≤n) :
    Runs rule .scan (bank (tally n) (output w vs) t []) .test
      (bank (tally (n-vs.length)) [] ((output w vs).reverse++t) [])
      ((output w vs).length+1) := by
  induction vs generalizing t n with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons v vs ih =>
    cases n with
    | zero => simp at le
    | succ n =>
      have h := one w v (output w vs) (tally n) t
      have g := ih ((ready w v).reverse++t) (n:=n) (by simpa using le)
      rw [show output w (v::vs)=ready w v++output w vs from rfl,List.reverse_append,
        List.append_assoc,List.length_cons,Nat.succ_sub_succ_eq_sub,List.length_append]
      exact (h.trans g).mono (by omega)

theorem clear (c t : L) :
    Runs rule .clear (bank c [] t []) .discard (bank [] [] t []) (c.length+1) := by
  induction c with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons d c ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans ih).mono (by omega)

theorem discard (t : L) :
    Runs rule .discard (bank [] [] t []) .done (setup [] [] []) (t.length+1) := by
  induction t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons d t ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans ih).mono (by omega)

theorem restore (x t : L) :
    Runs rule .restore (bank [] x t [.mark]) .done (setup [] (t.reverse++x) [.mark]) (t.length+1) := by
  induction t generalizing x with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons d t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (d::x))).mono (by omega)

def result (w n : ℕ) (vs : List Row) : Store Stack Cell :=
  if vs.length=n then setup [] (output w vs) [.mark] else setup [] [] []

theorem run (w : ℕ) (vs : List Row) {n : ℕ} (le : vs.length≤n) :
    Runs rule .scan (setup (tally n) (output w vs) []) .done (result w n vs)
      (2*(output w vs).length+n+4) := by
  have h := scan w vs [] le
  rw [List.append_nil] at h
  by_cases eq : vs.length=n
  · rw [result,ite_eq_left eq]
    rw [show n-vs.length=0 by omega] at h
    have a : Runs rule .test (bank [] [] (output w vs).reverse [])
        .restore (bank [] [] (output w vs).reverse [.mark]) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have g := restore [] (output w vs).reverse
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
    exact ((h.trans a).trans g).mono (by omega)
  · rw [result,ite_eq_right eq]
    let t := (output w vs).reverse
    have a : Runs rule .test (bank (tally (n-vs.length)) [] t [])
        .clear (bank (tally (n-vs.length)) [] t []) 1 := by
      cases d : n-vs.length with
      | zero => omega
      | succ => exact .one rfl (by intro i;cases i <;> rfl)
    exact ((((h.trans a).trans (clear _ _)).trans (discard t))).mono (by simp [tally,t];omega)

end BitTape.Chrono.Finish
#print axioms BitTape.Chrono.Finish.run
