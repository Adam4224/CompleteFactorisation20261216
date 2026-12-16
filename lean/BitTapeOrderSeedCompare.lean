module

public import BitTapeOrderSeedBank

@[expose] public section

/-! Exact equality check for two coefficient words. The two comparison
copies are consumed. A mismatch clears the candidate root as well. -/
namespace BitTape.Order.Seed
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call init_exec mul_exec minus_exec plus_exec)
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

namespace Compare
open BitTape.Order.Add (bank)
open BitTape.Order.Stream (term_eq)

theorem split_digits (a b : List Bool) (p q : L)
    (h : bits a ++ .last :: p = bits b ++ .last :: q) : a=b ∧ p=q := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons x xs => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      have e : Cell.bit x = Cell.bit y ∧ bits xs ++ .last :: p = bits ys ++ .last :: q :=
        List.cons.inj h
      have g := ih ys e.2
      exact ⟨congr (congrArg List.cons (Cell.bit.inj e.1)) g.1,g.2⟩

theorem digits_inj {x y : ℤ} (e : Stream.digits x=Stream.digits y) : x=y := by
  have h := List.cons.inj e
  have a := congrArg BitXHeap.value h.2
  rw [BitXHeap.value_encode (Nat.lt_size_self _),BitXHeap.value_encode (Nat.lt_size_self _)] at a
  calc x = Add.ofMag (Rect.Signed.sign x) x.natAbs := (Add.mag_signed x).symm
       _ = Add.ofMag (Rect.Signed.sign y) y.natAbs := by rw [h.1,a]
       _ = y := Add.mag_signed y

theorem word_inj : Function.Injective word := by
  intro p q h
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons y q => exact (Stream.word_ne y q h.symm).elim
  | cons x p ih =>
    cases q with
    | nil => exact (Stream.word_ne x p h).elim
    | cons y q =>
      simp only [Stream.word_cons,record,term_eq,List.append_assoc,List.singleton_append] at h
      have g := split_digits _ _ _ _ h
      rw [digits_inj g.1,ih g.2]

inductive PC where
  | test | dropX | dropY | dropZ | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.test,.dropX,.dropY,.dropZ,.done},by intro i; cases i <;> simp⟩

def cmd (x y z : Cmd Cell) : Add.Port → Cmd Cell
  | .x => x
  | .y => y
  | .out => z

def rule : Rule Add.Port Cell PC
  | .test,v => match v .y,v .out with
    | some a,some b =>
      if a=b then (.test,cmd .stay .pop .pop) else (.dropX,fun _ => .stay)
    | none,none => (.done,fun _ => .stay)
    | _,_ => (.dropX,fun _ => .stay)
  | .dropX,v =>
    if (v .x).isSome then (.dropX,cmd .pop .stay .stay) else (.dropY,fun _ => .stay)
  | .dropY,v =>
    if (v .y).isSome then (.dropY,cmd .stay .pop .stay) else (.dropZ,fun _ => .stay)
  | .dropZ,v =>
    if (v .out).isSome then (.dropZ,cmd .stay .stay .pop) else (.done,fun _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stop : Stopped rule .done := fun _ => rfl

theorem dropZ (z : L) :
    Runs rule .dropZ (bank [] [] z) .done (bank [] [] []) (z.length+1) := by
  induction z with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c z ih =>
    have s : Runs rule .dropZ (bank [] [] (c::z)) .dropZ (bank [] [] z) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    exact (s.trans ih).mono (by simp; omega)

theorem dropY (y z : L) :
    Runs rule .dropY (bank [] y z) .done (bank [] [] []) (y.length+z.length+2) := by
  induction y with
  | nil =>
    have s : Runs rule .dropY (bank [] [] z) .dropZ (bank [] [] z) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    exact (s.trans (dropZ z)).mono (by omega)
  | cons c y ih =>
    have s : Runs rule .dropY (bank [] (c::y) z) .dropY (bank [] y z) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    exact (s.trans ih).mono (by simp; omega)

theorem dropX (x y z : L) :
    Runs rule .dropX (bank x y z) .done (bank [] [] []) (x.length+y.length+z.length+3) := by
  induction x with
  | nil =>
    have s : Runs rule .dropX (bank [] y z) .dropY (bank [] y z) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    exact (s.trans (dropY y z)).mono (by omega)
  | cons c x ih =>
    have s : Runs rule .dropX (bank (c::x) y z) .dropX (bank x y z) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    exact (s.trans ih).mono (by simp; omega)

theorem scan (x y z : L) :
    Runs rule .test (bank x y z) .done (bank (if y=z then x else []) [] [])
      (x.length+y.length+z.length+4) := by
  induction y generalizing z with
  | nil =>
    cases z with
    | nil =>
      rw [ite_eq_left rfl]
      have step : Runs rule .test (bank x [] []) .done (bank x [] []) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      exact step.mono (by omega)
    | cons b z =>
      rw [ite_eq_right (by nofun)]
      have step : Runs rule .test (bank x [] (b::z)) .dropX (bank x [] (b::z)) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      exact (step.trans (dropX _ _ _)).mono (by omega)
  | cons a y ih =>
    cases z with
    | nil =>
      rw [ite_eq_right (by nofun)]
      have step : Runs rule .test (bank x (a::y) []) .dropX (bank x (a::y) []) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      exact (step.trans (dropX _ _ _)).mono (by omega)
    | cons b z =>
      by_cases h : a=b
      · subst b
        have step : Runs rule .test (bank x (a::y) (a::z)) .test (bank x y z) 1 := by
          apply Runs.one
          · simp [rule,bank,peek]
          · intro i; cases i <;> simp [rule,bank,peek,cmd,Cmd.act]
        simp only [List.cons.injEq,true_and,List.length_cons]
        exact (step.trans (ih z)).mono (by omega)
      · have step : Runs rule .test (bank x (a::y) (b::z)) .dropX (bank x (a::y) (b::z)) 1 := by
          apply Runs.one
          · simp [rule,bank,peek,h]
          · intro i; simp [rule,bank,peek,Cmd.act,h]
        rw [ite_eq_right (by simp [h])]
        exact (step.trans (dropX _ _ _)).mono (by omega)

def block := (Sweep.identity Add.Port).call rule .test .done stop

theorem exec (a p q : Word) : block.Exec (bank (word a) (word p) (word q))
    (bank (result (if p=q then some a else none)) [] [])
    ((word a).length+(word p).length+(word q).length+4) := by
  have s := scan (word a) (word p) (word q)
  have e : (if word p=word q then word a else []) = result (if p=q then some a else none) := by
    by_cases h : p=q
    · simp [h,result]
    · simp [h,result,mt (@word_inj p q) h]
  rw [e] at s
  exact (Sweep.identity Add.Port).invoke stop s (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)

end Compare
end BitTape.Order.Seed
#print axioms BitTape.Order.Seed.Compare.exec
