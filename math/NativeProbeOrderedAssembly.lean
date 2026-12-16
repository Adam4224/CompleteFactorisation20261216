module

public import NativeProbeRejectionTable

@[expose] public section

/-! Astra 6.2. Ordered fail-fast assembly of a finite list of dependent
addresses. This computes the table using only the reached optional
coordinates and agrees exactly with the logical all-coordinate test. -/
namespace NativeProbeOrderedAssembly

open NativeProbeRejectionTable
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000
universe u

def seq : (m : ℕ) → {S : Fin m→Type u} →
    (∀ i, Option (S i)) → Option (∀ i,S i)
  | 0,_,_ => some (fun i=>Fin.elim0 i)
  | m+1,_,draw =>
    match draw 0 with
    | none => none
    | some a =>
      match seq m (fun j=>draw j.succ) with
      | none => none
      | some tail => some (Fin.cases a tail)

theorem seq_law (m : ℕ) {S : Fin m→Type u} (draw : ∀ i, Option (S i)) (out : ∀ i,S i) :
    seq m draw=some out ↔ ∀ i,draw i=some (out i) := by
  induction m with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      unfold seq
      exact congrArg some (funext (fun i=>Fin.elim0 i))
  | succ m ih =>
    constructor
    · intro eq
      unfold seq at eq
      cases hh : draw 0 with
      | none => rw [hh] at eq; cases eq
      | some head =>
        cases ht : seq m (fun j=>draw j.succ) with
        | none => rw [hh,ht] at eq; cases eq
        | some tail =>
          rw [hh,ht] at eq
          have q := Option.some.inj eq
          intro i
          refine Fin.cases ?_ (fun j=>?_) i
          · have h := congrFun q (0:Fin (m+1))
            rw [Fin.cases_zero] at h
            exact h ▸ hh
          · have h := congrFun q j.succ
            rw [Fin.cases_succ] at h
            exact h ▸ (ih _ _).mp ht j
    · intro eq
      unfold seq
      rw [eq 0,(ih (fun j=>draw j.succ) (fun j=>out j.succ)).mpr (fun j=>eq j.succ)]
      apply congrArg some
      funext i
      exact Fin.cases rfl (fun _=>rfl) i

theorem seq_eq (m : ℕ) {S : Fin m→Type u} (draw : ∀ i,Option (S i)) :
    seq m draw=assemble draw := by
  cases hs : seq m draw with
  | some out => exact (assemble_law _ _).mpr ((seq_law m _ _).mp hs) |>.symm
  | none =>
    cases ha : assemble draw with
    | none => rfl
    | some out =>
      have h := (seq_law m _ _).mpr ((assemble_law _ _).mp ha)
      exact False.elim (Option.some_ne_none out (h.symm.trans hs))

def optionSeq (m : ℕ) {S : Option (Fin m)→Type u} (draw : ∀ i,Option (S i)) :
    Option (∀ i,S i) :=
  match draw none with
  | none => none
  | some a =>
    match seq m (fun i=>draw (.some i)) with
    | none => none
    | some tail => some (fun i=>match i with | none=>a | some j=>tail j)

theorem option_law (m : ℕ) {S : Option (Fin m)→Type u} (draw : ∀i,Option (S i)) (out : ∀i,S i) :
    optionSeq m draw=some out ↔ ∀i,draw i=some (out i) := by
  constructor
  · intro eq
    unfold optionSeq at eq
    cases hh : draw none with
    | none => rw [hh] at eq; cases eq
    | some head =>
      cases ht : seq m (fun j=>draw (.some j)) with
      | none => rw [hh,ht] at eq; cases eq
      | some tail =>
        rw [hh,ht] at eq
        have q := Option.some.inj eq
        intro i
        cases i with
        | none =>
          have e : head=out none := congrFun q none
          exact e ▸ hh
        | some i =>
          have e : tail i=out (some i) := congrFun q (some i)
          exact e ▸ (seq_law m _ _).mp ht i
  · intro eq
    unfold optionSeq
    rw [eq none,(seq_law m (fun j=>draw (.some j)) (fun j=>out (.some j))).mpr (fun j=>eq (.some j))]
    apply congrArg some
    funext i
    cases i <;> rfl

theorem option_eq (m : ℕ) {S : Option (Fin m)→Type u} (draw : ∀ i,Option (S i)) :
    optionSeq m draw=assemble draw := by
  cases hs : optionSeq m draw with
  | some out => exact (assemble_law _ _).mpr ((option_law m _ _).mp hs) |>.symm
  | none =>
    cases ha : assemble draw with
    | none => rfl
    | some out =>
      have h := (option_law m _ _).mpr ((assemble_law _ _).mp ha)
      exact False.elim (Option.some_ne_none out (h.symm.trans hs))

end NativeProbeOrderedAssembly
