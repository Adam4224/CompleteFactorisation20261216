module

public import BitTapeBootRule

@[expose] public section

/-! Duplicate a unary link while restoring the descending address. -/
namespace BitTape.Boot
open Arena (L Slot value tally record table)
open BitXHeap (Word Program Node Heap boot install logical)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

theorem copy (s : Bool) (x y : L) (a i t : ℕ) (z : Columns) (u : L) (b : Bool) (p q r : ℕ) :
    Run (.copy s) (st x y a i t (push z b r) u p q)
      (.returnCount s) (st x y a i t (push z b (r+p)) u 0 (q+p)) (p+1) := by
  induction p generalizing q r with
  | zero => exact .one rfl (by rintro (j|j) <;> cases j <;> rfl)
  | succ p ih =>
    have h : Run (.copy s) (st x y a i t (push z b r) u (p+1) q)
        (.copy s) (st x y a i t (push z b (r+1)) u p (q+1)) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> rfl)
    rw [show r+(p+1)=r+1+p by omega,show q+(p+1)=q+1+p by omega]
    exact (h.trans (ih (q+1) (r+1))).mono (by omega)

theorem returnCount (s : Bool) (x y : L) (a i t : ℕ) (z : Columns) (u : L) (p q : ℕ) :
    Run (.returnCount s) (st x y a i t z u p q)
      (.next s) (st x y a i t z u (p+q) 0) (q+1) := by
  induction q generalizing p with
  | zero => exact .one rfl (by rintro (j|j) <;> cases j <;> rfl)
  | succ q ih =>
    have h : Run (.returnCount s) (st x y a i t z u p (q+1))
        (.returnCount s) (st x y a i t z u (p+1) q) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> rfl)
    rw [show p+(q+1)=p+1+q by omega]
    exact (h.trans (ih (p+1))).mono (by omega)

theorem tag (s : Bool) (x y : L) (a i t : ℕ) (z : Columns) (u : L) (b : Bool) (p : ℕ) :
    let addr := if (if s then y else x).isEmpty then 0 else p
    Run (.tag s b) (st x y a i t (zero z) u p 0)
      (.next s) (st x y a i t (push z b addr) u p 0) (2*p+3) := by
  dsimp only
  have h : Run (.tag s b) (st x y a i t (zero z) u p 0)
      (if (if s then y else x).isEmpty then .next s else .copy s)
      (st x y a i t (push z b 0) u p 0) 1 := by
    apply Runs.one
    · cases s <;> cases x <;> cases y <;> rfl
    · rintro (j|j) <;> cases j <;> first | rfl | (cases b <;> rfl)
  by_cases e : (if s then y else x).isEmpty=true
  · rw [ite_eq_left e] at h ⊢
    exact h.mono (by omega)
  · rw [ite_eq_right e] at h ⊢
    have c := copy s x y a i t z u b p 0 0
    have r := returnCount s x y a i t (push z b p) u 0 p
    simp only [Nat.zero_add] at c r
    exact ((h.trans c).trans r).mono (by omega)

end BitTape.Boot
#print axioms BitTape.Boot.tag
