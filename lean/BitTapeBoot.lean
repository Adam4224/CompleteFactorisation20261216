module

public import BitTapeBootScan
public import BitTapeBootCopy

@[expose] public section

/-! Prepare exactly the logical input bank for a fixed program. The
integer x survives, y is consumed, and the three shared work tapes end
blank. -/
namespace BitTape.Boot
open Arena (L Slot value tally record table)
open BitXHeap (Word Program Node Heap boot install logical)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

def work (base n : ℕ) := 2*n*(base+n+2)

theorem work_step (t n : ℕ) : 1+(2*(t+n)+3)+work t n ≤ work t (n+1) := by
  unfold work
  nlinarith

theorem buildY (x : L) (a i t : ℕ) (y : Word) (z : Columns) :
    Run (.next true) (st x (bits y) a i t z [] (a+y.length) 0)
      (.next true) (st x [] a i t (rows a y z) [] a 0) (work a y.length) := by
  induction y generalizing z with
  | nil => exact (Runs.refl _ _).mono (Nat.zero_le _)
  | cons b y ih =>
    have h : Run (.next true) (st x (bits (b::y)) a i t z [] (a+(b::y).length) 0)
        (.tag true b) (st x (bits y) a i t (zero z) [] (a+y.length) 0) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> rfl)
    have c := tag true x (bits y) a i t z [] b (a+y.length)
    have e : (if (bits y).isEmpty then 0 else a+y.length) = root a y := by cases y <;> rfl
    simp only [ite_true,e] at c
    exact ((h.trans c).trans (ih (push z b (root a y)))).mono (work_step a y.length)

theorem buildX (a i t : ℕ) (x : Word) (z : Columns) (u : L) :
    Run (.next false) (st (bits x) [] a i t z u x.length 0)
      (.next false) (st [] [] a i t (rows 0 x z) ((bits x).reverse++u) 0 0) (work 0 x.length) := by
  induction x generalizing u z with
  | nil => exact (Runs.refl _ _).mono (Nat.zero_le _)
  | cons b x ih =>
    have h : Run (.next false) (st (bits (b::x)) [] a i t z u (b::x).length 0)
        (.tag false b) (st (bits x) [] a i t (zero z) (.bit b::u) x.length 0) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> rfl)
    have c := tag false (bits x) [] a i t z (.bit b::u) b x.length
    have e : (if (bits x).isEmpty then 0 else x.length) = root 0 x := by
      cases x <;> simp [bits,root]
    simp only [Bool.false_eq_true,ite_false,e] at c
    have v := (h.trans c).trans (ih (push z b (root 0 x)) (.bit b::u))
    have w := work_step 0 x.length
    rw [Nat.zero_add] at w
    simpa only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,rows] using v.mono w

theorem finish (a i t : ℕ) (z : Columns) (x u : L) :
    Run .finish (st x [] a i t z u 0 0)
      .done (st (u.reverse++x) [] a i t z [] 0 0) (u.length+1) := by
  induction u generalizing x with
  | nil => exact .one rfl (by rintro (j|j) <;> cases j <;> rfl)
  | cons b u ih =>
    have h : Run .finish (st x [] a i t z (b::u) 0 0)
        .finish (st (b::x) [] a i t z u 0 0) 1 :=
      .one rfl (by rintro (j|j) <;> cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (b::x))).mono (by omega)

theorem fits (a b : ℕ) :
    2*(a+b)+4+work a b+1+work 0 a+1+(a+1) ≤ price a b := by
  unfold work price
  nlinarith

variable {r l : ℕ}

theorem run (x y : Word) (P : Program r l) :
    let s := boot logical (fun _ => logical.empty) P x y
    program.Exec (setup (bits x) (bits y) [] [] [] [] [] []) (result s P.number P.index)
      (price x.length y.length) := by
  let i := root x.length y
  let t := x.length+y.length
  let z := rows x.length y empty
  let v := rows 0 x z
  have a := scan x y
  have b := buildY (bits x) x.length i t y empty
  have c : Run (.next true) (st (bits x) [] x.length i t z [] x.length 0)
      (.next false) (st (bits x) [] x.length i t z [] x.length 0) 1 :=
    .one rfl (by rintro (j|j) <;> cases j <;> rfl)
  have d := buildX x.length i t x z []
  rw [List.append_nil] at d
  have e : Run (.next false) (st [] [] x.length i t v (bits x).reverse 0 0)
      .finish (st [] [] x.length i t (zero v) (bits x).reverse 0 0) 1 :=
    .one rfl (by rintro (j|j) <;> cases j <;> rfl)
  have f := finish x.length i t (zero v) [] (bits x).reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,
    show (bits x).length=x.length by simp [bits],st_fill] at f
  dsimp only
  rw [result_boot]
  exact (((((a.trans b).trans c).trans d).trans e).trans f).mono (fits _ _)

theorem start (P : Program r l) (N k : ℕ) :
    program.Exec (setup (bits (BitXHeap.encode N.size N)) (bits (BitXHeap.encode k.size k))
      [] [] [] [] [] []) (result (BitXHeap.start P N k) P.number P.index)
      (price N.size k.size) := by
  simpa only [BitXHeap.encode_length,BitXHeap.start] using
    run (BitXHeap.encode N.size N) (BitXHeap.encode k.size k) P

end BitTape.Boot
#print axioms BitTape.Boot.start
#print axioms BitTape.Boot.run
