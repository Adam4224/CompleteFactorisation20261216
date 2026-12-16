module

public import BitTapeBootRule

@[expose] public section

/-! Pre-count the two words, restore them and place the two root
pointers. When y is empty its pointer remains zero. -/
namespace BitTape.Boot
open Arena (L Slot value tally record table)
open BitXHeap (Word Program Node Heap boot install logical)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

def idx (y : L) (a : ℕ) := if y.isEmpty then 0 else a

theorem loadX (x y u : L) (a : ℕ) :
    Run .loadX (st x y a (idx y a) a empty u a 0)
      .restoreX (st [] y (a+x.length) (idx y (a+x.length)) (a+x.length) empty
        (x.reverse++u) (a+x.length) 0) (x.length+1) := by
  induction x generalizing a u with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b x ih =>
    have h : Run .loadX (st (b::x) y a (idx y a) a empty u a 0)
        .loadX (st x y (a+1) (idx y (a+1)) (a+1) empty (b::u) (a+1) 0) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> first | rfl | (cases y <;> rfl))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show a+(x.length+1)=a+1+x.length by omega]
    exact (h.trans (ih (b::u) (a+1))).mono (by omega)

theorem restoreX (x y u : L) (a : ℕ) :
    Run .restoreX (st x y a (idx y a) a empty u a 0)
      .loadY (st (u.reverse++x) y a (idx y a) a empty [] a 0) (u.length+1) := by
  induction u generalizing x with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b u ih =>
    have h : Run .restoreX (st x y a (idx y a) a empty (b::u) a 0)
        .restoreX (st (b::x) y a (idx y a) a empty u a 0) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (b::x))).mono (by omega)

theorem loadY (x y u : L) (a i t : ℕ) :
    Run .loadY (st x y a i t empty u t 0)
      .restoreY (st x [] a (i+y.length) (t+y.length) empty (y.reverse++u)
        (t+y.length) 0) (y.length+1) := by
  induction y generalizing u i t with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b y ih =>
    have h : Run .loadY (st x (b::y) a i t empty u t 0)
        .loadY (st x y a (i+1) (t+1) empty (b::u) (t+1) 0) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show i+(y.length+1)=i+1+y.length by omega,
      show t+(y.length+1)=t+1+y.length by omega]
    exact (h.trans (ih (b::u) (i+1) (t+1))).mono (by omega)

theorem restoreY (x y u : L) (a i t : ℕ) :
    Run .restoreY (st x y a i t empty u t 0)
      (.next true) (st x (u.reverse++y) a i t empty [] t 0) (u.length+1) := by
  induction u generalizing y with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b u ih =>
    have h : Run .restoreY (st x y a i t empty (b::u) t 0)
        .restoreY (st x (b::y) a i t empty u t 0) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (b::y))).mono (by omega)

theorem scan (x y : Word) :
    Run .loadX (Block.fill Aux (setup (bits x) (bits y) [] [] [] [] [] []))
      (.next true) (st (bits x) (bits y) x.length (root x.length y) (x.length+y.length)
        empty [] (x.length+y.length) 0) (2*(x.length+y.length)+4) := by
  have a := loadX (bits x) (bits y) [] 0
  have b := restoreX [] (bits y) (bits x).reverse x.length
  have c := loadY (bits x) (bits y) [] x.length (idx (bits y) x.length) x.length
  have d := restoreY (bits x) [] (bits y).reverse x.length (root x.length y) (x.length+y.length)
  have e : idx (bits y) x.length+y.length=root x.length y := by cases y <;> rfl
  have f : idx (bits y) 0=0 := by simp [idx]
  have h (z : Word) : (bits z).length=z.length := by simp [bits]
  simp only [h,Nat.zero_add,List.reverse_reverse,List.append_nil,List.length_reverse,e,f] at a b c d
  rw [st_fill] at a
  apply (((a.trans b).trans c).trans d).mono
  omega

end BitTape.Boot
#print axioms BitTape.Boot.scan
