module

public import BitTapeModDivisionRound

@[expose] public section

/-! Retained long division exposes the quotient at numerator width and
the remainder at divisor width, each low-first. -/
namespace BitTape.Mod.Div
open BitXHeap (encode value rem reduce)
open BitTape.Pick.Scalar (num)

private theorem seed_x (x d xb : List Cell) :
    Runs rule .numerator (store x d xb [] [] [] [] []) .divisor
      (store [] d (x.reverse ++ xb) [] [] [] [] []) (x.length+1) := by
  induction x generalizing xb with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c x ih =>
    have s : Runs rule .numerator (store (c :: x) d xb [] [] [] [] []) .numerator
        (store x d (c :: xb) [] [] [] [] []) 1 :=
      Runs.one rfl (fun i => by rcases i with _|i <;> first | rfl | (cases i <;> rfl))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using s.trans (ih (c :: xb))

private theorem seed_d (d xb db r : List Cell) :
    Runs rule .divisor (store [] d xb db r [] [] []) .rewind
      (store [] [] xb (d.reverse ++ db) (List.replicate d.length (.bit false) ++ r) [] [] []) (d.length+1) := by
  induction d generalizing db r with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c d ih =>
    have s : Runs rule .divisor (store [] (c :: d) xb db r [] [] []) .divisor
        (store [] d xb (c :: db) (.bit false :: r) [] [] []) 1 :=
      Runs.one rfl (fun i => by rcases i with _|i <;> first | rfl | (cases i <;> rfl))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1,List.replicate_succ'] using
      s.trans (ih (c :: db) (.bit false :: r))

private theorem rewind_d (xb db d r : List Cell) :
    Runs rule .rewind (store [] d xb db r [] [] []) (.work (.loop false))
      (store [] (db.reverse ++ d) xb [] r [] [] []) (db.length+1) := by
  induction db generalizing d with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c db ih =>
    have s : Runs rule .rewind (store [] d xb (c :: db) r [] [] []) .rewind
        (store [] (c :: d) xb db r [] [] []) 1 :=
      Runs.one rfl (fun i => by rcases i with _|i <;> first | rfl | (cases i <;> rfl))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using s.trans (ih (c :: d))

private def roundValue (d : List Bool) (p : List Bool × List Bool) (b : Bool) :
    List Bool × List Bool := (reduce d b p.1,qbit d p.1 b :: p.2)

private theorem scan (d rev r q : List Bool) (x : List Cell) (width : r.length=d.length) :
    Runs rule (.work (.loop false)) (store x (bits d) (bits rev) [] (bits r) [] [] (bits q)) Rem.done
      (setup ((bits rev).reverse ++ x) (bits d)
        (bits (rev.foldl (roundValue d) (r,q)).1) (bits (rev.foldl (roundValue d) (r,q)).2))
      (rev.length*(2*d.length+3)+1) := by
  induction rev generalizing r q x with
  | nil =>
    simpa [bits,setup] using (show Runs rule (.work (.loop false)) (setup x (bits d) (bits r) (bits q)) Rem.done
      (setup x (bits d) (bits r) (bits q)) 1 from Runs.one rfl (fun i => by cases i <;> rfl))
  | cons b rev ih =>
    have one := digit d r b x (bits rev) (bits q) width
    have next := ih (reduce d b r) (qbit d r b :: q) (.bit b :: x) (Verify.reduce_width d b r width)
    simp only [List.foldl_cons,roundValue,bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (one.trans next).mono (by rw [List.length_cons,Nat.add_mul,one_mul]; omega)

private theorem fold_high (d x : List Bool) :
    x.reverse.foldl (roundValue d) (encode d.length 0,[]) = (rem d x,quotient d x) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [List.reverse_cons,List.foldl_append,roundValue,rem,quotient,ih]

theorem runs (x d : List Bool) :
    Runs rule .numerator (setup (bits x) (bits d) [] []) Rem.done
      (setup (bits x) (bits d) (bits (rem d x)) (bits (quotient d x))) (Rem.price x.length d.length) := by
  have a := seed_x (bits x) (bits d) []
  have b := seed_d (bits d) (bits x).reverse [] []
  have c := rewind_d (bits x).reverse (bits d).reverse [] (List.replicate d.length (.bit false))
  have e := scan d x.reverse (encode d.length 0) [] [] (BitXHeap.encode_length _ _)
  have reverse_bits : bits x.reverse = (bits x).reverse := by simp [bits]
  have zero : bits (encode d.length 0) = List.replicate d.length (.bit false) := by
    rw [Verify.encode_zero]
    simp [bits,List.map_replicate]
  rw [reverse_bits,fold_high,zero] at e
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,Verify.bits_length] at a b c e
  exact (((a.trans b).trans c).trans e).mono (by unfold Rem.price; simp only [Nat.mul_add]; omega)

inductive Port where
  | x
  | d
  | r
  | q
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.d,.r,.q}
  complete i := by cases i <;> simp

def bank (x d r q : List Cell) : Store Port Cell
  | .x => x
  | .d => d
  | .r => r
  | .q => q

def link : Link Stack Port where
  toSlot
    | none => some .q
    | some .x => some .x
    | some .d => some .d
    | some .rem => some .r
    | _ => none
  fromSlot
    | .x => some (some .x)
    | .d => some (some .d)
    | .r => some (some .rem)
    | .q => some none
  forward := by
    rintro (_|i) t h
    · cases h; rfl
    · cases i <;> cases h <;> rfl
  backward := by intro i t h; cases i <;> cases h <;> rfl

def block : Block Port := link.call rule .numerator Rem.done stopped

theorem exec (x d : List Bool) :
    block.Exec (bank (bits x) (bits d) [] [])
      (bank (bits x) (bits d) (bits (rem d x)) (bits (quotient d x))) (Rem.price x.length d.length) := by
  apply link.invoke stopped (runs x d)
  · rintro (_|i) <;> first | rfl | (cases i <;> rfl)
  · rintro (_|i) <;> first | rfl | (cases i <;> rfl)
  · intro i h; cases i <;> cases h

theorem exec_nat {u w d a : ℕ} (pos : 0<d) (hd : d<2^w) (ha : a<2^u) :
    block.Exec (bank (num u a) (num w d) [] [])
      (bank (num u a) (num w d) (num w (a%d)) (num u (a/d))) (Rem.price u w) := by
  have eq : value (low a u)=a := by rw [Update.low_eq,BitXHeap.value_encode ha]
  have h := exec (low a u) (low d w)
  rw [quotient_encode pos ha hd,Rem.result_eq _ pos hd,eq] at h
  simpa only [num,low,digits_length] using h

end BitTape.Mod.Div
#print axioms BitTape.Mod.Div.exec_nat
