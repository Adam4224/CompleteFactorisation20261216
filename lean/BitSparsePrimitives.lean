module

public import SparseBitCharges

@[expose] public section

/-! Astra 6.2. Binary coefficient slots for one actual field modulus
check. Each slot accesses a bounded number of bits or counter positions. -/
namespace BitSparsePrimitives
open SparseBitPolynomial (Word mul add reduce_length)
open SparseBitCharges
open scoped BigOperators
set_option maxHeartbeats 8000000

theorem product_slots (f x y : Word) (w : ℕ) (hf : f.length≤w+1)
    (hx : x.length≤w) (hy : y.length≤w) :
    let z := mul x y
    mulSlots y x+reduceSlots f w (z.length-w) z≤40*(w+1)^2 := by
  have h := mulMod_slots f w x y hf hx hy
  dsimp only at h ⊢
  exact h.trans (by nlinarith only [Nat.zero_le w,Nat.zero_le (w*w)])

def squareSlots (f x : Word) : ℕ := mulSlots x x+remSlots (mul x x) f

theorem square_slots (f x : Word) (w : ℕ) (hf : f.length≤w+1) (hx : x.length≤w) :
    squareSlots f x≤100*(w+1)^2 := by
  have h := mul_slots x x
  have ml : x.length*(x.length+3*x.length+2)≤w*(4*w+2) := Nat.mul_le_mul hx (by omega)
  have out := SparseBitPolynomial.length_mul x x
  have r := rem_slots (2*w+2) (mul x x) f (by omega) (by omega)
  unfold squareSlots
  nlinarith only [h,ml,r,Nat.zero_le w,Nat.zero_le (w*w)]

theorem rem_width {f : Word} {w : ℕ} (d : SparseBitGcd.degree? f=some w) (x : Word) :
    (SparseBitGcd.rem x f).length≤w := by
  rw [SparseBitGcd.rem,d]
  exact reduce_length _ _ _ _

theorem frobenius_width {f : Word} {w : ℕ} (d : SparseBitGcd.degree? f=some w) (n : ℕ) :
    (SparseBitSeed.frobenius f n).length≤w := by
  cases n with
  | zero => exact rem_width d _
  | succ n => exact rem_width d _

def frobeniusSlots (f : Word) : ℕ→ℕ
  | 0 => remSlots SparseBitSeed.Xword f
  | n+1 => frobeniusSlots f n+squareSlots f (SparseBitSeed.frobenius f n)

theorem frobenius_slots (f : Word) (w n : ℕ) (hf : f.length≤w+1)
    (d : SparseBitGcd.degree? f=some w) : frobeniusSlots f n≤(n+1)*(100*(w+1)^2) := by
  induction n with
  | zero =>
    have xBound : SparseBitSeed.Xword.length≤2*w+2 := by
      change 2≤2*w+2
      exact Nat.le_add_left _ _
    have h := rem_slots (2*w+2) SparseBitSeed.Xword f xBound (by omega)
    unfold frobeniusSlots
    nlinarith only [h,Nat.zero_le w,Nat.zero_le (w*w)]
  | succ n ih =>
    simpa only [frobeniusSlots,Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] using
      Nat.add_le_add ih (square_slots f _ w hf (frobenius_width d n))

def testSlots (f : Word) (i : ℕ) : ℕ :=
  let x := SparseBitSeed.frobenius f (i+1)
  let y := add x SparseBitSeed.Xword
  frobeniusSlots f (i+1)+gcdSlots f.length f y+4*(x.length+y.length+f.length+3)

theorem test_slots (f : Word) (w i : ℕ) (hi : i<w/2) (hf : f.length≤w+1)
    (d : SparseBitGcd.degree? f=some w) : testSlots f i≤600*(w+1)^3 := by
  let x := SparseBitSeed.frobenius f (i+1)
  let y := add x SparseBitSeed.Xword
  have hx : x.length≤w := frobenius_width d (i+1)
  have hy : y.length≤w+2 := by
    rw [show y=add x SparseBitSeed.Xword from rfl,SparseBitPolynomial.length_add]
    change max x.length 2≤w+2
    exact max_le (by omega) (Nat.le_add_left _ _)
  have g := gcd_slots f.length (w+2) f y (by omega) hy
  have g' : gcdSlots f.length f y≤1+(w+1)*(3*(w+2+1)+(w+2+1)*(7*(w+2+1))) :=
    g.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hf) _)
  have fr := frobenius_slots f w (i+1) hf d
  have f' : frobeniusSlots f (i+1)≤(2*(w+1))*(100*(w+1)^2) :=
    fr.trans (Nat.mul_le_mul_right _ (by omega))
  change frobeniusSlots f (i+1)+gcdSlots f.length f y+4*(x.length+y.length+f.length+3)≤_
  nlinarith only [g',f',hf,hx,hy,Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]

/-- Sum every potential test. The Boolean `all` in the executable
candidate check can stop earlier. -/
def checkSlots (f : Word) (w : ℕ) : ℕ := ∑ i : Fin (w/2),testSlots f i.val

theorem check_slots (f : Word) (w : ℕ) (hf : f.length≤w+1)
    (d : SparseBitGcd.degree? f=some w) : checkSlots f w≤600*(w+1)^4 := by
  calc
    _ ≤ ∑ _i : Fin (w/2),600*(w+1)^3 :=
      Finset.sum_le_sum (fun i _=>test_slots f w i.val i.isLt hf d)
    _ = (w/2)*(600*(w+1)^3) := by simp
    _ ≤ (w+1)*(600*(w+1)^3) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem monic_degree (x : Word) : SparseBitGcd.degree? (x++[1])=some x.length := by
  induction x with
  | nil => decide
  | cons b x ih => simp [SparseBitGcd.degree?,ih]

theorem candidate_slots {w : ℕ} {f : Word} (h : f∈SparseBitSeed.candidates w) :
    checkSlots f w≤600*(w+1)^4 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have len := SparseBitSeed.lowWords_width hx
  apply check_slots
  · simp [len]
  · rw [monic_degree,len]

/-- The printed search charges a candidate only if it reaches that
candidate. The same Boolean guard stops the actual seed search. -/
def searchSlots (w : ℕ) : List Word→ℕ
  | [] => 0
  | f::fs => checkSlots f w+(if SparseBitSeed.check f w then 0 else searchSlots w fs)

theorem search_slots (w : ℕ) (fs : List Word) (inside : ∀ f∈fs,f∈SparseBitSeed.candidates w) :
    searchSlots w fs≤fs.length*(600*(w+1)^4) := by
  induction fs with
  | nil => simp [searchSlots]
  | cons f fs ih =>
    have h := candidate_slots (inside f (List.mem_cons_self))
    have t := ih (fun f mem=>inside f (List.mem_cons_of_mem _ mem))
    simp only [searchSlots,List.length_cons]
    rw [Nat.succ_mul fs.length,Nat.add_comm (fs.length*(600*(w+1)^4))]
    split
    · exact Nat.add_le_add h (Nat.zero_le _)
    · exact Nat.add_le_add h t

theorem printed_seed_slots (m : ℕ) (pos : 0<m) :
    let w := SparseSolverField.width m
    searchSlots w (SparseBitSeed.candidates w)≤128*m^2*(600*(w+1)^4) := by
  intro w
  exact (search_slots _ _ (fun _ h=>h)).trans
    (Nat.mul_le_mul_right _ (SparseBitCharges.candidate_slots m pos).le)

end BitSparsePrimitives
set_option linter.hashCommand false in
#print axioms BitSparsePrimitives.product_slots
set_option linter.hashCommand false in
#print axioms BitSparsePrimitives.candidate_slots
set_option linter.hashCommand false in
#print axioms BitSparsePrimitives.printed_seed_slots
