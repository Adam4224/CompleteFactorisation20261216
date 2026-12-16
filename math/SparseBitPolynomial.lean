module

public import SparseScalarCodec
public import Mathlib.Data.List.GetD

@[expose] public section

/-! Astra 6.2. Executable binary polynomial routines. Lists are stored
in increasing coefficient order; trailing zeroes are harmless. The
quotient multiplication uses descending monic cancellation and stores
at most the requested number of coefficients. -/
namespace SparseBitPolynomial
open Polynomial SparseSolverField SparseScalarCodec
open scoped Polynomial

abbrev Word := List (ZMod 2)

noncomputable def value : Word → BPoly
  | [] => 0
  | x::xs => C x + X * value xs

def add : Word→Word→Word
  | [],ys => ys
  | xs,[] => xs
  | x::xs,y::ys => (x+y)::add xs ys

def scale (a : ZMod 2) (xs : Word) : Word := xs.map (fun x=>a*x)

def mul : Word→Word→Word
  | [],_ => []
  | x::xs,ys => add (scale x ys) (0::mul xs ys)

def shift (j : ℕ) (xs : Word) : Word := List.replicate j 0 ++ xs

theorem value_add (a b : Word) : value (add a b)=value a+value b := by
  induction a generalizing b with
  | nil => simp [add,value]
  | cons x xs ih =>
    cases b with
    | nil => simp [add,value]
    | cons y ys =>
      simp only [add,value,ih,map_add,mul_add]
      ring

theorem value_scale (a : ZMod 2) (b : Word) : value (scale a b)=C a*value b := by
  induction b with
  | nil => simp [scale,value]
  | cons x xs ih =>
    simp only [scale,List.map_cons,value] at ih ⊢
    rw [ih,mul_add,map_mul]
    ring

theorem value_mul (a b : Word) : value (mul a b)=value a*value b := by
  induction a with
  | nil => simp [mul,value]
  | cons x xs ih =>
    simp only [mul,value_add,value_scale,value,ih,map_zero,zero_add,add_mul]
    ring

theorem value_shift (j : ℕ) (a : Word) : value (shift j a)=X^j*value a := by
  induction j with
  | zero => simp [shift]
  | succ j ih =>
    change value (0::shift j a)=X^(j+1)*value a
    rw [value,map_zero,zero_add,ih,pow_succ']
    exact (mul_assoc _ _ _).symm

theorem coeff_value (a : Word) (i : ℕ) : (value a).coeff i=a.getD i 0 := by
  induction a generalizing i with
  | nil => simp [value,List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp [value,List.getD]
    | succ i => simp [value,List.getD_cons_succ,coeff_X_mul,ih]

theorem value_degree (a : Word) : (value a).degree<a.length := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i h
  rw [coeff_value,List.getD_eq_default _ _ h]

theorem length_add (a b : Word) : (add a b).length=max a.length b.length := by
  induction a generalizing b with
  | nil => simp [add]
  | cons x xs ih =>
    cases b with
    | nil => simp [add]
    | cons y ys => simp [add,ih,Nat.succ_max_succ]

theorem length_mul (a b : Word) : (mul a b).length≤a.length+b.length := by
  induction a with
  | nil => simp [mul]
  | cons x xs ih =>
    rw [mul,length_add]
    simp only [List.length_map,List.length_cons,scale,max_le_iff]
    omega

theorem get_take_lt (a : Word) (n i : ℕ) (lt : i<n) :
    (a.take n).getD i 0=a.getD i 0 := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons x xs =>
      cases i with
      | zero => rfl
      | succ i =>
        exact ih xs i (by omega)

theorem value_take {a : Word} {n : ℕ} (small : (value a).degree<n) :
    value (a.take n)=value a := by
  ext i
  by_cases lo : i<n
  · rw [coeff_value,coeff_value,get_take_lt a n i lo]
  · have hi := Nat.le_of_not_lt lo
    have len : (a.take n).length≤ i := (by simp : (a.take n).length≤n).trans hi
    rw [coeff_value,List.getD_eq_default _ _ len,(degree_lt_iff_coeff_zero _ _).mp small i hi]

def cancel (f : Word) (k j : ℕ) (a : Word) : Word :=
  add a (shift j (scale (a.getD (k+j) 0) f))

theorem cancel_quotient (f : Word) (k j : ℕ) (a : Word) :
    AdjoinRoot.mk (value f) (value (cancel f k j a))=AdjoinRoot.mk (value f) (value a) := by
  simp [cancel,value_add,value_shift,value_scale,AdjoinRoot.mk_self]

private theorem add_self (x : ZMod 2) : x+x=0 := by
  rw [←two_mul]
  exact (show (2:ZMod 2)=0 by decide).symm ▸ zero_mul x

theorem cancel_small {f : Word} {k : ℕ} (monic : (value f).Monic)
    (deg : (value f).natDegree=k) (j : ℕ) {a : Word} (small : (value a).degree<((k+(j+1) : ℕ) : WithBot ℕ)) :
    (value (cancel f k j a)).degree<((k+j : ℕ) : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [cancel,value_add,value_shift,value_scale,coeff_add,coeff_X_pow_mul',
    if_pos (by omega : j≤ i),coeff_C_mul]
  rcases eq_or_lt_of_le hi with eq|high
  · subst i
    have top : (value f).coeff k=1 := deg ▸ monic.coeff_natDegree
    rw [show k+j-j=k by omega, top, mul_one, coeff_value]
    exact add_self _
  · rw [(degree_lt_iff_coeff_zero _ _).mp small i (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega : (value f).natDegree < i - j),mul_zero,add_zero]

def reduce (f : Word) (k : ℕ) : ℕ→Word→Word
  | 0,a => a.take k
  | n+1,a => reduce f k n (cancel f k n a)

theorem reduce_length (f : Word) (k n : ℕ) (a : Word) : (reduce f k n a).length≤k := by
  induction n generalizing a with
  | zero => simp [reduce]
  | succ n ih => exact ih _

theorem reduce_quotient {f : Word} {k : ℕ} (monic : (value f).Monic)
    (deg : (value f).natDegree=k) (n : ℕ) {a : Word} (small : (value a).degree<((k+n : ℕ) : WithBot ℕ)) :
    AdjoinRoot.mk (value f) (value (reduce f k n a))=AdjoinRoot.mk (value f) (value a) := by
  induction n generalizing a with
  | zero => rw [reduce,value_take (by simpa using small)]
  | succ j ih =>
    rw [reduce,ih (cancel_small monic deg j small),cancel_quotient]

def mulMod (f : Word) (k : ℕ) (a b : Word) : Word :=
  let w := mul a b
  reduce f k (w.length-k) w

theorem mulMod_length (f : Word) (k : ℕ) (a b : Word) : (mulMod f k a b).length≤k :=
  reduce_length _ _ _ _

theorem mulMod_quotient {f : Word} {k : ℕ} (monic : (value f).Monic)
    (deg : (value f).natDegree=k) (a b : Word) :
    AdjoinRoot.mk (value f) (value (mulMod f k a b))=
      AdjoinRoot.mk (value f) (value a)*AdjoinRoot.mk (value f) (value b) := by
  dsimp only [mulMod]
  have small := (value_degree (mul a b)).trans_le
    (WithBot.coe_le_coe.mpr (show (mul a b).length≤k+((mul a b).length-k) by omega))
  rw [reduce_quotient monic deg _ small,value_mul,map_mul]

end SparseBitPolynomial
#print axioms SparseBitPolynomial.mulMod_quotient
