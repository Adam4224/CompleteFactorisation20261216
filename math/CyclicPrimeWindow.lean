module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Finite Fourier inversion for the positive interval test in
(D1), including the exact expansion over ordered tuples of primes. -/
noncomputable section
namespace CyclicPrimeWindow
open Finset Complex
open scoped BigOperators Classical ComplexConjugate
abbrev G (M : ℕ+) := ZMod (M:ℕ)

def char (M : ℕ+) : AddChar (G M) ℂ :=
  AddChar.zmodChar M (Complex.isPrimitiveRoot_exp (M:ℕ) M.pos.ne').pow_eq_one
theorem primitive (M : ℕ+) : (char M).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root M (Complex.isPrimitiveRoot_exp (M:ℕ) M.pos.ne')
theorem normChar (M : ℕ+) (n : G M) : ‖char M n‖=1 := by
  have positive : 0<ringChar (G M) := (ZMod.ringChar_zmod_n (M:ℕ)).symm ▸ M.pos
  have h := Complex.norm_eq_one_of_mem_rootsOfUnity ((char M).val_mem_rootsOfUnity n positive)
  simpa only [IsUnit.unit_spec] using h
theorem conjugate (M : ℕ+) (n : G M) : conj (char M n)=char M (-n) := by
  exact AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n];exact M.pos) n

def tent {M : ℕ+} (A : Finset (G M)) (n : G M) : ℝ :=
  (∑a∈A, if n+a∈A then (1:ℝ) else 0)/A.card
def coefficient {M : ℕ+} (A : Finset (G M)) (j : G M) : ℝ :=
  ‖∑a∈A,char M (j*a)‖^2/((A.card:ℝ)*(M:ℕ))

theorem tentBound {M : ℕ+} (A : Finset (G M)) (n : G M) : 0≤tent A n ∧ tent A n≤1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun a _ => by split <;> norm_num) (Nat.cast_nonneg _)
  · by_cases ap : A.Nonempty
    · apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ap))).mpr
      simpa only [sum_const,nsmul_eq_mul,mul_one,one_mul] using
        sum_le_sum (s := A) (g := fun _ => (1:ℝ)) (fun a _ => (show (if n+a∈A then (1:ℝ) else 0)≤1 by split <;> norm_num))
    · simp [tent,not_nonempty_iff_eq_empty.mp ap]

theorem tentZero {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) : tent A 0=1 := by
  unfold tent
  simp only [zero_add,sum_boole,filter_mem_eq_inter,inter_self]
  exact div_self (Nat.cast_ne_zero.mpr (card_pos.mpr ap).ne')

theorem supported {M : ℕ+} (A : Finset (G M)) (n : G M) (pos : 0<tent A n) :
    ∃a∈A, ∃b∈A, n=b-a := by
  by_contra! h
  have miss (a) (ha : a∈A) : n+a∉A := fun hb => h a ha (n+a) hb (by abel)
  have z : (∑a∈A,if n+a∈A then (1:ℝ) else 0)=0 := sum_eq_zero (fun a ha => if_neg (miss a ha))
  simp [tent,z] at pos

theorem coeffNonneg {M : ℕ+} (A : Finset (G M)) (j : G M) : 0≤coefficient A j := by
  unfold coefficient;positivity
theorem coeffZero {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) :
    coefficient A 0=(A.card:ℝ)/(M:ℕ) := by
  have ac : (A.card:ℝ)≠0 := Nat.cast_ne_zero.mpr (card_pos.mpr ap).ne'
  have mc : ((M:ℕ):ℝ)≠0 := Nat.cast_ne_zero.mpr M.pos.ne'
  have z : (∑a∈A,char M (0*a))=(A.card:ℂ) := by simp [AddChar.map_zero_eq_one]
  have norm : ‖(A.card:ℂ)‖=(A.card:ℝ) := Complex.norm_natCast _
  unfold coefficient
  rw [z,norm]
  field_simp [ac,mc] <;> ring

theorem coeffBound {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) (j : G M) :
    coefficient A j≤coefficient A 0 := by
  have bound := norm_sum_le A (fun a => char M (j*a))
  simp only [normChar,sum_const,nsmul_eq_mul,mul_one] at bound
  have q := pow_le_pow_left₀ (norm_nonneg _) bound 2
  have zz := div_le_div_of_nonneg_right q (show 0≤(A.card:ℝ)*(M:ℕ) by positivity)
  apply zz.trans_eq
  rw [coeffZero ap]
  field_simp [(Nat.cast_ne_zero.mpr (card_pos.mpr ap).ne' : (A.card:ℝ)≠0),
    (Nat.cast_ne_zero.mpr M.pos.ne' : ((M:ℕ):ℝ)≠0)] <;> ring

theorem inversion {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) (n : G M) :
    (tent A n:ℂ)=∑j : G M,(coefficient A j:ℂ)*char M (j*n) := by
  have posA : (A.card:ℂ)≠0 := Nat.cast_ne_zero.mpr (card_pos.mpr ap).ne'
  have posM : ((M:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr M.pos.ne'
  let den : ℂ := (A.card:ℂ)*(M:ℕ)
  have expand (j : G M) :
      ((‖∑a∈A,char M (j*a)‖^2:ℝ):ℂ)*char M (j*n)=
      ∑a∈A,∑b∈A,char M (j*(a-b+n)) := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    simp only [map_sum,sum_mul,mul_sum,conjugate]
    rw [sum_comm]
    apply sum_congr rfl;intro a _
    apply sum_congr rfl;intro b _
    rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
    congr 1;ring
  have per (j : G M) : (coefficient A j:ℂ)*char M (j*n)=
      (∑a∈A,∑b∈A,char M (j*(a-b+n)))/den := by
    unfold coefficient
    push_cast
    rw [←expand,Complex.ofReal_pow]
    dsimp only [den];ring
  have unit (a b : G M) : (∑j : G M,char M (j*(a-b+n)))=
      if n+a=b then ((M:ℕ):ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (primitive M),ZMod.card]
    by_cases h : n+a=b
    · rw [if_pos h,if_pos (by rw [←h];abel)]
    · rw [if_neg h,if_neg (fun k => h (by linear_combination k))];norm_num
  simp_rw [per]
  rw [←sum_div,sum_comm]
  have row (a : G M) : (∑j : G M,∑b∈A,char M (j*(a-b+n)))=
      (if n+a∈A then (1:ℂ) else 0)*(M:ℕ) := by
    rw [sum_comm];simp only [unit]
    by_cases mem : n+a∈A <;> simp [mem,eq_comm]
  simp_rw [row]
  rw [←sum_mul]
  unfold tent
  rw [sum_boole]
  push_cast
  rw [sum_boole]
  dsimp only [den]; field_simp <;> ring

theorem coefficientsSum {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty) :
    ∑j : G M,coefficient A j=1 := by
  apply Complex.ofReal_injective
  simpa only [ofReal_sum,tentZero ap,mul_zero,AddChar.map_zero_eq_one,mul_one] using (inversion ap 0).symm

variable {ι : Type*} [Fintype ι]
def spectrum {M : ℕ+} (w : ι→ℝ) (n : ι→G M) (j : G M) :=
  ∑p : ι,(w p:ℂ)*char M (j*n p)
def weightedTuples {M : ℕ+} (A : Finset (G M)) (w : ι→ℝ) (n : ι→G M) (k : ℕ) : ℝ :=
  ∑v : Fin k→ι,(∏i,w (v i))*tent A (∑i,n (v i))

theorem charSum {M : ℕ+} {α : Type*} (S : Finset α) (f : α→G M) :
    char M (∑i∈S,f i)=∏i∈S,char M (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i S hi ih => simp [hi,AddChar.map_add_eq_mul,ih]

theorem tupleExpansion {M : ℕ+} {A : Finset (G M)} (ap : A.Nonempty)
    (w : ι→ℝ) (n : ι→G M) (k : ℕ) :
    (weightedTuples A w n k:ℂ)=∑j : G M,(coefficient A j:ℂ)*(spectrum w n j)^k := by
  unfold weightedTuples spectrum
  push_cast
  simp_rw [inversion ap,Fintype.sum_pow,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro v _
  rw [prod_mul_distrib,charSum]
  ring

end CyclicPrimeWindow
#print axioms CyclicPrimeWindow.inversion
#print axioms CyclicPrimeWindow.coefficientsSum
#print axioms CyclicPrimeWindow.tupleExpansion
