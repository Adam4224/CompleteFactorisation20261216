module

public import PrimeSieve
public import RationalProjection
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Exact discrete Fourier energy of the product histogram,
with the zero frequency removed. -/
open Finset AdditiveSieve RationalProjection Complex
open scoped BigOperators ComplexConjugate
namespace ResidueEnergy

theorem wavePower (n : ℤ) (q k : ℕ) :
    wave n ((k:ℝ)/q) = (Complex.exp (freq n/(q:ℂ)))^k := by
  rw [← Complex.exp_nat_mul]
  unfold wave; push_cast; congr 1; ring

theorem discreteCharacter (i j q : ℕ) (hq : 0<q) :
    (∑ k ∈ range q, wave ((i:ℤ)-j) ((k:ℝ)/q)) =
      if (i:ZMod q)=j then (q:ℂ) else 0 := by
  let d : ℤ := (i:ℤ)-j
  let b := Complex.exp (freq d/(q:ℂ))
  have bp : b^q = 1 := by
    rw [← wavePower]
    have qr : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [div_self qr]
    change Complex.exp (freq d * ((1:ℝ):ℂ)) = 1
    rw [Complex.ofReal_one,mul_one]; exact Complex.exp_int_mul_two_pi_mul_I _
  have eq : b=1 ↔ (i:ZMod q)=j := by
    have repr : b=(Complex.exp (2*(Real.pi:ℂ)*I/(q:ℂ)))^d := by
      rw [← Complex.exp_int_mul]
      dsimp [b,freq]; congr 1; ring
    rw [repr,(Complex.isPrimitiveRoot_exp q hq.ne').zpow_eq_one_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [d,sub_eq_zero]
  simp_rw [wavePower]
  change (∑ k ∈ range q, b^k) = _
  by_cases h : (i:ZMod q)=j
  · simp [eq.mpr h,h]
  · rw [if_neg h]
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (mt eq.mp h))
    rw [geom_sum_mul,bp,sub_self]

theorem normExpansion (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :
    ((‖poly s (fun n => (a n:ℂ)) x‖^2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ((a i*a j:ℝ):ℂ)*wave ((i:ℤ)-j) x := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [poly,map_sum,map_mul,sum_mul,mul_sum,Complex.conj_ofReal,Complex.ofReal_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [← wavePair]; ring

noncomputable abbrev countAt (q : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (u : ZMod q) :=
  bucket s (fun n : ℕ => (n:ZMod q)) a u

theorem parsevalMod (q : ℕ) [NeZero q] (s : Finset ℕ) (a : ℕ → ℝ) :
    (∑ k ∈ range q, ‖poly s (fun n => (a n:ℂ)) ((k:ℝ)/q)‖^2) =
      (q:ℝ)*(∑ u : ZMod q, (countAt q s a u)^2) := by
  classical
  have qp : 0<q := NeZero.pos q
  rw [show (∑ u : ZMod q, (countAt q s a u)^2) = _ from
    weightedCollisions s (fun n : ℕ => (n:ZMod q)) a]
  apply Complex.ofReal_injective
  let term (k i j : ℕ) : ℂ := ((a i*a j:ℝ):ℂ) * wave ((i:ℤ)-j) ((k:ℝ)/q)
  calc
    _ = ∑ k ∈ range q, ∑ i ∈ s, ∑ j ∈ s, term k i j := by
      rw [Complex.ofReal_sum]; exact sum_congr rfl fun k _ => normExpansion s a _
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ range q, term k i j := by
      rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]
    _ = _ := by
      simp only [term,← mul_sum,discreteCharacter _ _ q qp]
      conv_rhs => simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      by_cases e : (i:ZMod q)=j <;> simp [e,mul_comm]

theorem nonzeroFrequencies (q : ℕ) [NeZero q] (s : Finset ℕ) (a : ℕ → ℝ) :
    (q:ℝ) * (∑ u : ZMod q, (countAt q s a u - (∑ n ∈ s, a n)/q)^2) =
      ∑ k ∈ Ico 1 q, ‖poly s (fun n => (a n:ℂ)) ((k:ℝ)/q)‖^2 := by
  classical
  have qp : 0 < q := NeZero.pos q
  have qr : (q:ℝ) ≠ 0 := by exact_mod_cast qp.ne'
  have cen := centered (fun u : ZMod q => countAt q s a u)
  rw [bucketSum,ZMod.card] at cen
  rw [cen]
  have parse := parsevalMod q s a
  have del : (range q).erase 0 = Ico 1 q := by ext n; simp; omega
  have remove := sum_erase_add (range q) (fun k : ℕ => ‖poly s (fun n => (a n:ℂ)) ((k:ℝ)/q)‖^2)
    (mem_range.mpr qp)
  rw [del] at remove
  have atZero : ‖poly s (fun n => (a n:ℂ)) (0/q)‖^2 = (∑ n ∈ s, a n)^2 := by
    simp only [zero_div,poly,wave,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,← Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs,_root_.sq_abs]
  simp only [Nat.cast_zero,atZero] at remove
  rw [mul_sub, ← parse]
  have inv (v : ℝ) : (q:ℝ)*(v^2/q)=v^2 := by field_simp
  rw [inv]
  linarith

end ResidueEnergy
#print axioms ResidueEnergy.nonzeroFrequencies
