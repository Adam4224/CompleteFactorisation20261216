module
public import GenusWeilQuartic
import GenusWeilConjugateGeometry
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Rat.Lemmas
@[expose] public section

/-! Astra 6.2. The literal Weil quartic is irreducible on the regular box.
For a complex root z, its real trace z + p/z generates a quadratic field.
The nonreal root generates a larger field containing that quadratic field. -/
noncomputable section
namespace GenusWeilRegular

open Polynomial IntermediateField GenusWeilQuartic GenusWeilConjugateGeometry
open scoped Polynomial

private theorem rational_square_integer {d : ℚ} {e : ℤ} (h : d^2=(e:ℚ)) :
    ∃ j : ℤ, j^2=e := by
  have den := congrArg Rat.den h
  rw [Rat.den_pow,Rat.den_intCast] at den
  have hd : d.den=1 := by
    by_contra! ne
    have two : 2≤d.den := by have := d.den_pos; omega
    have power := Nat.pow_le_pow_left two 2
    omega
  have cast : d=(d.num:ℚ) := by
    have h := Rat.num_div_den d
    rw [hd,Nat.cast_one,div_one] at h
    exact h.symm
  refine ⟨d.num,?_⟩
  rw [cast] at h
  exact_mod_cast h

private theorem trace_irreducible {a b : ℤ} (regular : ¬∃ d : ℤ, d^2=a^2-4*b) :
    Irreducible (tracePolynomial a b) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simpa only [tracePolynomial,quadratic_degree] using (by decide : (2:ℕ)∈Finset.Icc 1 3)
  intro x hx
  have e : x^2-(a:ℚ)*x+(b:ℚ)=0 := by simpa [tracePolynomial,Polynomial.IsRoot] using hx
  have sq : (2*x-(a:ℚ))^2=((a^2-4*b:ℤ):ℚ) := by
    push_cast
    linear_combination 4*e
  exact regular (rational_square_integer sq)

private theorem trace_monic (a b : ℤ) : (tracePolynomial a b).Monic := by
  have expr : tracePolynomial a b = X^2+(C (-a:ℚ)*X+C (b:ℚ)) := by
    simp [tracePolynomial,sub_eq_add_neg,add_assoc]
  have low : (C (-a:ℚ)*X+C (b:ℚ) : ℚ[X]).natDegree < 2 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    have hl : (C (-a:ℚ)*X : ℚ[X]).natDegree ≤ 1 := by
      simpa only [pow_one] using natDegree_C_mul_X_pow_le (-(a:ℚ)) 1
    simp only [natDegree_C]
    omega
  change (tracePolynomial a b).leadingCoeff = 1
  rw [leadingCoeff,show (tracePolynomial a b).natDegree=2 from quadratic_degree _ _,expr,
    coeff_add,coeff_eq_zero_of_natDegree_lt low,add_zero,coeff_X_pow]
  simp

private theorem quartic_eval (p : ℕ) (a b : ℤ) (z : ℂ) :
    aeval z (Quartic p a b) = (z^2+(p:ℂ))^2-(a:ℂ)*z*(z^2+(p:ℂ))+(b:ℂ)*z^2 := by
  rw [aeval_def,eval₂_map]
  have maps : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)=Int.castRingHom ℂ := Subsingleton.elim _ _
  rw [maps]
  simp only [weilPolynomial,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X]
  rw [show (Int.castRingHom ℂ) (p:ℤ)=(p:ℂ) by exact Int.cast_natCast p]
  rfl

private theorem quadratic_real {a b : ℤ} (bn : (b:ℝ) < 0) {z : ℂ}
    (eq : z^2-(a:ℂ)*z+(b:ℂ)=0) : z.im=0 := by
  have re := congrArg Complex.re eq
  have im := congrArg Complex.im eq
  rw [pow_two] at re im
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    zero_mul,sub_zero,Complex.zero_re] at re
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
    zero_mul,add_zero,Complex.zero_im] at im
  have fac : (2*z.re-(a:ℝ))*z.im=0 := by nlinarith only [im]
  by_contra him
  have rr := (mul_eq_zero.mp fac).resolve_right him
  have ha : (a:ℝ) = 2*z.re := by linarith only [rr]
  rw [ha] at re
  nlinarith only [re,bn,sq_nonneg z.re,sq_nonneg z.im]

theorem admissible {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃ d : ℤ, d^2=a^2-4*b) : Irreducible (Quartic p a b) := by
  let f := Quartic p a b
  have fm : f.Monic := (monicQuartic p a b).1.map _
  have f4 : f.natDegree=4 := rational_quartic_degree p a b
  have mapped : (f.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap ℚ ℂ).injective,degree_eq_natDegree fm.ne_zero,f4]
    decide
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℚ ℂ)) mapped
  have e : aeval z f=0 := by
    rw [aeval_def,← eval_map]
    exact hz
  have physical := e
  change aeval z (Quartic p a b)=0 at physical
  rw [quartic_eval] at physical
  have nonreal : z.im ≠ 0 := by
    intro h
    have same : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [h])
    rw [same] at physical
    exact noRealRoot large box z.re (by exact_mod_cast physical)
  have nz : z ≠ 0 := by intro h; exact nonreal (by simp [h])
  let t := z+(p:ℂ)/z
  have cross : ((p:ℂ)/z)*z = p := div_mul_cancel₀ _ nz
  have tz : t*z=z^2+(p:ℂ) := by rw [show t=z+(p:ℂ)/z from rfl,add_mul,cross,pow_two]
  have et : t^2-(a:ℂ)*t+(b:ℂ)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero 2 nz)
    rw [← tz] at physical
    linear_combination physical
  have pos : (8100:ℝ)≤p := by exact_mod_cast large
  have bn : (b:ℝ)<0 := by linarith only [pos,(boxReal box).2.2]
  have imt := quadratic_real bn et
  have intz : IsIntegral ℚ z := ⟨f,fm,e⟩
  have ett : aeval t (tracePolynomial a b)=0 := by simpa [tracePolynomial] using et
  have intt : IsIntegral ℚ t := ⟨_,trace_monic a b,ett⟩
  let Z := adjoin ℚ {z}
  let T := adjoin ℚ {t}
  let R : IntermediateField ℚ ℂ := Complex.ofRealHom.toRatAlgHom.fieldRange
  letI : FiniteDimensional ℚ Z := adjoin.finiteDimensional intz
  have m : t∈R := ⟨t.re,Complex.ext (by simp) (by simp [imt])⟩
  have tr : T≤R := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr m)
  have notZ : z∉R := by
    rintro ⟨x,hx⟩
    change (x:ℂ)=z at hx
    exact nonreal (by rw [← hx]; simp)
  have tZ : T≤Z := by
    apply adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    have memz := mem_adjoin_simple_self ℚ z
    exact Z.add_mem memz (Z.div_mem (Z.natCast_mem p) memz)
  have t2 : Module.finrank ℚ T=2 := by
    rw [show T=adjoin ℚ {t} from rfl,adjoin.finrank intt,
      ← minpoly.eq_of_irreducible_of_monic (trace_irreducible regular) ett (trace_monic a b)]
    exact quadratic_degree _ _
  have more : 2 < Module.finrank ℚ Z := by
    by_contra! hl
    have same : T=Z := eq_of_le_of_finrank_le tZ (by rwa [t2])
    rw [same] at tr
    exact notZ (tr (mem_adjoin_simple_self ℚ z))
  have dvd := finrank_dvd_of_le_right tZ
  rw [t2] at dvd
  have four : 4 ≤ Module.finrank ℚ Z := by
    obtain ⟨m,hm⟩ := dvd
    omega
  have md : 4 ≤ (minpoly ℚ z).natDegree := by
    simpa only [Z,adjoin.finrank intz] using four
  have eqf : f = minpoly ℚ z :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic intz) fm (minpoly.dvd ℚ z e) (by rwa [f4])
  change Irreducible f
  rw [eqf]
  exact minpoly.irreducible intz

end GenusWeilRegular

#print axioms GenusWeilRegular.admissible
