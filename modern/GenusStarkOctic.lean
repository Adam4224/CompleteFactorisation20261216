module
public import GenusWeilConjugateGeometry
public import RiemannJensen.Dedekind.ContinuedZeta
import GenusStarkBiquadraticAPI
import GenusStarkActualSimplicity
import GenusStarkTowerZero
import GenusCompositumDiscriminant
@[expose] public section

/-! Astra 6.2. Stark descent for the nonnormal Weil quartic. -/
noncomputable section
namespace GenusStarkOctic
open GenusWeilConjugateGeometry GenusWeilQuartic RiemannJensen NumberField
variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
local notation "QF" => QuarticField p a b
local notation "L" => Closure p a b

theorem actual (large : 8100 ≤ p) (box : InBox p a b) (octic : Module.finrank ℚ L = 8)
    {β : ℝ} (lo : 1-1/(16*Real.log (dedekindDiscriminantAbs QF)) ≤ β) (hi : β < 1)
    (root : entireDedekindXi QF (β:ℂ) = 0) :
    ∃ S : IntermediateField ℚ QF, Module.finrank ℚ S = 2 ∧ analyticDedekindZeta S (β:ℂ) = 0 := by
  have hp : p ≠ 0 := by omega
  have tri := trace_irreducible (p:=p) (a:=a) (b:=b)
  obtain ⟨x,y,ne⟩ := distinct_traces (a:=a) (b:=b) hp
  let T := traceField x
  let A := relativeRootField x x
  let B := relativeRootField x y
  have ax : A.restrictScalars ℚ = rootField x := relative_root_restrict hp x x (Or.inl rfl)
  have by' : B.restrictScalars ℚ = rootField y := relative_root_restrict hp x y (Or.inr ne)
  let eA : QF ≃ₐ[ℚ] A := (rootFieldEquiv x).trans (IntermediateField.equivOfEq ax.symm)
  let eB : QF ≃ₐ[ℚ] B := (rootFieldEquiv y).trans (IntermediateField.equivOfEq by'.symm)
  let conj := eA.symm.trans eB
  have ⟨four,disj,gen⟩ := octic_geometry tri hp octic x y ne
  have a2 := relative_root_degree tri hp x x (Or.inl rfl)
  have b2 := relative_root_degree tri hp x y (Or.inr ne)
  have div := GenusCompositumDiscriminant.closure_dvd A B disj gen a2 b2 conj
  have deq := NumberField.discr_eq_discr_of_algEquiv QF eA
  rw [← deq] at div
  have degreeM : 4 ≤ Module.finrank ℚ QF :=
    ((rootFieldEquiv x).toLinearEquiv.finrank_eq.trans (root_field_degree x)).ge
  have degL : 4 ≤ Module.finrank ℚ L := by omega
  have positive : 0 < β := by
    have bound := log_discriminant (p:=p) (a:=a) (b:=b)
    have small : 1/(16*Real.log (dedekindDiscriminantAbs QF)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have off : (β:ℂ) ≠ 1 := by intro h; exact hi.ne (by simpa using congrArg Complex.re h)
  have zQ := (GenusStarkCompletionGerm.xi_zero_iff QF (s:=(β:ℂ)) positive off).mp root
  have zA : analyticDedekindZeta A (β:ℂ) = 0 := (GenusStarkTowerZero.equiv_zeta eA off).symm.trans zQ
  letI : IsGalois ℚ L :=
    IsGalois.of_separable_splitting_field (Fact.out : Irreducible (Quartic p a b)).separable
  letI : IsGalois T L := IsGalois.tower_top_of_isGalois ℚ T L
  obtain ⟨C,_,ident⟩ := GenusStarkBiquadraticAPI.identity T L A B gen four a2 b2
  let fields : Fin 3 → IntermediateField T L := ![A,B,C]
  have series (s : ℂ) (hs : 1 < s.re) : dedekindZeta L s * dedekindZeta T s ^ 2 =
      ∏ i, dedekindZeta (fields i) s := by
    simpa [fields,Fin.prod_univ_three,mul_assoc] using ident s hs
  have zT := GenusStarkTowerZero.inherits T L fields series conj off zA
    (GenusStarkActualSimplicity.simple_under_quartic_cutoff QF L degreeM degL
      (closure_signature large box x).1 div lo hi)
  let f : T →ₐ[ℚ] QF := (rootFieldEquiv x).symm.toAlgHom.comp
    (IntermediateField.inclusion (trace_le_root hp x x (Or.inl rfl)))
  refine ⟨f.fieldRange, f.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans
    (trace_field_degree tri hp x), (GenusStarkTowerZero.equiv_zeta f.equivFieldRange off).symm.trans zT⟩

end GenusStarkOctic
#print axioms GenusStarkOctic.actual
