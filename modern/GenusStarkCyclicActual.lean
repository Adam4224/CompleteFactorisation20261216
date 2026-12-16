module
public import GenusStarkCases
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import GenusCyclicCyclotomicDescent
import GenusStarkActualSimplicity
import GenusStarkTowerZero
import GenusWeilConjugateGeometry
@[expose] public section

/-! Astra 6.2. The genuine cyclic Stark descent on the literal quartic.
No nonvanishing hypothesis for Dirichlet L-functions is used. -/
namespace GenusStarkCyclicActual
open RiemannJensen NumberField
open scoped Topology Cyclotomic

def CyclotomicEmbedding (K : Type) [Field K] [NumberField K] : Prop :=
  IsGalois ℚ K → IsCyclic (K ≃ₐ[ℚ] K) →
    ∃ (n : ℕ) (_ : NeZero n) (F : IntermediateField ℚ (CyclotomicField n ℚ)),
      Nonempty (K ≃ₐ[ℚ] F)

set_option backward.isDefEq.respectTransparency false in
theorem cyclic (K : Type) [Field K] [NumberField K]
    (four : Module.finrank ℚ K = 4) (imaginary : InfinitePlace.nrRealPlaces K = 0)
    (embedding : CyclotomicEmbedding K) :
    GenusStarkCases.CyclicDescent K := by
  intro normal cycle β lo hi root
  let : IsGalois ℚ K := normal
  let : IsCyclic (K ≃ₐ[ℚ] K) := cycle
  have logBound := GenusStarkActualSimplicity.log_discriminant K four.ge
  have ln : 0 < Real.log (dedekindDiscriminantAbs K) := by linarith
  have zLo : 0 < β := by
    have small : 1/(16*Real.log (dedekindDiscriminantAbs K)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have wider : 1-1/(4*Real.log (dedekindDiscriminantAbs K)) ≤ β := by
    have h : 1/(16*Real.log (dedekindDiscriminantAbs K)) ≤
        1/(4*Real.log (dedekindDiscriminantAbs K)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have offR := hi.ne
  have off : (β:ℂ) ≠ 1 := by exact_mod_cast offR
  have zK := (GenusStarkCompletionGerm.xi_zero_iff K (s:=(β:ℂ)) zLo off).mp root
  have dK := GenusStarkActualSimplicity.simple K four.ge imaginary wider hi zK
  obtain ⟨n, nPos, F, ⟨e⟩⟩ := embedding normal cycle
  letI : NeZero n := nPos
  let L := CyclotomicField n ℚ
  let A : Algebra ℚ L := CyclotomicField.instAlgebra _ _ _
  let B : Algebra ℚ L := DivisionRing.toRatAlgebra
  have hA : @IsCyclotomicExtension {n} ℚ L _ _ A := inferInstance
  have ab : A = B := Subsingleton.elim _ _
  letI hB : @IsCyclotomicExtension {n} ℚ L _ _ B := ab ▸ hA
  let : IsGalois ℚ F := IsGalois.of_algEquiv e
  let : IsCyclic (F ≃ₐ[ℚ] F) := e.autCongr.isCyclic.mp cycle
  have dF : Module.finrank ℚ F = 4 := e.toLinearEquiv.finrank_eq.symm.trans four
  have germ : analyticDedekindZeta K =ᶠ[𝓝 (β:ℂ)] analyticDedekindZeta F := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show (β:ℂ) ∈ ({1}ᶜ : Set ℂ) from off)] with s hs
    exact GenusStarkTowerZero.equiv_zeta e hs
  have zF := germ.self_of_nhds.symm.trans zK
  have sF : deriv (analyticDedekindZeta F) (β:ℂ) ≠ 0 := germ.deriv_eq ▸ dK
  obtain ⟨U, u2, zU⟩ := GenusCyclicCyclotomicDescent.inherits n (CyclotomicField n ℚ) F dF offR zF sF
  let eU := U.equivMap e.symm.toAlgHom
  exact ⟨_,eU.toLinearEquiv.finrank_eq.symm.trans u2,
    (GenusStarkTowerZero.equiv_zeta eU off).symm.trans zU⟩

theorem actual {p : ℕ} {a b : ℤ} [Fact (Irreducible (GenusWeilQuartic.Quartic p a b))]
    (large : 8100 ≤ p) (box : GenusWeilQuartic.InBox p a b)
    (embedding : CyclotomicEmbedding (GenusWeilQuartic.QuarticField p a b))
    {β : ℝ} (lo : 1-1/(16*Real.log (dedekindDiscriminantAbs (GenusWeilQuartic.QuarticField p a b))) ≤ β)
    (hi : β < 1) (root : entireDedekindXi (GenusWeilQuartic.QuarticField p a b) (β:ℂ) = 0) :
    ∃ S : IntermediateField ℚ (GenusWeilQuartic.QuarticField p a b),
      Module.finrank ℚ S = 2 ∧ analyticDedekindZeta S (β:ℂ) = 0 := by
  have hp : p ≠ 0 := by omega
  obtain ⟨x,_,_⟩ := GenusWeilConjugateGeometry.distinct_traces (a:=a) (b:=b) hp
  have four : Module.finrank ℚ (GenusWeilQuartic.QuarticField p a b) = 4 :=
    (GenusWeilConjugateGeometry.rootFieldEquiv x).toLinearEquiv.finrank_eq.trans
      (GenusWeilConjugateGeometry.root_field_degree x)
  exact GenusStarkCases.actual large box (cyclic _ four (GenusWeilQuartic.signature large box).1 embedding) lo hi root

end GenusStarkCyclicActual

#print axioms GenusStarkCyclicActual.actual
