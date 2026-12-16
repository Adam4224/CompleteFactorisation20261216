module

public import BitGenusWittValuation
public import BitGenusCurveDescent
public import LPPNativeDeligneConditions

@[expose] public section

/-! A single Witt embedding for the entire family of polarized lattices.
With its valuation on ℂ, the CM type is exactly the set on which the
actual codifferent generator has positive imaginary part. -/
noncomputable section
namespace BitGenusWittCM
open BitGenusWittValuation BitGenusCurveDescent CantorPointCountField
open LPPActualPicard LPPNativeDeligneConditions LPPWeilBox LPPWeilFieldModel
open LPPWeilRootPairing LPPWeilGaloisQuartic LPPWeilPairPlaces LPPWeilPrimePlace
open LPPQuarticRealSubfield LPPPhysicalCMValuation LPPPositiveCMPlace LPPPositiveCMType
open NumberField Cardinal
open scoped NumberField Cardinal ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

theorem imaginary (R : Regular p a b) (e : QuarticField p a b →ₐ[ℚ] ℂ) :
    (e (eta R.large R.box R.regular)).re = 0 := by
  rw [etaExact]
  simp only [map_mul,map_sub,map_ofNat,map_intCast,sigma,map_add,
    complexConjugate R.large R.box R.regular,Complex.mul_im,Complex.mul_re,Complex.sub_im,
    Complex.sub_re,Complex.add_im,Complex.add_re,Complex.conj_im,Complex.conj_re,
    Complex.intCast_re,Complex.intCast_im,show (2:ℂ).re=(2:ℝ) from rfl,
    show (2:ℂ).im=(0:ℝ) from rfl]
  ring

theorem above (C : CMChoice R) : C.place.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
  ext n
  have h := valueBelowOne C.place (n : 𝓞 (Splitting p a b))
  rw [show ((n : 𝓞 (Splitting p a b)) : Splitting p a b) = (n : Splitting p a b) from
    map_intCast _ _] at h
  change (n : 𝓞 (Splitting p a b)) ∈ C.place.asIdeal ↔ _
  rw [← h,Ideal.mem_span_singleton]
  exact C.map_p n

def sign (C : CMChoice R) (z : Roots p a b) : ℝ :=
  (C.embedding (rootEmbed z (eta R.large R.box R.regular))).im

theorem opposite (C : CMChoice R) (p0 : p ≠ 0) (z : Roots p a b) :
    sign C (partner p0 z) = - sign C z := by
  have formula (w : Roots p a b) : sign C w =
      (2*(2*(C.embedding w.val).re)-(a:ℝ))*(2*(C.embedding w.val).im) := by
    simpa only [sign,AlgHom.comp_apply,rootEmbedPi] using
      etaImaginary R.large R.box R.regular (C.embedding.comp (rootEmbed w))
  rw [formula, formula, partnerComplex R.large R.box, Complex.conj_re, Complex.conj_im]
  ring

theorem oriented (C : CMChoice R) (prime : p.Prime) (ord : ¬(p:ℤ)∣b) (z : Roots p a b) :
    integerRoot z ∈ C.place.asIdeal ↔ 0 < sign C z := by
  have pos (w : Roots p a b) (hw : C.place.valuation (Splitting p a b) w.val < 1)
      (hs : 0 < sign C w) :
      (integerRoot w ∈ C.place.asIdeal ↔ 0 < sign C w) ∧
      (integerRoot (partner prime.ne_zero w) ∈ C.place.asIdeal ↔
        0 < sign C (partner prime.ne_zero w)) := by
    have m := (valueBelowOne C.place (integerRoot w)).mp hw
    have neg : integerRoot (partner prime.ne_zero w) ∉ C.place.asIdeal := by
      rcases residuePair prime.ne_zero ord C.place.asIdeal C.place.isPrime (above C) w with h|h
      · exact h.2
      · exact (h.1 m).elim
    exact ⟨iff_of_true m hs, iff_of_false neg (by rw [opposite]; exact not_lt.mpr (neg_nonpos.mpr hs.le))⟩
  have high := pos C.high C.high_small C.high_oriented
  have low := pos C.low C.low_small C.low_oriented
  have diff : C.low ≠ C.high := by
    intro eq
    have h := C.separate
    rw [eq] at h
    exact (lt_irrefl _ h)
  have other : C.low ≠ partner prime.ne_zero C.high := by
    intro eq
    have h := C.separate
    rw [eq,partnerComplex R.large R.box,Complex.conj_re] at h
    exact (lt_irrefl _ h)
  rcases rootExhaust R.large R.box R.regular prime.ne_zero diff other z with rfl|rfl|rfl|rfl
  · exact high.1
  · exact high.2
  · exact low.1
  · exact low.2

variable [Fact p.Prime]

structure Common (R : Regular p a b) where
  choice : CMChoice R
  place : Compatible p (Closure p) choice.embedding.toRingHom choice.place.asIdeal
  positive : ∀ e : QuarticField p a b →ₐ[ℚ] ℂ,
    place.V.valuation (e (pi p a b)) < 1 ↔ 0 < (e (eta R.large R.box R.regular)).im
  units : (Finset.univ.filter (fun z : Roots p a b =>
    place.V.valuation (choice.embedding z.val) = 1)).card = 2

theorem common (R : Regular p a b) (ord : ¬(p:ℤ)∣b) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) :
    Nonempty (Common R) := by
  let : IsGalois ℚ (Splitting p a b) :=
    IsGalois.of_separable_splitting_field (LPPWeilIrreducible.actual R.large R.box R.regular).separable
  have small : #(Closure p) ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max (Ext p) (Closure p)).trans (max_le mk_le_aleph0 le_rfl)
  obtain ⟨C⟩ := actualCMChoice R reg Fact.out ord
  obtain ⟨D⟩ := exists_compatible p (Closure p) small C.embedding.toRingHom C.place.asIdeal
    C.place.isPrime (above C)
  have val (z : Roots p a b) : D.V.valuation (C.embedding z.val) ≤ 1 ∧
      (D.V.valuation (C.embedding z.val) < 1 ↔ integerRoot z ∈ C.place.asIdeal) :=
    D.integers (integerRoot z)
  refine ⟨⟨C,D,?_,?_⟩⟩
  · intro e
    obtain ⟨z,rfl⟩ := factorsThrough R.large R.box R.regular C.embedding e
    rw [AlgHom.comp_apply, rootEmbedPi]
    exact (val z).2.trans (oriented C Fact.out ord z)
  · refine Eq.trans (congrArg Finset.card ?_) C.unit_count
    apply Finset.filter_congr
    intro z _
    have hv : C.place.valuation (Splitting p a b) z.val ≤ 1 := C.place.valuation_le_one (integerRoot z)
    apply not_iff_not.mp
    exact (val z).1.lt_iff_ne.symm.trans (((val z).2.trans
      (valueBelowOne C.place (integerRoot z)).symm).trans hv.lt_iff_ne)

end BitGenusWittCM
set_option linter.hashCommand false in
#print axioms BitGenusWittCM.common
