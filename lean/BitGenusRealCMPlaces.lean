module

public import LPPStarkGeometry
public import LPPCMCoefficients

@[expose] public section

/-! Astra 6.2. Both unit lattices have rank one. Restricting a complex
place to the trace field doubles its weighted logarithm on real units. -/
noncomputable section
namespace BitGenusRealCMPlaces

open NumberField NumberField.InfinitePlace LPPActualPicard LPPWeilBox
open LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField LPPCMMajorOrder
open LPPCMCoefficients
open scoped Polynomial ComplexConjugate
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => TraceOrder a b
local notation "L" => QuarticField p a b

include R in
theorem trace_isReal (w : InfinitePlace F) : w.IsReal := by
  apply InfinitePlace.isReal_iff.mpr
  apply ComplexEmbedding.isReal_iff.mpr
  apply RingHom.ext
  intro x
  change conj ((w.embedding) x) = w.embedding x
  exact Complex.conj_eq_iff_im.mpr (LPPStarkGeometry.allReal R w.embedding.toRatAlgHom x)

include R in
theorem quartic_isComplex (w : InfinitePlace L) : w.IsComplex := by
  apply InfinitePlace.isComplex_iff.mpr
  intro h
  have e := RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp h) (pi p a b)
  change conj (w.embedding (pi p a b))=w.embedding (pi p a b) at e
  exact piNonreal R.large R.box w.embedding.toRatAlgHom (Complex.conj_eq_iff_im.mp e)

include R in
theorem trace_rank : Units.rank F=1 := by
  classical
  have zeros : nrComplexPlaces F=0 := by
    letI : IsEmpty {w : InfinitePlace F // w.IsComplex} :=
      ⟨fun w => (not_isComplex_iff_isReal.mpr (trace_isReal R w.val)) w.property⟩
    exact Fintype.card_of_isEmpty
  have h := card_add_two_mul_card_eq_rank F
  have e := card_eq_nrRealPlaces_add_nrComplexPlaces F
  rw [finrankTrace,zeros] at h
  rw [zeros] at e
  unfold Units.rank
  omega

include R in
theorem quartic_rank : Units.rank L=1 := by
  classical
  have zeros : nrRealPlaces L=0 := by
    letI : IsEmpty {w : InfinitePlace L // w.IsReal} :=
      ⟨fun w => (not_isReal_iff_isComplex.mpr (quartic_isComplex R w.val)) w.property⟩
    exact Fintype.card_of_isEmpty
  have h := card_add_two_mul_card_eq_rank L
  have e := card_eq_nrRealPlaces_add_nrComplexPlaces L
  rw [finrankQuartic,zeros] at h
  rw [zeros] at e
  unfold Units.rank
  omega

def restrictPlace (w : InfinitePlace L) : InfinitePlace F :=
  w.comap (traceEmbed R.large R.box R.regular).toRingHom

def embedUnits : (𝓞 F)ˣ→*(𝓞 L)ˣ := Units.map (integerEmbed R).toRingHom.toMonoidHom

theorem embedUnits_injective : Function.Injective (embedUnits R) := by
  intro u v h
  apply Units.ext
  apply RingOfIntegers.ext
  apply (traceEmbed R.large R.box R.regular).injective
  exact congrArg (fun z : (𝓞 L)ˣ => ((z:𝓞 L):L)) h

theorem weighted_log (w : InfinitePlace L) (u : (𝓞 F)ˣ) :
    (mult w:ℝ)*Real.log (w (embedUnits R u)) =
      2*((mult (restrictPlace R w):ℝ)*Real.log ((restrictPlace R w) u)) := by
  have real : mult (restrictPlace R w)=1 := by rw [mult,if_pos (trace_isReal R _)]
  have complex : mult w=2 := by rw [mult,if_neg (not_isReal_iff_isComplex.mpr (quartic_isComplex R w))]
  rw [real,complex,Nat.cast_one,Nat.cast_ofNat,one_mul]
  rfl

end BitGenusRealCMPlaces

set_option linter.hashCommand false in
#print axioms BitGenusRealCMPlaces.weighted_log
