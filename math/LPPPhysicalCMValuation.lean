module

public import LPPPositiveCMPlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

/-! Astra 6.2. Actual discrete valuation for the positive CM type.
It is the valuation of the verified integral prime above p. -/
noncomputable section
namespace LPPPhysicalCMValuation
open Polynomial LPPWeilBox LPPWeilFieldModel LPPWeilRootPairing LPPWeilGaloisQuartic
open LPPQuarticRealSubfield LPPPositiveCMType LPPWeilPrimePlace LPPPositiveCMPlace
open IsDedekindDomain
open scoped Polynomial NumberField
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

instance splitNumberField (p : ℕ) (a b : ℤ) : NumberField (Splitting p a b) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem valueBelowOne {p : ℕ} {a b : ℤ}
    (v : HeightOneSpectrum (𝓞 (Splitting p a b))) (x : 𝓞 (Splitting p a b)) :
    v.valuation (Splitting p a b) (x:Splitting p a b)<1 ↔ x∈v.asIdeal := by
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap,v.valuation_lt_one_iff_dvd,
    Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

theorem valueOne {p : ℕ} {a b : ℤ}
    (v : HeightOneSpectrum (𝓞 (Splitting p a b))) (x : 𝓞 (Splitting p a b))
    (h : x∉v.asIdeal) : v.valuation (Splitting p a b) (x:Splitting p a b)=1 :=
  le_antisymm (v.valuation_le_one x) (not_lt.mp (fun hv=>h ((valueBelowOne v x).mp hv)))

theorem positiveCMValuation {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (r2 : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (prime : p.Prime) (ord : ¬(p:ℤ)∣b) :
    ∃(f : Splitting p a b→ₐ[ℚ]ℂ) (x y : Roots p a b)
      (v : HeightOneSpectrum (𝓞 (Splitting p a b))),
      (∀n : ℤ,v.valuation (Splitting p a b) (n:Splitting p a b)<1 ↔ (p:ℤ)∣n) ∧
      v.valuation (Splitting p a b) (x:Splitting p a b)<1 ∧ v.valuation (Splitting p a b) (y:Splitting p a b)<1 ∧
      v.valuation (Splitting p a b) (partner prime.ne_zero x:Splitting p a b)=1 ∧
      v.valuation (Splitting p a b) (partner prime.ne_zero y:Splitting p a b)=1 ∧
      0<(f (rootEmbed x (eta large box r1))).im ∧
      0<(f (rootEmbed y (eta large box r1))).im ∧ (f y).re<(f x).re := by
  let E := Splitting p a b
  let O := NumberField.RingOfIntegers E
  obtain ⟨f,x,y,P,primeP,liesOver,xP,yP,mX,mY,ex,ey,xy⟩ :=
    positivePhysicalPlace large box r1 r2 prime ord
  have pMem : (p:O)∈P := by
    change (p:ℤ)∈P.comap (algebraMap ℤ (Integers p a b))
    rw [liesOver]
    exact Ideal.mem_span_singleton_self _
  have neBot : P≠⊥ := by
    intro h
    have zero : (p : Integers p a b) = 0 := Ideal.mem_bot.mp (h ▸ pMem)
    exact prime.ne_zero (Nat.cast_eq_zero.mp zero)
  let v : HeightOneSpectrum O := ⟨P,primeP,neBot⟩
  have above (n : ℤ) : v.valuation E (n:E)<1 ↔ (p:ℤ)∣n := by
    have high := valueBelowOne v (n:O)
    change v.valuation E (((n:O):E))<1 ↔ (n:O)∈P at high
    rw [show ((n:O):E)=(n:E) from map_intCast _ _] at high
    rw [high]
    change n∈P.comap (algebraMap ℤ (Integers p a b)) ↔ _
    rw [liesOver]
    exact Ideal.mem_span_singleton
  exact ⟨f,x,y,v,above,(valueBelowOne v (integerRoot x)).mpr xP,
    (valueBelowOne v (integerRoot y)).mpr yP,valueOne v (integerRoot (partner prime.ne_zero x)) mX,
    valueOne v (integerRoot (partner prime.ne_zero y)) mY,ex,ey,xy⟩

end LPPPhysicalCMValuation
#print axioms LPPPhysicalCMValuation.positiveCMValuation
