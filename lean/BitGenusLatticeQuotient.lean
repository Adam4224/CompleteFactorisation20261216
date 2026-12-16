module

public import BitGenusLatticeTraces
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section

/-! Compute the integral Frobenius cokernels at both signs. These are the
two group orders needed for the degree-two divisor argument. -/
noncomputable section
namespace BitGenusLatticeQuotient
open LPPActualPicard LPPNativeDeligne LPPDeligneFrobenius LPPWeilBox LPPInvertibleLattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 800000

theorem index {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (f : Module.End ℤ M) (pos : 0 < f.det) :
    (Nat.card (M ⧸ LinearMap.range f) : ℤ) = f.det := by
  have inj : Function.Injective f := LinearMap.ker_eq_bot.mp
    (not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr pos.ne'))
  let e := LinearEquiv.ofInjective f inj
  have size : f.det.natAbs = Nat.card (M ⧸ LinearMap.range f) :=
    Submodule.natAbs_det_equiv (LinearMap.range f) e
  rw [← size,Int.natCast_natAbs,abs_of_pos pos]

variable {p : ℕ} {a b : ℤ}

theorem positive (large : 8100 ≤ p) (box : InBox p a b) : 0 < orderValue p a b := by
  have bound := boxReal box
  have s := rootScale_ge large
  have sq := Real.sq_sqrt (Nat.cast_nonneg p : 0 ≤ (p:ℝ))
  have h : (a:ℝ) ≤ (p:ℝ)/2 := by
    nlinarith only [le_trans (le_abs_self _) bound.1,s,sq,
      mul_nonneg (sub_nonneg.mpr s) (Real.sqrt_nonneg (p:ℝ))]
  have big : (8100:ℝ) ≤ p := by exact_mod_cast large
  have c : (0:ℝ) < ((p:ℝ)+1)^2 - (a:ℝ)*(p+1) + b := by
    nlinarith only [big,bound.2.1,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (p:ℝ)+1)]
  unfold orderValue
  exact_mod_cast c

abbrev Points (I : Pairs p a b) (s : ℤ) := I.1.ideal ⧸ LinearMap.range
  (algebraMap ℤ (Module.End ℤ I.1.ideal) s - frobeniusI p a b I.1.ideal)

theorem value (R : Regular p a b) (I : Pairs p a b) (s : ℤ)
    (pos : 0 < (weilPolynomial p a b).eval s) :
    (Nat.card (Points I s) : ℤ) = (weilPolynomial p a b).eval s := by
  have free := freeRankFour R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let : Module.Free ℤ I.1.ideal := free.1
  let : Module.Finite ℤ I.1.ideal := free.2.1
  have h : (frobeniusI p a b I.1.ideal).charpoly = weilPolynomial p a b :=
    (LinearMap.charpoly_toMatrix _ (latticeBasis R I)).symm.trans (integral_charpoly R I)
  rw [← h,LinearMap.eval_charpoly] at pos ⊢
  exact index _ pos

theorem orders (R : Regular p a b) (I : Pairs p a b) :
    (Nat.card (Points I 1) : ℤ) = orderValue p a b ∧
    (Nat.card (Points I (-1)) : ℤ) = orderValue p (-a) b := by
  have neg : InBox p (-a) b := by
    obtain ⟨lo,hi,odd,rest⟩ := R.box
    exact ⟨neg_le_neg hi, by omega, odd.neg, rest⟩
  have minus : (weilPolynomial p a b).eval (-1) = orderValue p (-a) b := by
    simp [weilPolynomial,orderValue]
    ring
  exact ⟨(value R I 1 (by rw [evalOne]; exact positive R.large R.box)).trans (evalOne p a b),
    (value R I (-1) (by rw [minus]; exact positive R.large neg)).trans minus⟩

end BitGenusLatticeQuotient
set_option linter.hashCommand false in
#print axioms BitGenusLatticeQuotient.orders
