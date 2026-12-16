module

public import NativeProbeOrderDiscriminant
public import Mathlib.Data.Nat.Size
public import NativeProbeInitializedSupply

@[expose] public section

/-! Astra 6.2. The printed integer precision, universal eventual analytic
width, and bounded probe-rejection budget on the actual odd-degree fields. -/
namespace NativeProbePrintedBudget

open NativeInitializedField NativeProbeParameters NativeProbeKummer PublicFieldSquares
open NumberField Polynomial Finset ProbePrintedWindow ProbeExactLOTransfer Filter
open scoped NumberField Classical Topology

def printedCount (nb d H : ℕ) : ℕ :=
  20*d*(ProbeClassAllowance.bits (2*H)+Nat.clog 2 (64*(nb+1))+1)

def proposalCap (nb d T k : ℕ) : ℕ :=
  nb^2*d*d.factorial*T^8*(1+ProbeClassAllowance.bits (64*k))

def HInteger (d D G : ℕ) : ℕ :=
  let x := NativeProbeOrderDiscriminant.ceilingSqrt G
  2^d*D^d*x*(1+ProbeClassAllowance.bits x)^(d-1)

def precisionInteger (nb d D G V : ℕ) : ℕ :=
  ProbePrintedWindow.precision nb d (HInteger d D G) (G^2*8^d*D^d) D G V

noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 14000

variable {N n : ℕ} (P : Proposal N n)

theorem exact_integer_precision (w : ℕ) :
    NativeProbeParameters.precision P w =
      precisionInteger N.size (n+2) (D P) (NativeProbeOrderDiscriminant.discriminantInteger P.g).natAbs (V P w) := by
  rw [← NativeProbeOrderDiscriminant.G_integer P]
  unfold NativeProbeParameters.precision precisionInteger HInteger H Delta
  rw [NativeProbeOrderDiscriminant.exact_ceiling P, show n+2-1=n+1 by omega]

theorem eventuallyWide (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {n : ℕ} (P : Proposal N n) (w : ℕ),
      ProbeEffectiveWindow.threshold c 2 ≤ NativeProbeParameters.precision P w := by
  let t := ProbeEffectiveWindow.threshold c 2
  filter_upwards [eventually_ge_atTop (2^t : ℕ)] with N h n P w
  have input : t ≤ N.size :=
    (Nat.lt_size.mpr h).le
  exact input.trans (precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)).2.1

theorem minus_one_class (odd : Odd (n+2)) :
    (QuotientGroup.mk (-1:P.Kˣ) : SquareClass P.K) ≠ 1 := by
  intro one
  obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff (-1:P.Kˣ)).mp one
  change z^2 = (-1 : P.Kˣ) at hz
  have eq : (z:P.K)^2=-1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
      using congrArg Units.val hz
  have p := congrArg (Algebra.norm ℚ) eq
  rw [map_pow,← map_one (algebraMap ℚ P.K),← map_neg,
    Algebra.norm_algebraMap,NativePrintedProbeBook.degreeK] at p
  rw [odd.neg_pow,one_pow] at p
  nlinarith only [p,sq_nonneg (Algebra.norm ℚ (z:P.K))]

theorem minus_one_supported :
    (QuotientGroup.mk (-1:P.Kˣ) : SquareClass P.K) ∈ Kept P := by
  intro v _
  have h := v.valuation_of_unit_mod_eq (K:=P.K) 2 (-1 : (𝓞 P.K)ˣ)
  have casts : Units.map (algebraMap (𝓞 P.K) P.K).toMonoidHom (-1 : (𝓞 P.K)ˣ) = (-1 : P.Kˣ) := by
    apply Units.ext
    simp
  rw [←casts]
  exact h

theorem any_odd_field_acceptance (odd : Odd (n+2)) (w : ℕ) {c : ℝ} (hc : 0 < c)
    (wide : ProbeEffectiveWindow.threshold c 2 ≤ NativeProbeParameters.precision P w)
    (β : Option ProbeExceptionalMass.Zero) (zero : RelativeZero)
    [Fact (Irreducible (quadratic (-1:P.Kˣ)))]
    (Stark : ∀ b : ProbeExceptionalMass.Zero, β=some b →
      1/(4*((n+2).factorial : ℝ)*Real.log ((NumberField.discr P.K).natAbs : ℝ)) ≤ 1-(b : ℝ))
    (LO : EndpointErrors (K:=P.K) (L:=Extension (-1:P.Kˣ)) c (NativeProbeParameters.precision P w) β zero) :
    let T := NativeProbeParameters.precision P w
    15/(32*((n+2 : ℕ) : ℝ)*((n+2).factorial : ℝ)*(T : ℝ)^8) ≤
      ((NativeProbeInitializedSupply.accepted P w).card : ℝ)/
        (ProbePopulation.trials (xNat T) (n+2)).card :=
  (NativeProbeInitializedSupply.single_class P w _ (minus_one_class P odd)
    (minus_one_supported P) hc wide β zero Stark LO).2.2

theorem exhaustion_bound (nb d T k : ℕ) (hd : 0 < d) (ht : 0 < T)
    {p : ℝ} (pu : p ≤ 1)
    (accept : 15/(32*(d:ℝ)*(d.factorial:ℝ)*(T:ℝ)^8) ≤ p) :
    (1-p)^proposalCap nb d T k ≤ Real.exp (-(15/32)*(nb:ℝ)^2) := by
  let B := proposalCap nb d T k
  have cp : (B : ℝ) = (nb:ℝ)^2*d*d.factorial*(T:ℝ)^8*(1+ProbeClassAllowance.bits (64*k)) := by
    simp only [B,proposalCap,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have base : 1-p ≤ Real.exp (-p) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
  have m := mul_le_mul_of_nonneg_left accept (show (0:ℝ) ≤ B by positivity)
  rw [cp] at m
  have denomination : (nb:ℝ)^2*d*d.factorial*(T:ℝ)^8*(1+ProbeClassAllowance.bits (64*k)) *
      (15/(32*(d:ℝ)*(d.factorial:ℝ)*(T:ℝ)^8)) =
      (15/32)*(nb:ℝ)^2*(1+ProbeClassAllowance.bits (64*k)) := by
    field_simp
  rw [denomination] at m
  have lo : (15/32)*(nb:ℝ)^2 ≤ (B:ℝ)*p := by
    rw [cp]
    exact (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans m
  calc
    _ ≤ (Real.exp (-p))^B := pow_le_pow_left₀ (sub_nonneg.mpr pu) base _
    _ = Real.exp (-(B:ℝ)*p) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [lo])

end
end NativeProbePrintedBudget
