module

public import NativeEulerWitness
public import NativePrimeNumericalSums
public import PhysicalFairSetupEpoch

@[expose] public section

/-! Astra 6.2. A conservative literal natural is sufficient for every
input, using only the explicit constants of the existing strip proof. -/
namespace NativeLiteralPrimeTest

open Real NativeSmallUnitPrime NativeEulerJacobi NativePrimeNumericalSums
open PhysicalProbeSourceLaw

def constant : ℕ := ((10:ℕ)^22)^5

def test (n : ℕ) : Bool := NativeEulerJacobi.test constant n

theorem cutoff {x : ℕ} (hx : constant≤x) :
    2*(5*D+2)*(x:ℝ)^(4/5:ℝ)≤x := by
  have xp : 0<(x:ℝ) := by
    exact Nat.cast_pos.mpr ((by norm_num [constant] : 0<constant).trans_le hx)
  have entry : (((10:ℝ)^22)^5)≤(x:ℝ) := by
    exact_mod_cast hx
  have first := Real.rpow_le_rpow (by positivity) entry (by norm_num : (0:ℝ)≤1/5)
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : (0:ℝ)≤(10:ℝ)^22),
    show ((5:ℕ):ℝ)*(1/5:ℝ)=1 by norm_num,Real.rpow_one] at first
  have amount : 2*(5*D+2)≤(10:ℝ)^22 := by norm_num [D]
  calc
    _ ≤ (x:ℝ)^(1/5:ℝ)*(x:ℝ)^(4/5:ℝ) := mul_le_mul_of_nonneg_right (amount.trans first)
          (Real.rpow_nonneg xp.le _)
    _ = _ := by rw [←Real.rpow_add xp,show ((1/5+4/5):ℝ)=1 by norm_num,Real.rpow_one]

theorem small_primes (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    SeparatingPrime constant :=
  next_at D (by norm_num [D]) (estimates rh grh) _ (by norm_num [constant]) (fun _=>cutoff)

theorem correct (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ n,test n=true ↔ n.Prime := by
  apply exact_of_witness
  intro n n2 no nc
  have np : 0<n := by omega
  letI : NeZero n := ⟨np.ne'⟩
  exact NativeEulerLiar.bound_at constant (small_primes rh grh) n np
    (by omega) (NativeEulerWitness.odd_composite n2 no nc)

open Filter Real Finset FifthWindowCase FifthIncoming FifthIncomingPublic
open OriginalPhysicalSetupSelected (Seeds)
open MainPrivateGenusLimit ActualFieldDegree AuxiliaryPrintedProfile AuxiliaryPrintedScales
open BalancedPrimeSquare NativeMixedLedger PhysicalNativeSetup PhysicalOriginalFactorMass
open PhysicalRationalEpochTape FifthOwnRationalPopulation IntegerInputScales
open OriginalRationalFieldCap PrivateVirtualUniform
open scoped Classical Topology

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct : ℝ} (tp : 0<ct)
    (lenstra : FastEllipticTargetOnly.TargetTriples ct) {c : ℝ} (cpos : 0<c) (source : Sources c)
    (reserve : ℚ) (rp : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → 0<u*v → ¬(u*v).Prime →
    ∀(n m : ℕ)(S : Seeds (u*v) n m)(dn : n+2=mainDegree (u*v)) (dm : m+2=degree d (u*v))
      (large : 64≤(u*v).size) (sp : 0<ShortScorePhysicalWidth.sigma (u*v)),
    1/(5*(squareMapCard (u*v):ℝ))≤PhysicalRationalEpochTape.J (n:=n) (m:=m) large sp test
      (pay S dn dm reserve (PhysicalFairSetupEpoch.sampler test (correct rh grh))) :=
  PhysicalFairSetupEpoch.original test (correct rh grh) rh grh lpp tp lenstra cpos source reserve rp

theorem completeProbability (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct : ℝ} (tp : 0<ct)
    (lenstra : FastEllipticTargetOnly.TargetTriples ct) {c : ℝ} (cpos : 0<c) (source : Sources c)
    (reserve : ℚ) (rp : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀p q,p*q^2=N → ∀h : Input p q,
    letI : Fact (2<p) := ⟨BalancedPrimeSquareEpoch.ppos h⟩
    letI : Fact (2<q^2) := ⟨BalancedPrimeSquareEpoch.qpos h⟩
    letI : NeZero (p*q^2) := ⟨(BalancedPrimeSquareEpoch.pos h).ne'⟩
    ∀(n m : ℕ)(S : Seeds (p*q^2) n m)(dn : n+2=mainDegree (p*q^2)) (dm : m+2=degree d (p*q^2))
      (large : 64≤(p*q^2).size) (sp : 0<ShortScorePhysicalWidth.sigma (p*q^2)),
    (1/960:ℝ)≤PhysicalRationalEpochTape.J (n:=n) (m:=m) large sp test
      (BalancedPrimeSquareFullEpoch.fullPay S dn dm reserve (PhysicalFairSetupEpoch.sampler test (correct rh grh))) :=
  PhysicalFairSetupEpoch.completeProbability test (correct rh grh) rh grh lpp tp lenstra cpos source reserve rp

end NativeLiteralPrimeTest
