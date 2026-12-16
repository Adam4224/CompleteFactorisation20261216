module

public import BalancedPrimeSquareFullEpoch
public import NativeProbeOperational
public import PhysicalRationalEpochRate

@[expose] public section

/-! Astra 6.2. Both the original rational field environment and the
bounded probe tree read fair bits. The success reserve pays for the
rational rejection cutoffs without reducing the displayed lower bounds. -/
noncomputable section
namespace PhysicalFairSetupEpoch
open Filter Real Finset FifthWindowCase FifthIncoming FifthIncomingPublic
open OriginalPhysicalSetupSelected (Seeds)
open MainPrivateGenusLimit ActualFieldDegree AuxiliaryPrintedProfile AuxiliaryPrintedScales
open BalancedPrimeSquare NativeMixedLedger PhysicalNativeSetup PhysicalOriginalFactorMass
open PhysicalProbeSourceLaw PhysicalRationalEpochTape FifthOwnRationalPopulation IntegerInputScales
open OriginalRationalFieldCap PrivateVirtualUniform
open scoped Classical Topology
set_option maxHeartbeats 6600000
set_option maxRecDepth 23000
set_option synthInstance.maxSize 6500

variable (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
def sampler : ProbeSampler := fun {N} P X xm=>
  { tape:=NativeProbeArrayBits.BitsTape P X xm
    finite:=inferInstance
    live:=by
      letI : Nonempty (NativeProbeLiteralTable.Tape P X xm):=(PhysicalBoundedProbeEpoch.sampler P X xm).live
      exact (NativeProbeArrayBits.unpack P X xm).nonempty
    run:=NativeProbeOperational.runBits test correct P X xm }

theorem pricedActual {c : ℝ} (cp : 0<c) (src : Sources c) :
    ∀ᶠ N : ℕ in atTop,priced (sampler test correct) N := by
  filter_upwards [PhysicalLiteralProbeSupply.actual cp src] with N each
  intro nz n m s dn dm a as su sa f fs ran len reserve pool xx xm _dr
  let bad:=fun t=>NativeProbeRejectionTable.Bad (NativeProbeIdealTable.Good pool xx xm) (NativeProbeLiteralTable.run pool xx xm t)
  change prob (fun t : NativeProbeArrayBits.BitsTape pool xx xm=>
    NativeProbeRejectionTable.Bad (NativeProbeIdealTable.Good pool xx xm) (NativeProbeOperational.runBits test correct pool xx xm t))≤1/64
  have same (t : NativeProbeArrayBits.BitsTape pool xx xm) :
      NativeProbeOperational.runBits test correct pool xx xm t=NativeProbeLiteralTable.run pool xx xm (NativeProbeArrayBits.unpack pool xx xm t) :=
    NativeProbeOperational.run_eq test correct pool xx xm _
  simp_rw [same]
  exact (NativeProbeArrayBits.uniform pool xx xm bad).le.trans (each n m s dn dm a as su sa ran len reserve)

theorem survival (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    0<envSize (FifthIncomingNormalization.M N) ∧ 0<envSize (height d N) ∧ (15/16:ℝ)≤totalLive N := by
  filter_upwards [PhysicalRationalEpochRate.geometry rh,tupleBudget 1 zero_lt_one,
    timeTop.eventually_ge_atTop (log 16)] with N geom debt scale
  have small : exp (-(H N))≤1/16 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((exp_log (by norm_num : (0:ℝ)<16)).symm.le.trans (exp_le_exp.mpr scale))
  change ((N.size:ℝ)+1)*(2*exp (-((N.size:ℝ)^2/16)))≤exp (-(1*H N)) at debt
  rw [one_mul] at debt
  have g:=geom.2.2.1
  change 1-((N.size:ℝ)+1)*(2*exp (-((N.size:ℝ)^2/16)))≤totalLive N at g
  exact ⟨geom.1,geom.2.1,by linarith only [g,debt,small]⟩

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct : ℝ} (tp : 0<ct)
    (lenstra : FastEllipticTargetOnly.TargetTriples ct) {c : ℝ} (cpos : 0<c) (source : Sources c)
    (reserve : ℚ) (rp : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → 0<u*v → ¬(u*v).Prime →
    ∀(n m : ℕ)(S : Seeds (u*v) n m)(dn : n+2=mainDegree (u*v)) (dm : m+2=degree d (u*v))
      (large : 64≤(u*v).size) (sp : 0<ShortScorePhysicalWidth.sigma (u*v)),
    1/(5*(squareMapCard (u*v):ℝ))≤PhysicalRationalEpochTape.J (n:=n) (m:=m) large sp test (pay S dn dm reserve (sampler test correct)) := by
  filter_upwards [PhysicalOriginalFactorMass.sharp rh grh lpp tp lenstra reserve rp (sampler test correct)
    (pricedActual test correct cpos source),survival rh] with N prev live
  intro odd rough u v hu hv nz eq cop pos nc n m S dn dm large sp
  subst N
  let K:ℝ:=squareMapCard (u*v)
  have kp : 0<K:=Nat.cast_pos.mpr (squareMapCard_positive pos)
  have law:=PhysicalRationalEpochRate.from_original large sp test correct live.1 live.2.1
    (by norm_num : (0:ℝ)≤15/16) (div_nonneg (by norm_num : (0:ℝ)≤441/2048) kp.le) live.2.2 _
    (prev odd rough u v rfl cop pos nc n m S dn dm large sp)
  calc _ = (1/5:ℝ)/K := by ring
       _ ≤ (15/16*(441/2048:ℝ))/K := div_le_div_of_nonneg_right (by norm_num) kp.le
       _ = (15/16:ℝ)*((441/2048:ℝ)/K) := by ring
       _ ≤ _ := law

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
    (1/960:ℝ)≤PhysicalRationalEpochTape.J (n:=n) (m:=m) large sp test (BalancedPrimeSquareFullEpoch.fullPay S dn dm reserve (sampler test correct)) := by
  filter_upwards [original test correct rh grh lpp tp lenstra cpos source reserve rp] with N prev
  intro p q eq h n m S dn dm large sp
  letI : Fact (2<p) := ⟨BalancedPrimeSquareEpoch.ppos h⟩
  letI : Fact (2<q^2) := ⟨BalancedPrimeSquareEpoch.qpos h⟩
  letI : NeZero (p*q^2) := ⟨(BalancedPrimeSquareEpoch.pos h).ne'⟩
  subst N
  obtain ⟨odd,cop,nc,bound⟩:=arithmetic h
  have pos:=BalancedPrimeSquareEpoch.pos h
  have kp : 0<(squareMapCard (p*q^2):ℝ):=Nat.cast_pos.mpr (squareMapCard_positive pos)
  have k1 : (squareMapCard (p*q^2):ℝ)≤192:=by exact_mod_cast bound
  have same : BalancedPrimeSquareFullEpoch.fullPay S dn dm reserve (sampler test correct)=
      pay S dn dm reserve (sampler test correct) :=
    funext (fun a=>funext (fun as=>BalancedPrimeSquareFullEpoch.samePay _ _ _ _ _ a as h))
  rw [same]
  apply le_trans _ (prev odd (rough h) p (q^2) rfl cop pos nc n m S dn dm large sp)
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) kp) (by linarith only [k1])
end PhysicalFairSetupEpoch
#print axioms PhysicalFairSetupEpoch.original
#print axioms PhysicalFairSetupEpoch.completeProbability
