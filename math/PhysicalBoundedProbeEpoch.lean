module

public import PhysicalOriginalFactorMass
public import PhysicalLiteralProbeSupply

@[expose] public section

/-! Astra 6.2. Original main/auxiliary field sampling, the bounded probe
experiment and the actual screened factoring continuation on rough inputs. -/
noncomputable section
namespace PhysicalBoundedProbeEpoch
open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedProfile AuxiliaryPrintedScales ActualFieldDegree
open PhysicalOriginalFactorMass PhysicalProbeSourceLaw PhysicalNativeSetup
open OriginalPhysicalSetupSelected (Seeds)
open MainPrivateGenusLimit NativeMixedLedger
open BalancedPrimeSquare
open scoped Classical Topology
set_option maxHeartbeats 4700000
set_option maxRecDepth 17000
set_option synthInstance.maxSize 6000

def sampler : ProbeSampler := fun {N} P X xm=>
  { tape:=NativeProbeLiteralTable.Tape P X xm
    finite:=inferInstance
    live:=by
      haveI (j : FieldSlot P.k) : Nonempty (NativeProbeLiteralTable.FieldTape P X xm j) :=
        NativeProbeLiteralField.tape_live (NativeProbeIdealTable.proposal P X xm j) (NativeProbeIdealTable.width P j)
      exact inferInstance
    run:=NativeProbeLiteralTable.run P X xm }

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct : ℝ} (tp : 0<ct)
    (lenstra : FastEllipticTargetOnly.TargetTriples ct) {c : ℝ} (cpos : 0<c) (source : Sources c)
    (reserve : ℚ) (rp : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → 0<u*v → ¬(u*v).Prime →
    ∀(n m : ℕ)(S : Seeds (u*v) n m)(dn : n+2=mainDegree (u*v)) (dm : m+2=degree d (u*v))
      (large : 64≤(u*v).size) (sp : 0<ShortScorePhysicalWidth.sigma (u*v)),
    1/(5*(squareMapCard (u*v):ℝ))≤PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp (pay S dn dm reserve sampler) := by
  apply PhysicalOriginalFactorMass.fromTarget rh grh lpp tp lenstra reserve rp
  filter_upwards [PhysicalLiteralProbeSupply.actual cpos source] with N h
  exact h

theorem balanced (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct : ℝ} (tp : 0<ct)
    (lenstra : FastEllipticTargetOnly.TargetTriples ct) {c : ℝ} (cpos : 0<c) (source : Sources c)
    (reserve : ℚ) (rp : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀p q,p*q^2=N → ∀h : Input p q,
    letI : Fact (2<p) := ⟨BalancedPrimeSquareEpoch.ppos h⟩
    letI : Fact (2<q^2) := ⟨BalancedPrimeSquareEpoch.qpos h⟩
    letI : NeZero (p*q^2) := ⟨(BalancedPrimeSquareEpoch.pos h).ne'⟩
    ∀(n m : ℕ)(S : Seeds (p*q^2) n m)(dn : n+2=mainDegree (p*q^2)) (dm : m+2=degree d (p*q^2))
      (large : 64≤(p*q^2).size) (sp : 0<ShortScorePhysicalWidth.sigma (p*q^2)),
    (1/960:ℝ)≤PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp (pay S dn dm reserve sampler) := by
  filter_upwards [original rh grh lpp tp lenstra cpos source reserve rp] with N joint
  intro p q eq h
  subst N
  letI : Fact (2<p) := ⟨BalancedPrimeSquareEpoch.ppos h⟩
  letI : Fact (2<q^2) := ⟨BalancedPrimeSquareEpoch.qpos h⟩
  letI : NeZero (p*q^2) := ⟨(BalancedPrimeSquareEpoch.pos h).ne'⟩
  obtain ⟨odd,cop,nc,bound⟩:=arithmetic h
  intro n m S dn dm big sp
  have pos:=BalancedPrimeSquareEpoch.pos h
  have k0 : 0<(squareMapCard (p*q^2):ℝ):=Nat.cast_pos.mpr (squareMapCard_positive pos)
  have k1 : (squareMapCard (p*q^2):ℝ)≤192:=by exact_mod_cast bound
  apply le_trans _ (joint odd (rough h) p (q^2) rfl cop pos nc n m S dn dm big sp)
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) k0) (by linarith only [k1])
end PhysicalBoundedProbeEpoch
#print axioms PhysicalBoundedProbeEpoch.original
#print axioms PhysicalBoundedProbeEpoch.balanced
