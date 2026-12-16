module

public import BitGenusVerifiedHandoff
public import BitProbeWeighted
public import BitEllipticCMTrace

@[expose] public section

/-! The zero-free region supplies the uniform estimate for the actual probe fields. -/
namespace BitArithmeticReducedSources
open Filter FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open MainPrivateGenusLimit (Rough squareMapCard)
open NativeMixedLedger (FieldSlot)
open FairStoppedSuffix.Reader (uniform)
open scoped Classical Topology

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem numerical {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) :
    ∀ᶠ N : ℕ in atTop, ∀ odd : Odd N, Rough N → ∀ u v : ℕ, ∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    ∀ eq : u*v=N, u.Coprime (3*v) → ∀ n m : ℕ, n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀ (hmain : 4≤M (u*v)) (haux : 4≤fieldHeight k (u*v))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    let S := BitOrderedBaseSeed.seed (u*v) n (M (u*v)) (eq.symm ▸ odd) hmain
    let T := BitOrderedBaseSeed.seed (u*v) m (fieldHeight k (u*v)) (eq.symm ▸ odd) haux
    ∃ widths : ∀ i : FieldSlot (u*v).size,
      NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v),
    ∀ C d : ℕ, ∃ B : ℕ, ∀ L : ℕ, B≤L → (41013/524288:ℝ)/(squareMapCard (u*v):ℝ)≤
      uniform L (fun bits=>BitSeededSuccess.scoreRun
        (BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
          S T large jp env pool widths rh grh C d bits)) := by
  obtain ⟨c, hc, probe⟩ := BitProbeWeighted.sources region
  exact BitOrderedSeedSuccess.numerical late rh grh
    (BitGenusVerifiedHandoff.pointCount rh grh) EllipticEpsteinTarget.triplePrice_pos
    (BitVeluFamilyCompositeSource.target grh BitEllipticCMTrace.existence)
    hc probe

end BitArithmeticReducedSources

set_option linter.hashCommand false in
#print axioms BitArithmeticReducedSources.numerical
