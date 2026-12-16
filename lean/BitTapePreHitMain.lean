module

public import BitTapeQuotaBudget
import all BitSeededSuccess

@[expose] public section

/-! The main engine starts at the beginning of its own fresh word.
The preliminary branch receives a separate share of the attempts. -/
noncomputable section
namespace BitTape.PreHit.Main
open Filter Real IntegerInputScales
open BitTape.Compact (Stack)
open BitTape.Quota (engine Fits transfer)
open FairStoppedSuffix.Reader (uniform)
open BitSeededSuccess (scoreRun)
open BitDirectJoinedPaidAttempt (rough_reference pre)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (epsilon fieldHeight)
open MainPrivateGenusLimit (squareMapCard)
open private readyEventually from BitSeededSuccess
open scoped Classical Topology
set_option maxRecDepth 26000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
set_option autoImplicit false

theorem admissible {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
      16≤M N ∧ ∃ (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N)) (B : ℕ),
        ∀ L : ℕ, B≤L → (41013/524288:ℝ)/(squareMapCard N:ℝ)≤
          uniform L (fun w=>scoreRun (rough_reference k N rh grh env pool 0 0 w)) := by
  filter_upwards [BitArithmeticReducedSources.numerical late rh grh region,
    LateInputSeeds.live late rh,readyEventually late,
    FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 16,
    eventually_gt_atTop (1:ℕ)] with N lower live ready big gt
  intro composite good
  have np : ¬N.Prime := fun hp=>by
    have yes := (NativeLiteralPrimeTest.correct rh grh N).mpr hp
    simp [composite] at yes
  obtain ⟨⟨u,v,prod,hu,hv,nz,cop,_,_,_,_,_,_,_,_,large,env,pool⟩⟩ :=
    live gt good.1 good.2.1 np good.2.2.2
  subst N
  let _ := hu
  let _ := hv
  let _ := nz
  let r := ready good.2.1 large
  obtain ⟨_,paid⟩ := lower good.2.1 good.2.2.1 u v rfl cop
    (BitPublicAttempt.mainIndex (u*v)) (BitPublicAttempt.auxiliaryIndex k (u*v))
    (BitPublicAttempt.mainDegree_exact _) (BitPublicAttempt.auxiliaryDegree_exact _ _)
    r.2.2.1 r.2.2.2.1 large r.positiveBits env pool
  obtain ⟨B,bound⟩ := paid 0 0
  refine ⟨big,env,pool,B,?_⟩
  intro m enough
  refine (bound m enough).trans_eq ?_
  apply congrArg (uniform m)
  funext w
  rw [rough_reference,dite_eq_left (BitPublicAttempt.guard_iff.mpr r)]
  dsimp only
  rw [BitOrderedBaseSeed.main_value,BitOrderedBaseSeed.auxiliary_value]

variable {P : Engine} {R D : Draw.Block Stack} {k : ℕ}

def Budget (R : Draw.Block Stack) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false →
    BitInput.admissible N → 16 ≤ M N →
      ∀ (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N)),
        Fits R N k (rough_reference k N rh grh env pool 0 0)

def PreBudget (D : Draw.Block Stack) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false →
    ¬BitInput.admissible N → ∀ pos : 0<N, Fits D N k (pre rh grh N pos)

def Bound (P : Engine) (k : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false →
    (BitInput.admissible N → (41013/524288:ℝ)/(squareMapCard N:ℝ)/2 ≤ P.chance N k) ∧
    (¬BitInput.admissible N → (3/4:ℝ)/2 ≤ P.chance N k)

theorem lower (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) (rough : Budget R k rh grh) (prelim : PreBudget D k rh grh)
    (route : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false →
      (engine R).chance N k/2 ≤ P.chance N k ∧ (engine D).chance N k/2 ≤ P.chance N k) :
    Bound P k := by
  filter_upwards [route,rough,prelim,admissible late rh grh region,
    BitYProbability.inadmissible rh grh,eventually_gt_atTop (0:ℕ)] with N mix r d good bad pos
  intro test
  constructor
  · intro ha
    obtain ⟨big,env,pool,L,h⟩ := good test ha
    exact (div_le_div_of_nonneg_right (transfer h (r test ha big env pool))
      (by norm_num : (0:ℝ)≤2)).trans (mix test).1
  · intro ha
    exact (div_le_div_of_nonneg_right (transfer (bad pos test ha) (d test ha pos))
      (by norm_num : (0:ℝ)≤2)).trans (mix test).2

theorem wins (bound : ∃ᶠ k : ℕ in atTop, Bound P k) : P.Wins := by
  apply (bound.and_eventually (eventually_ge_atTop 15)).mono
  intro k hk
  refine ⟨hk.2,?_⟩
  have half := half_pos (BitYCutoff.e_pos k)
  filter_upwards [hk.1,MainPrivateGenusLimit.eventualCap half,
    LateInternalOverhead.polynomial _ 32 half (by norm_num) 0,eventually_gt_atTop (0:ℕ)]
    with N h genus big pos
  intro _ test
  rw [pow_zero,mul_one] at big
  let v := exp (epsilon k/2 * H N)
  have large : 32≤v := big
  have pv : 0<v := exp_pos _
  have eq : v*v = exp (epsilon k*H N) := by
    unfold v; rw [←exp_add];congr 1;ring
  refine ⟨1/(v*v),by positivity,?_,by rw [one_div_one_div,eq]⟩
  by_cases a : BitInput.admissible N
  · refine le_trans ?_ ((h test).1 a)
    have cp : 0<(squareMapCard N:ℝ) := Nat.cast_pos.mpr
      (MainPrivateGenusLimit.squareMapCard_positive pos)
    have cg : (squareMapCard N:ℝ)≤v := genus a.2.2.1
    rw [div_right_comm (41013/524288:ℝ) _ 2]
    apply (div_le_div_iff₀ (mul_pos pv pv) cp).mpr
    have t := mul_le_mul_of_nonneg_right large pv.le
    nlinarith only [t,cg,pv]
  · refine le_trans ?_ ((h test).2 a)
    apply (div_le_iff₀ (mul_pos pv pv)).mpr
    nlinarith only [large]

theorem sharp (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (one : P.gate.depth=1) (bound : ∃ᶠ k : ℕ in atTop, Bound P k) :
    DFS.Certified (Node.block P) ((64/9:ℝ)^(1/3:ℝ)) :=
  Engine.sharp (NativeLiteralPrimeTest.correct rh grh) one (wins bound)

end BitTape.PreHit.Main
#print axioms BitTape.PreHit.Main.admissible
#print axioms BitTape.PreHit.Main.lower
#print axioms BitTape.PreHit.Main.sharp
