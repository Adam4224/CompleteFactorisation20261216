module

public import BitTapeQuotaTransfer
public import BitTapeEngineSufficient

@[expose] public section

/-! Sufficient on-time success at the printed coefficient. A producer
has only two work obligations, for the preliminary split and the joined
admissible attempt. Its work tapes may be dirty on exit. -/
noncomputable section
namespace BitTape.Quota
open BitTape.Compact (Stack)
open Filter Real IntegerInputScales
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (epsilon fieldHeight)
open MainPrivateGenusLimit (squareMapCard)
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 32000
variable {B : Draw.Block Stack} {k : ℕ}

def Budget (B : Draw.Block Stack) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
    (BitInput.admissible N → 16 ≤ M N →
      ∀ (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)),
        Fits B N k (BitDirectJoinedPaidAttempt.reference k N rh grh env pool 0 0)) ∧
    (¬BitInput.admissible N → ∀ pos : 0 < N,
        Fits B N k (BitDirectJoinedPaidAttempt.pre rh grh N pos))

theorem lower (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) (budget : Budget B k rh grh) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false →
      (if BitInput.admissible N then (41013/524288:ℝ)/(squareMapCard N:ℝ) else 3/4)
        ≤ (engine B).chance N k := by
  filter_upwards [budget,BitYProbability.admissible late rh grh region,
    BitYProbability.inadmissible rh grh,eventually_gt_atTop (0:ℕ)] with N work good bad pos
  intro test
  split
  · next ha =>
    obtain ⟨big,env,pool,L,h⟩ := good test ha
    exact transfer h ((work test).1 ha big env pool)
  · next ha => exact transfer (bad pos test ha) ((work test).2 ha pos)

theorem wins (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree)
    (budget : ∃ᶠ k : ℕ in atTop, Budget B k rh grh) : (engine B).Wins := by
  apply (budget.and_eventually (eventually_ge_atTop 15)).mono
  intro k hk
  refine ⟨hk.2,?_⟩
  have floor := lower hk.2 rh grh region hk.1
  have half := half_pos (BitYCutoff.e_pos k)
  filter_upwards [floor,MainPrivateGenusLimit.eventualCap half,
    LateInternalOverhead.polynomial _ 16 half (by norm_num) 0,eventually_gt_atTop (0:ℕ)]
    with N h genus big pos
  intro _ test
  rw [pow_zero,mul_one] at big
  let z := exp (epsilon k/2 * H N)
  have zbig : 16≤z := big
  have zp : 0 < z := exp_pos _
  have eq : z*z = exp (epsilon k*H N) := by
    unfold z; rw [←exp_add];congr 1;ring
  refine ⟨1/(z*z),by positivity,?_,by rw [one_div_one_div,eq]⟩
  apply le_trans _ (h test)
  split
  next ok =>
    have cp : 0<(squareMapCard N:ℝ) := Nat.cast_pos.mpr
      (MainPrivateGenusLimit.squareMapCard_positive pos)
    have cg : (squareMapCard N:ℝ)≤z := genus ok.2.2.1
    apply (div_le_div_iff₀ (mul_pos zp zp) cp).mpr
    have t := mul_le_mul_of_nonneg_right zbig zp.le
    nlinarith only [t,cg,zp]
  next =>
    apply (div_le_iff₀ (mul_pos zp zp)).mpr
    nlinarith only [zbig]

theorem sharp (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree)
    (budget : ∃ᶠ k : ℕ in atTop, Budget B k rh grh) :
    DFS.Certified (Node.block (engine B)) ((64/9:ℝ)^(1/3:ℝ)) :=
  Engine.sharp (NativeLiteralPrimeTest.correct rh grh) rfl (wins rh grh region budget)

end BitTape.Quota
#print axioms BitTape.Quota.sharp
