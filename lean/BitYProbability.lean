module

public import BitArithmeticReducedSources
public import BitDirectJoinedPaidAttempt
import all BitJoinedAttempt
import all BitSeededSuccess

@[expose] public section

/-! Success on uniform finite words, before truncation by the machine
clock. The continuation receives the suffix after the realized preliminary
transcript. No bound on a continuation is needed in the inadmissible case. -/
namespace BitYProbability
open Filter FairStoppedSuffix FairStoppedSuffix.Reader
open BitSeededSuccess (scoreRun)
open BitDirectJoinedPaidAttempt (rough_reference reference pre pre_eq)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open MainPrivateGenusLimit (squareMapCard)
open private suffix_lower preliminary_mean quarter_debit from BitJoinedAttempt
open private readyEventually from BitSeededSuccess
open scoped Classical Topology

set_option maxRecDepth 26000
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 8500

/-- Any suffix guarantee bounded by one survives an early divisor return.
The guaranteed length is increased by the preliminary reader depth. -/
theorem reference_lower {k N C d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    {p : ℝ} (cap : p≤1) {B L : ℕ}
    (room : (PrintedSmallFactorCursor.reader rh grh N pos).depth+B≤L)
    (rough : ∀ m : ℕ, B ≤ m →
      p≤uniform m (fun w=>scoreRun (rough_reference k N rh grh env pool C d w))) :
    p≤uniform L (fun w=>scoreRun (reference k N rh grh env pool C d w)) := by
  let t := PrintedSmallFactorCursor.reader rh grh N pos
  let pay : Option (SmallFactorBranch.Divisor N) → List Bool → ℝ :=
    fun a w=>match a with
      | none=>scoreRun (rough_reference k N rh grh env pool C d w)
      | some _=>1
  have each : ∀ a m, B ≤ m → p≤uniform m (pay a) := by
    intro a m enough
    cases a with
    | none => exact rough m enough
    | some _ =>
      change p≤uniform m (fun _=>1)
      rwa [uniform_const]
  rw [← mean_const t p]
  refine (suffix_lower t B L (fun _=>p) pay room each).trans_eq ?_
  apply congrArg (uniform L)
  funext w
  rw [reference,dite_eq_left pos,PrintedSmallFactorNativeStages.actual,
    ← PrintedSmallFactorCursor.reader_eq]
  dsimp only [t]
  rcases (PrintedSmallFactorCursor.reader rh grh N pos).read w with _|⟨_|a,tail⟩ <;> rfl

/-- Probability on the ordered public seeds of the direct reference. -/
theorem admissible {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
      16≤M N ∧ ∃ (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N)) (B : ℕ),
        ∀ L : ℕ, B≤L → (41013/524288:ℝ)/(squareMapCard N:ℝ)≤
          uniform L (fun w=>scoreRun (reference k N rh grh env pool 0 0 w)) := by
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
  have pos : 0<u*v := by omega
  have kp : (1:ℝ)≤(squareMapCard (u*v):ℝ) := by
    exact_mod_cast MainPrivateGenusLimit.squareMapCard_positive pos
  obtain ⟨widths,paid⟩ := lower good.2.1 good.2.2.1 u v rfl cop
    (BitPublicAttempt.mainIndex (u*v)) (BitPublicAttempt.auxiliaryIndex k (u*v))
    (BitPublicAttempt.mainDegree_exact _) (BitPublicAttempt.auxiliaryDegree_exact _ _)
    r.2.2.1 r.2.2.2.1 large r.positiveBits env pool
  obtain ⟨B,bound⟩ := paid 0 0
  refine ⟨big,env,pool,(PrintedSmallFactorCursor.reader rh grh (u*v) pos).depth+B,fun L room=>?_⟩
  apply reference_lower rh grh pos env pool
    ((div_le_iff₀ (by linarith only [kp])).mpr (by linarith only [kp])) room
  intro m enough
  refine (bound m enough).trans_eq ?_
  apply congrArg (uniform m)
  funext w
  rw [rough_reference,dite_eq_left (BitPublicAttempt.guard_iff.mpr r)]
  dsimp only
  rw [BitOrderedBaseSeed.main_value,BitOrderedBaseSeed.auxiliary_value]

/-- At any sufficient word length, only divisor returns from the literal
preliminary cursor are credited. A miss receives zero regardless of the
behavior of the rest of the algorithm. -/
theorem preliminary_lower {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) {L : ℕ} (room : PrintedSmallFactorPreliminary.wordBits N≤L) :
    1-uniform (PrintedSmallFactorPreliminary.wordBits N) (fun w=>PrintedSmallFactorPreliminary.miss
      ((PrintedSmallFactorNativeStages.readInput rh grh N pos w).bind (fun z=>z.1))) ≤
      uniform L (fun w=>scoreRun (pre rh grh N pos w)) := by
  let t := PrintedSmallFactorCursor.reader rh grh N pos
  let good : Option (SmallFactorBranch.Divisor N)→ℝ := fun a=>1-PrintedSmallFactorPreliminary.miss a
  have complement (s : Reader (Option (SmallFactorBranch.Divisor N))) :
      s.mean good=1-s.mean PrintedSmallFactorPreliminary.miss := by
    induction s with
    | done _ => rfl
    | draw l r hl hr => simp only [mean,hl,hr]; ring
  rw [← preliminary_mean rh grh pos,← complement]
  have depth : t.depth+0≤L := (PrintedSmallFactorCursor.depth rh grh N pos).trans room
  refine (suffix_lower t 0 L good (fun a _=>good a) depth
    (fun a m _=>le_of_eq (uniform_const m (good a)).symm)).trans_eq ?_
  apply congrArg (uniform L)
  funext w
  rw [pre_eq,PrintedSmallFactorNativeStages.actual,← PrintedSmallFactorCursor.reader_eq]
  dsimp only [t]
  rcases (PrintedSmallFactorCursor.reader rh grh N pos).read w with _|⟨_|a,tail⟩
  · rfl
  · exact sub_self (1:ℝ)
  · exact sub_zero (1:ℝ)

theorem inadmissible (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ pos : 0<N, NativeLiteralPrimeTest.test N=false → ¬BitInput.admissible N →
      ∀ L : ℕ, PrintedSmallFactorPreliminary.wordBits N≤L →
        (3/4:ℝ)≤uniform L (fun w=>scoreRun (pre rh grh N pos w)) := by
  filter_upwards [BitEpochCostPreliminary.native_miss_of_dispatcher rh grh
    (ProbeTowerCoarseRecognition.sharpDispatcher rh
      (CantorPointCountFibres.publishedFibres (BitGenusVerifiedHandoff.pointCount rh grh)))]
      with N miss
  intro pos composite bad L room
  have loss := (miss pos composite bad).trans (quarter_debit N.size (Nat.size_pos.mpr pos))
  exact (show (3/4:ℝ)≤1-_ by linarith only [loss]).trans (preliminary_lower rh grh pos room)

end BitYProbability
set_option linter.hashCommand false in
#print axioms BitYProbability.admissible
set_option linter.hashCommand false in
#print axioms BitYProbability.inadmissible
