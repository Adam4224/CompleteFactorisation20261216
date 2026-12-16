module

public import BitYFlagReportBind
import all BitPublicPivotCursor

@[expose] public section

/-! The report trees used by this trial do not furnish a GCD input.
The emitted factor check on either report takes constant time,
including noncanonical trees admitted by the record relation. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitYFlagTrial (width once_width ReachedVisits)
open FifthIncoming (fieldPrimes offsets)
open BitYFlagPublic (Visit)
open BitYFlagPhysical (auxPrice)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
variable {C : Context} {R : Frame} {m : Mode} {child : Child C.N} {u g : T}
  {W K L H N : ℕ}

open BitYPublic.Transaction (RReport)
open FifthPrintedGateWiring (Report)
open BitAuxiliaryPaidReport (report)
open BitPrivatePointInput (reportedFactor)

theorem no_gcd {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {fee target x : ℕ}
    {a : Report} {bits tail : List Bool}
    (hit : (report rh grh fee N target x bits).2=some (a,tail)) : a.gcdInput=none := by
  simp only [report] at hit
  split at hit
  · obtain ⟨⟨tree,s⟩,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    rfl
  · cases Option.some.inj hit
    rfl

theorem empty_lookup {x y : T} (u : Within A ρ x i) (t : Within B ρ y j)
    (empty : y.right.left=.nil) :
    Within (.app (.app YPrograms.code.BitPrivatePointInput.reportedFactor A) B)
      ρ .nil (i+j+100) := by
  cases y with
  | nil =>
    have z := within_eval% (T.app (.app YPrograms.code.BitPrivatePointInput.reportedFactor A) B)
      at ρ using [u,t]
    exact z.mono (by omega)
  | pair v y =>
    cases y with
    | nil =>
      have z := within_eval% (T.app (.app YPrograms.code.BitPrivatePointInput.reportedFactor A) B)
        at ρ using [u,t]
      exact z.mono (by omega)
    | pair a b =>
      change a=.nil at empty
      subst a
      have z := within_eval% (T.app (.app YPrograms.code.BitPrivatePointInput.reportedFactor A) B)
        at ρ using [u,t]
      exact z.mono (by omega)

theorem reported_counted {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {fee target x : ℕ}
    {a : Report} {bits tail : List Bool} {v : T}
    (hit : (report rh grh fee N target x bits).2=some (a,tail))
    (rep : RReport a v) (u : Within A ρ (num N) i) (t : Within B ρ v j) :
    reportedFactor N a=none ∧
    Within (.app (.app YPrograms.code.BitPrivatePointInput.reportedFactor A) B)
      ρ .nil (i+j+100) := by
  have e := no_gcd hit
  have h := rep.2.1
  rw [e] at h
  refine ⟨?_,empty_lookup u t h⟩
  unfold reportedFactor
  rw [e]

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.reported_counted
