module

public import BitYFlagGateComposed
public import BitYFlagGateSlope
public import BitYPublicCommitUse
import all BitPublicPivotCursor

@[expose] public section

/-! Combine an accepted pair of reports with the child calls on the
actual remaining suffix and commit the result. We pass the frame
membership proof to the commit receipt to preserve its candidate fee. -/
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


open BitYPublic.Transaction (Request RReport)
open BitPrivatePointInput (rawTest)
open BitYFlagGates (actual total aCall)
open BitYSparse (AuxFits auxBits)
open FifthPrintedGateWiring (Report)

def Prepared (N M L : ℕ) :=
  ∀ (p : Request), p.N=N → p.y≤p.N → p.bad.natAbs.size≤p.N.size^3+1 →
  ∀ (v : ℕ×ℕ), v.1.size+v.2.size≤M → ∀ (s : Report) (y : T),
    BitYSparse.GoodReport (3*p.N.size+1) s → RReport s y → Children.Ready p v s y L

def childPrice (k N L : ℕ) :=
  Commit.allowance k N (Children.price N (reportSpan k N) L)

def jointPrice (k N L : ℕ) := total k N (reportSpan k N) (childPrice k N L)

theorem joint_rate {X : ℕ→Type} {l : Cost X} (late : 15≤k) (h : Rate 0 l) :
    Rate 0 (fun N x=>jointPrice k N (l N x)) :=
  BitYFlagGates.total_rate late (reportSpan_rate late X)
    (Commit.allowance_rate k (Children.price_rate (reportSpan_rate late X) h))

theorem kernel_paid (same : C.S=mount k C.N)
    (fits : AuxFits C.S C.Q C.r (auxBits k C.N) (C.S.first::C.S.tail))
    (hb : C.bad.natAbs.size≤C.N.size^3+1)
    (prep : Prepared C.N (extent (reportSpan k C.N)) L) :
    PartsKernel k C (jointPrice k C.N L) := by
  intro R mem t rt m hp le u hu child g H hc present bits ρ xs rank tail hit p e vec got ok ready
  have member : R∈BitYPivot.levels k C.N := by
    rw [BitYPivot.levels,←same]
    exact mem
  have base : C.S.base = (mount k C.N).base := by rw [same]
  refine BitYFlagGates.parts p vec e tail ready.2.2.1 base
    (BitYFlagPaid.child_le member) ?_
  intro a w _ _ z rep _ d s rest _ y rs good _ width
  have coord := ready.2.2.2.2.1
  have room := prep p rfl ready.1 hb vec (by omega) s y good rs
  obtain ⟨f,i,j,out,make,run,r,cost⟩ :=
    Children.descend_run p vec (p.scope e vec) rs good (K:=H) hc room rest
  let work := BitAuxiliaryPaidReport.descend p.y (p.N.size+1) p.bad p.child vec s
  change (work rest).1.size≤reportSpan k C.N at width
  have cap := cost.trans (Nat.add_le_add_right
    (Children.price_mono (N:=p.N) width (le_refl L)) _)
  exact Commit.use (p:=m.prime) (b:=p.alg vec) (v:=vec) (bits:=rest) (H:=H)
    same fits present rep rs make ⟨run,r⟩ cap (push y aCall d.gate)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.kernel_paid
