module

public import BitYFlagGateKernel
import all BitPublicPivotCursor

@[expose] public section

/-! Reachability provides the polynomial bad-prime determinant width
and the field supports for the commit allowance. No fee is charged for
a skipped child. -/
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


open RoughReachedSetupData (numbers_exact)
open LateOpenedFamilyBudget (levels)

theorem joint_reports (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (v : Visit k N) (F : T) (L : ℕ),
      Prepared N (extent (reportSpan k N)) L → PartsReports v F (jointPrice k N L) := by
  filter_upwards [Commit.supported late,BitYSparse.geometry_data late] with N fits geom
  intro v F L prep
  let _ := v.nz
  intro t ht i a j call le ha coef
  have support : ((draws v.D).get i).1∈FifthIncoming.fieldPrimes (mount k N).height ∧
      ((draws v.D).get i).2.1∈FifthIncoming.offsets (mount k N).height := by
    rw [BitAuxiliaryNumberSchedule.mount_value (NeZero.pos N)]
    exact actualSupport v.D i
  let C : Context := ⟨v.rh,v.grh,0,0,N,mount k N,((draws v.D).get i).1,
    ((draws v.D).get i).2.1,v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩
  have bad : (v.a (auxSlot v.D i)).bad.natAbs.size≤N.size^3+1 := by
    obtain ⟨dh,c⟩ := geom _ _ v.dn v.dm v.D (auxSlot v.D i)
    have d : levels v.n v.m (auxSlot v.D i)+2≤N.size := by omega
    rw [v.known _,(numbers_exact (v.D.P _) _).1]
    have q := Nat.size_le_size (NativeProbeDeterminantHeight.native_D_size
      (v.D.P _) v.D.large d c)
    rw [Nat.size_pow] at q
    exact q
  exact kernel_paid (k:=k) (C:=C) rfl (fits C rfl rfl support.1 support.2) bad prep

theorem paid_reports {X : ℕ→Type} (late : 15≤k) (v : ∀ N,X N→Visit k N) (g : ∀ N,X N→T)
    {l : Cost X} (h : Rate 0 l)
    (prep : ∀ᶠ N : ℕ in atTop,∀ x : X N,Prepared N (extent (reportSpan k N)) (l N x)) :
    ∃ L : Cost X, Rate 0 L ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
      PartsReports (v N x) (g N x) (L N x) := by
  refine ⟨_,joint_rate late h,?_⟩
  filter_upwards [joint_reports late,prep] with N e r
  exact fun x=>e _ _ _ (r x)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.paid_reports
