module

public import BitYFlagKernel
import all BitPublicPivotCursor

@[expose] public section

/-! Final reduction of the installed trial cost to the reached point
kernel. All metadata, rank, field and recursion-width bounds are
uniform over the original public visits. -/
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

noncomputable def Points (v : Visit k N) (F : T) (L : ℕ) :=
  letI := v.nz
  let xs := draws v.D
  let M := auxPrice N v.n v.m
  ∀ t (ht : RSchedule (mount k N) t) (i : Fin xs.length) a j,
    Call F (num i.val) a j → j≤M → ∀ ha : Fields.RField (v.m+2) (v.forms i) a,
    (∀ l : Fin (v.m+2+1), Call a (num l.val) (integer (v.forms i l)) M) →
    Kernel ⟨v.rh,v.grh,0,0,N,mount k N,(xs.get i).1,(xs.get i).2.1,
      v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩ L


variable {X : ℕ→Type}
theorem priceAt_rate (late : 15≤k) {K L : Cost X} (a : Rate 0 K) (b : Rate 0 L) :
    Rate 0 (fun N x=>priceAt k N (K N x) (L N x)) := by
  have c := Rate.c (X:=X)
  have s := Rate.bits (X:=X)
  have w : Rate 0 (fun N (_ : X N)=>Go.width k N) :=
    s.add (Rate.small (BitYPivot.aux_small k))
  have z := BitYFlagTrial.width_rate late X
  have m := ((((((c 8).left w).add s).add s).add a).add b).add z
  exact (setup_rate w).add ((((prefix_rate m).add (rank_rate m)).add ((c 200).left z)).add (c 1400))

theorem applies (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (v : Visit k N) (F : T) (L : ℕ), Points v F L →
      BitYFlagTrial.ReachedRequired entry v F (priceAt k N (auxPrice N v.n v.m) L) := by
  filter_upwards [BitYPivot.parameters late,BitYSparse.geometry_data late] with N schedule geom
  intro v F L point
  let _ := v.nz
  intro t ht i a j call le ha coef
  have h := point t ht i a j call le ha coef
  have support : ((draws v.D).get i).1∈FifthIncoming.fieldPrimes (mount k N).height ∧
      ((draws v.D).get i).2.1∈FifthIncoming.offsets (mount k N).height := by
    rw [BitAuxiliaryNumberSchedule.mount_value (NeZero.pos N)]
    exact actualSupport v.D i
  obtain ⟨dh,c⟩ := geom _ _ v.dn v.dm v.D (auxSlot v.D i)
  change 2*(v.m+2)≤N.size at dh
  have co (l : Fin (v.m+2+1)) : (v.forms i l).natAbs.size≤N.size := by
    rw [v.same i]
    exact Nat.size_le_size (c l)
  exact shaped (k:=k) (C:=⟨v.rh,v.grh,0,0,N,mount k N,((draws v.D).get i).1,((draws v.D).get i).2.1,
    v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩) rfl rfl rfl support.1 support.2 schedule (by change v.m+2≤N.size; omega)
    coef co h

theorem reached (late : 15≤k) (v : ∀ N,X N→Visit k N) (g : ∀ N,X N→T)
    (point : ∃ L : Cost X, Rate 0 L ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
      Points (v N x) (g N x) (L N x)) :
    ∃ o : Cost X, Rate 0 o ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,BitYFlagTrial.ReachedRequired
      YPrograms.code.BitAuxiliaryPaidTrial.trial (v N x) (g N x) (o N x) := by
  obtain ⟨L,l,point⟩ := point
  refine ⟨_,priceAt_rate late (BitYFlagPhysical.auxPrice_rate late v) l,?_⟩
  filter_upwards [applies late,point] with N e h
  exact fun x=>e _ _ _ (h x)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.reached
