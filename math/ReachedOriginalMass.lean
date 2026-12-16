module

public import LateOpenedEpoch
public import ReachedProductMeanDraft
import all LatePrivateArray

@[expose] public section

/-! Astra 6.2. Rewrite the original success mass in the order used at
the caller. Only the public book depends on the preceding source book.
The private classes keep their original uniform weights. -/
noncomputable section
namespace ReachedOriginalMass
open ReachedProductMeanDraft PrivateVirtualUniform KalaiCompositeRow KalaiCompositeHalving
open LateAddressedSlots KalaiPhysicalPrivateRow KalaiClassLaw KalaiOuterAcceptance
open MainPrivatePostQuota
open private physical_uniform from LatePrivateArray
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 8000

private theorem weighted {A : Type*} [Fintype A] (f : A→ℝ) :
    (∑a,(1/(Fintype.card A:ℝ))*f a) = avg f := by
  rw [←Finset.mul_sum,avg]
  ring

theorem swap {A B : Type*} [Fintype A] [Fintype B] (p : A→B→ℝ) :
    avg (fun a=>avg (p a))=avg (fun b=>avg (fun a=>p a b)) := by
  rw [←avg_prod p, ←avg_prod (fun b a=>p a b)]
  exact avg_equiv (Equiv.prodComm A B) (fun z : B×A=>p z.2 z.1)

private theorem event_swap {X Y : Type*} (x x' : Fintype X) (y y' : Fintype Y) (p : X→Y→Prop) :
    @avg X x (fun a=>@prob Y y (p a))=@avg Y y' (fun b=>@prob X x' (fun a=>p a b)) := by
  cases Subsingleton.elim x x'
  cases Subsingleton.elim y y'
  letI := x
  letI := y
  exact swap (fun a b=>indicator (p a b))

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m)
local notation "R" => LatePrivateCutoffs.raw k (u*v)

def success (b : LateOpenedEpoch.Pre A) (I : Classes u v) (t : Fin R→Classes u v) :=
  prob (fun z : LateOpenedEpoch.Toss A b =>
    (execute (LateOpenedEpoch.post A b z) A.limits (tapes A.source b) I t).isSome)

theorem original : LateOpenedEpoch.factorMass A =
    avg (fun b : LateOpenedEpoch.Pre A => avg (fun t : Fin (R+1)→Classes u v =>
      success A b (t 0) (fun i=>t i.succ))) := by
  simp only [LateOpenedEpoch.factorMass,LatePrivateArray.physicalWeight,PublicReachedCoinLaw.weight,
    physical_uniform,weighted]
  apply congrArg avg
  funext b
  unfold success
  exact event_swap _ _ _ _ (fun (z : LateOpenedEpoch.Toss A b) (t : Fin (R+1)→Classes u v) =>
    (execute (LateOpenedEpoch.post A b z) A.limits (tapes A.source b) (t 0) (fun i=>t i.succ)).isSome)

end ReachedOriginalMass
set_option linter.hashCommand false in
#print axioms ReachedOriginalMass.original
