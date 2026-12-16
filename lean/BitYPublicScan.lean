module

public import BitYPublicScanStep

@[expose] public section

/-! A length-independent scan skeleton charging an attempted field once. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Scan

variable {N offset tick M K U : ℕ} {X A : Type} {R : Rel X} {on : Prop}
  {S : Rel A} {xs : List A} {v run ρ : T}
  {f : Fin xs.length → Pay (Outcome N X)}

def Attempts (on : Prop) (S : Rel A) (R : Rel X) (xs : List A)
    (f : Fin xs.length → Pay (Outcome N X)) (offset : ℕ) (run ρ : T)
    (K U : ℕ) := ∀ i x, S (xs.get i) x → ∀ bits q,
      Result on R K run
        (frame (state x (offset+i.val) bits) run (frame q (loop run) ρ))
        (f i bits) U

theorem loop_run (calls : Attempts on S R xs f offset run ρ K U)
    (hr : RL S xs v) (ht : Tick ρ tick)
    (le : xs.length*(tick+U) ≤ M) (lo : offset+xs.length ≤ M) (bits : List Bool) :
    Result on R (price xs.length M K) (loop run)
      (frame (state v offset bits) (loop run) ρ)
      (scan tick xs.length f bits) (xs.length*(tick+U)) := by
  induction xs generalizing v offset bits with
  | nil =>
    change v=.nil at hr
    subst v
    have a : Within .arg (frame (state .nil offset bits) (loop run) ρ)
        (state .nil offset bits) 2 := .arg
    refine ⟨_,_,a.left.no (Within.literal.mk (accept_run Within.literal a.right.right)),
      ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun _ => ?_⟩
    exact ⟨by simp [price],Nat.zero_le _⟩
  | cons d xs ih =>
    obtain ⟨x,v,rfl,hx,hv⟩ := hr
    obtain ⟨y,i,hi,hy,bd⟩ := calls ⟨0, Nat.zero_lt_succ _⟩ x hx bits
      (state (.pair x v) offset bits)
    rw [List.length_cons] at le lo
    have le' : xs.length*(tick+U) ≤ M :=
      (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans le
    have tailcalls : Attempts on S R xs (fun i => f i.succ) (offset+1) run ρ K U := by
      intro i t ht b q
      have a := calls i.succ t ht b q
      rw [Fin.val_succ,show offset+(i.val+1)=offset+1+i.val by omega] at a
      exact a
    have tail := ih tailcalls hv le' (by omega)
    change Result _ _ (price (xs.length+1) M K) _ _
      (scan tick (xs.length+1) f bits) ((xs.length+1)*(tick+U))
    rw [cons]
    obtain ⟨z,k,hz,hq,hk⟩ := step_run (r:=x) hy ht tail (fun o => (bd o).2) le (by omega) bits
    let e := frame (state (.pair x v) offset bits) (loop run) ρ
    have a : Within .arg e (state (.pair x v) offset bits) 2 := .arg
    have c := Within.app Within.lam (a.left.left.mk a.right) hi
    refine ⟨_,_,a.left.yes (Within.app .lam c hz),hq,fun o => ⟨?_,(hk o).2⟩⟩
    have fee := (hk o).1
    have head := (bd o).1
    unfold price round at *
    rw [Nat.succ_mul xs.length]
    omega

end Scan
end BitYPublic
#print axioms BitYPublic.Scan.loop_run
