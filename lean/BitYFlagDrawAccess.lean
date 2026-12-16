module

public import BitYFlagDraw

@[expose] public section

/-! Generic price and correctness of the proposal and its coefficient closure. -/
namespace BitYFlag
open BitXCode BitYCost
open NativeMixedLedger (Family FieldSlot)
open BitYSetup (RSeed)
open BitYProbeCount (RProposal RNumbers FinCalls)
open BitYFamily (I Q slot Lookups)
open LateOpenedProbePayoff (Data)
open LateOpenedFamilyBudget (levels)
open NativeLateMainJointLaw (Tape)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open BitPublicResidentField (family)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000
noncomputable section

open BitYSparseCode (push idx)
open BitYBaseCalls (Coefficients)
open BitYProbeCount (evaluation_unique)
open LateOpenedFieldColumns (ofDraw)
open FifthIncoming (fieldPrimes offsets)
variable {N n k m H C K : ℕ} {d x y t b u : T}

theorem apply_unique {f x y z : T} (h : Apply f x y) (g : Apply f x z) : y=z :=
  evaluation_unique (h.run (Eval.literal (ρ:=.nil)) .literal)
    (g.run .literal .literal)

theorem draw_bound {S : Seed N n H} {z : Tape}
    (hq : z.1.1∈fieldPrimes H) (hr : z.1.2∈offsets H)
    (hs : RSeed N n H S x) (seed : Coefficients N n x) (ht : RTape z t) (ρ : T) :
    ∃ v, Within drawBody (push (drawArg n x t) drawBody ρ) v (buildFee N n z.1.1 z.1.2) ∧
      RProposal N n (ofDraw S z hq hr) v ∧
      ∀ i : Fin (n+2+1),Call v.right.right.left (num i.val)
        (integer ((ofDraw S z hq hr).base i)) (BitYBaseCalls.fee N n z.1.1 z.1.2+60) := by
  obtain ⟨v,hv,a⟩ := draw_paid seed ht ρ
  obtain ⟨u,hu,r⟩ := draw_exact (hq:=hq) (hr:=hr) hs ht ρ
  have eq := evaluation_unique hu hv.value
  subst u
  refine ⟨v,hv,r,?_⟩
  intro i
  obtain ⟨_,ev,rfl⟩ := r.2.2.1 i _ rfl
  obtain ⟨y,hy⟩ := a i
  rw [←apply_unique hy.value ev]
  exact hy

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.draw_bound
