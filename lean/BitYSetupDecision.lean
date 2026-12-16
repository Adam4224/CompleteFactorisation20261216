module

public import BitYSetupScreen

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open BitXCode (index)
namespace Field
open BitYFeasible BitYPre
open BitYMetadata (Signed)
open MainParentChildIncidences (tapeForm)
namespace Guard


variable {x y : Input → T} {test : Input → Prop} [∀ s, Decidable (test s)]
    {a b : Input → ℕ}

theorem branch (c : Fast input weight (fun s => .bit (decide (test s))))
    (u : Fast input weight x) (v : Fast input weight y) :
    Fast input weight (fun s => if test s then x s else y s) := by
  obtain ⟨p,_,hp,h⟩ := c
  obtain ⟨q,_,hq,k⟩ := u
  obtain ⟨r,_,hr,l⟩ := v
  refine ⟨.branch p r q,_,(hp.add (hr.max hq)).add (.const 1),?_⟩
  intro s t
  simpa only [decide_eq_true_eq] using bool_branch (h s t) (l s t) (k s t)

theorem rem (u : Num input weight a) (v : Num input weight b) :
    Num input weight (fun s => a s % b s) := by
  refine ⟨u.width.mono (fun s => Nat.size_le_size (Nat.mod_le _ _)),?_⟩
  obtain ⟨p,_,hp,h⟩ := u.fast
  obtain ⟨q,_,hq,k⟩ := v.fast
  have fee : Small weight (fun s => BitYArithmetic.divCost (a s) (b s)+31) := by
    unfold BitYArithmetic.divCost
    exact (u.width.mul (((Small.const 159).mul (v.width.mono fun _ => min_le_right _ _)).add (.const 192))).add (.const 31)
  exact ⟨.app (.app modCode p) q,_,(hp.add hq).add fee,fun s t => mod_apply (h s t) (k s t)⟩

theorem factor_fast (u : Num input weight a) : Fast input weight (fun s => factor (a s)) :=
  (Fast.const (.tag 2)).pair (u.fast.pair (Fast.const (.pair .nil .nil)))

theorem screen_fast (u : Num input weight a) (step : Fast input weight x) :
    Fast input weight (fun s => screen s.N (a s) (x s)) :=
  branch ((u.gcd modN).eq_test (.const 1)) step
    (branch (u.eq_test (.const 0)) (.const failed) (factor_fast (u.gcd modN)))

theorem reject_fast (u : Num input weight a) :
    Fast input weight (fun s => reject s.N (a s)) :=
  branch ((rem modN u).eq_test (.const 0))
    (branch ((Num.const 2).le_test u)
      (branch ((u.add (.const 1)).le_test modN) (factor_fast u) (.const failed)) (.const failed))
    (.const failed)

theorem stage : Fast input weight lastStage :=
  screen_fast (modulus.val (modulus.cast lead))
    (screen_fast (modulus.val deriv_fast)
      ((Fast.const (.tag 1)).pair (fn_fast.pair (.const .nil))))

theorem fast : Fast input weight decision :=
  screen_fast (modulus.val (modulus.nat arg_Q))
    (branch missing (.const failed) (branch (gcd.eq_test (.const 1)) stage (reject_fast gcd)))

end Guard
end Field
end
end BitYSetup
#print axioms BitYSetup.Field.Guard.fast
