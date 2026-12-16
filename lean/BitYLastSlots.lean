module

public import BitYPublicPlanAdapter
public import BitYPublicPreparers
public import BitYLastControl

@[expose] public section

/-! Revalidate absolute slot numbers and transport the result through
the equality of the computed and mathematical cutoffs. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYPublic (RKept RRows)
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open BitPublicFinalCursor (readSlotsWith)
open BitPrivateInitializedSlot (raw raw_eq)

noncomputable def validation :=
  (((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index
    2)).lam.lam.lam.app (index 2)).app ((index 0).app YPrograms.code.Unit.unit)).app ((index 2).app
    (index 0)).lam).lam.lam.lam.app (index 0)).app ((T.arg.mk T.nil.literal).lam.app ((index 2).app
    (index 0))).lam).app T.nil.literal.lam).lam.lam.app T.arg.lam).app ((YPrograms.code.LiteralReachedArchive.readSlots.app
    ((YPrograms.code.BitPrivateInitializedSlot.raw.app (index 3)).app (index 2))).app (index
    0)))

variable {k N : ℕ} [NeZero N] {v : T} {xs : List (ℕ×Records)}

private theorem cast_ok {r s : ℕ} (e : r=s)
    {u : Option (Returned r)} {z : T} (a : BitYPublic.Slots.Result r v u z) :
    BitYPublic.Slots.Result s v (u.map (cast (congrArg Returned e))) z := by
  subst s
  cases u <;> exact a

noncomputable def fee (k N l : ℕ) :=
  BitYPublic.Plan.rawCost k N + BitYPublic.Slots.price (raw k N) l + 300

theorem validate (hv : RKept xs v) (k N : ℕ) [NeZero N] (ρ : T) :
    ∃ z, Within validation (put [num k,num N,.nil,v] (curry 4 validation) ρ)
      z (fee k N xs.length) ∧
      BitYPublic.Slots.Result (LatePrivateCutoffs.raw k N) v (readSlotsWith k N xs) z := by
  let e := put [num k,num N,.nil,v] (curry 4 validation) ρ
  have a := BitYPublic.Plan.raw_run (idx 3 (num k) (env:=e) rfl) (idx 2 (num N) (env:=e) rfl)
  obtain ⟨z,t,r⟩ := BitYPublic.Slots.counted a (idx 0 v (env:=e) rfl) hv
  have w := cast_ok (raw_eq (Nat.pos_of_ne_zero (NeZero.ne N)) k) r
  change BitYPublic.Slots.Result _ v (readSlotsWith k N xs) z at w
  generalize hu : readSlotsWith k N xs = u at w ⊢
  cases u with
  | none =>
    change z = .nil at w
    subst z
    have h := within_eval% validation at e using [t]
    exact ⟨_,h.mono (by unfold fee; omega),rfl⟩
  | some log =>
    obtain ⟨rfl,hv'⟩ := w
    have h := within_eval% validation at e using [t]
    exact ⟨_,h.mono (by unfold fee; omega),rfl,hv'⟩

end
end BitYLast
#print axioms BitYLast.validate
