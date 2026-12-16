module

public import BitYReconstructFieldAsk
public import BitYReconstructFieldFee
public import BitYReconstructFieldArchive

@[expose] public section

/-! Separate source debit bounds from evaluator costs. The proposal
limits the bit length of the coefficient sum. Only the bit length of
the final field debit is needed for the two archive scans. -/
noncomputable section
namespace BitYReconstruct.Field
open BitXCode BitYCost
open NativeMixedLedger (Archive Family FieldSlot)
open BitYFamily (slot)
open BitYReconstructArchive (Valid rows RIndex rowFee fieldArchiveWork)
open BitYPublic (RRecords)
open LiteralPublicOrder (Word)
open PrivateWordProduct (Records)
open NativeInitializedField (Proposal)
open LiteralPhysicalFieldData (low)
open BitPublicOrderClock (width Run)
open BitPublicBackendClock (fieldRun productsOn)
open BitPublicModularClock (answerRun unitTicks)
open BitArchiveProductCost (mass)
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {N k raw n A B K L U : ℕ}
variable {ar : Archive raw k} {F : Family N k} {ids : List ar.Row} {j : FieldSlot k}
variable {x t f answer ρ u v w y : T}

theorem mass_limit (xs : Word) (h : ∀ a∈xs, a.natAbs.size≤L) :
    (mass xs).size ≤ L+xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have u := h a (by simp)
    have v := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (a.natAbs+mass xs).size ≤ L+(xs.length+1)
    have b := BitYArithmetic.size_add a.natAbs (mass xs)
    omega

structure Limits (P : Proposal N n) (L : ℕ) : Prop where
  length : (low P).length ≤ L
  massSize : (mass (low P)).size ≤ L+L
  leading : width P.A ≤ L+1

theorem limits (pos : 1<N) (s : BitYFlag.Slot F j f K) (size : proposalFee N (F.level j) K ≤ L) :
    Limits (F.proposal j) L := by
  obtain ⟨a,b,c⟩ := proposal_bound pos s
  have len := b.trans size
  exact ⟨len,(mass_limit _ (fun v h => (c v h).trans size)).trans (Nat.add_le_add_left len _),
    Nat.succ_le_succ (a.trans size)⟩

def charge (A : ℕ) (P : Proposal N n) (rs : Records) (ar : Archive raw k) (ids : List ar.Row) :=
  BitYReconstruct.fieldFee A N (low P).length (mass (low P)) (width P.A)
    ids.length (rows ar+1) rs.length (uv A P rs).2 (result A P rs).2

theorem bounds (A : ℕ) (ar : Archive raw k) (F : Family N k) (ids : List ar.Row) (j : FieldSlot k)
    (fit : (fieldRun A ar F ids j).2.size ≤ B) :
    let P := F.proposal j
    let rs := ids.flatMap (ar.fieldRecord j)
    let b := (fieldRun A ar F ids j).2
    (uv A P rs).2≤b ∧ (result A P rs).2≤b ∧
    ids.length≤b ∧ rows ar+1≤b ∧ rs.length≤b ∧
    BitYReconstructArchive.fieldFee ar j ids+rowFee ar ≤ fieldArchiveWork k B*(b+1) := by
  let P := F.proposal j
  let rs := ids.flatMap (ar.fieldRecord j)
  let l := low P
  let b := (fieldRun A ar F ids j).2
  have eq : b = (uv A P rs).2+(result A P rs).2+unitTicks A N+
      256*(A+1)*(l.length+1)^4*((mass l).size+width P.A+1)^2+
      64*(A+1)*(ids.length+1)*(rows ar+1)+64*(A+1)*(rs.length+1) := rfl
  have h : 64*(A+1)*(ids.length+1)*(rows ar+1)+64*(A+1)*(rs.length+1) ≤ b := by omega
  exact ⟨show (uv A P rs).2≤b by omega,show (result A P rs).2≤b by omega,
    BitYReconstructArchive.field_limits (j:=j) h fit⟩

end BitYReconstruct.Field
#print axioms BitYReconstruct.Field.bounds
#print axioms BitYReconstruct.Field.limits
