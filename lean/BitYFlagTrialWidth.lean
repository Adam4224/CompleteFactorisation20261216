module

public import BitYPublicReachedPhysical
import all BitPublicPivotCursor

@[expose] public section

/-! Bound the source debit's bit width when the caller is resumed
from its actual tail of guarded frames. A large tree budget granted
to the child does not enlarge the width of its source debit. -/
namespace BitYFlagTrial
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitYFlagPublic (Visit)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial trial_bound)
open BitAuxiliaryQuotation (cover quote)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
open BitYPivot (top top_rate levels le_high)
open FifthIncoming (fieldPrimes offsets)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
noncomputable section
variable {k N K own : ℕ} {run g : T} {X : ℕ→Type}

open BitAuxiliaryQuotation (unit fan child_grow)
open BitAuxiliaryPaidMounted (next_bound internal_bound childAllowance)
open BitYPivot (inverse_rate fan_rate)
open LateAuxiliarySchedule (charge)

def children (k N : ℕ) :=
  unit 0 N (mount k N) (top k N 0) * (2+fan N)^(BitAuxiliaryNumberSchedule.table k).length

def width (k N : ℕ) := (top k N 0 + ((N.size+1)*children k N)).size

theorem children_rate (late : 15≤k) (X : ℕ→Type) :
    Rate (charge k) (fun N (_ : X N)=>children k N) := by
  have c := Rate.c (X:=X)
  have s := Rate.bits (X:=X)
  have h := c 0
  have repeats : Rate 0 (fun N (_ : X N)=>FifthPrintedRawQuota.repeats N) :=
    (((c 2).left s).add (c 7)).mono (Eventually.of_forall fun _ _=>AuxiliaryPrintedWork.repeatsUpper _)
  have inv := inverse_rate late X
  have raw := ((c 4096).left (((c 128).left repeats).add repeats)).left inv
  have fanout := fan_rate X
  have candidate := fanout.mono (g:=fun N _=>RoutedSourceTransaction.candidateCap N)
    (Eventually.of_forall fun _ _=>Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have times := (h.widen inv.sign).add (raw.right ((top_rate late h).add h))
  have kid := candidate.left ((s.add (c 1)).left h)
  have work := (h.widen inv.sign).add (times.add (kid.widen inv.sign))
  exact work.right (((c 2).add fanout).pow (BitAuxiliaryNumberSchedule.table k).length)

theorem width_rate (late : 15≤k) (X : ℕ→Type) : Rate 0 (fun N (_ : X N)=>width k N) := by
  have a := children_rate late X
  exact (((top_rate late (Rate.c 0)).widen a.sign).add ((Rate.bits.add (Rate.c 1)).left a)).size

theorem child_room (C : Context) (same : C.S=mount k C.N)
    (fee : C.fee=0) (tick : C.tick=0) (hq : C.Q∈fieldPrimes C.S.height)
    (hr : C.r∈offsets C.S.height) {R : Frame} {child : Child C.N}
    (h : Mounted.Present C R child) : ∀ p t w, (child p t w).1≤children k C.N := by
  obtain ⟨rows,⟨before,tail⟩,rfl⟩ := h
  intro p t w
  let q := quote C.fee C.N C.S
  have sub : (Mounted.guarded C rows p t w).1 ≤ C.tick+childAllowance C.tick C.N C.S q rows :=
    next_bound C.rh C.grh C.tick C.S (Mounted.recur C rows) _ p t w
      (fun i z bits pos=>internal_bound _ _ _ _ _ _ _ _ _ _ _ _ hq hr
        (cover C.fee C.N C.S C.Q C.r hq hr rows) i z bits pos)
  refine sub.trans ?_
  unfold q
  rw [fee,tick,zero_add,same]
  rw [same] at tail
  have all : ∀ r∈rows,quote 0 C.N (mount k C.N) r≤top k C.N 0 := by
    intro r h
    have hh : r∈levels k C.N := by
      rw [levels,tail]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    exact le_high _ _ (List.mem_map.mpr ⟨r,hh,rfl⟩)
  apply (child_grow _ _ _ _ _ _ all).trans
  have len := congrArg List.length tail
  simp only [List.length_cons,List.length_append] at len
  have depth : rows.length ≤ (BitAuxiliaryNumberSchedule.table k).length := by
    have h := BitYSparse.aux_length k C.N
    omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) depth)

theorem once_width (C : Context) (same : C.S=mount k C.N)
    (fee : C.fee=0) (tick : C.tick=0) (hq : C.Q∈fieldPrimes C.S.height)
    (hr : C.r∈offsets C.S.height) {R : Frame} (mem : R∈C.S.first::C.S.tail)
    {m : Mode} (hp : 0 < m.prime) (le : m.prime≤R.parent) {child : Child C.N}
    (h : Mounted.Present C R child) (bits : List Bool) :
    (once C R m child bits).1.size≤width k C.N := by
  have run := trial_bound C.rh C.grh C.fee C.N C.S.height R.width C.S.base R.child _ m
    C.Q C.r C.F C.bad child bits (child_room C same fee tick hq hr h) hp hq hr
  have bound := cover C.fee C.N C.S C.Q C.r hq hr _ R mem m hp le
  have top' : quote C.fee C.N C.S R≤top k C.N 0 := by
    rw [same] at mem ⊢
    rw [fee]
    exact le_high _ _ (List.mem_map.mpr ⟨R,mem,rfl⟩)
  exact Nat.size_le_size (run.trans (Nat.add_le_add (bound.trans top')
    ((Nat.mul_le_mul_right _ (BitAuxiliaryPaidDrive.candidate_at_most _)).trans (Nat.one_mul _).le)))

end
end BitYFlagTrial
set_option linter.hashCommand false in
#print axioms BitYFlagTrial.once_width
