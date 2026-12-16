module

public import PhysicalProbeSourceLaw
public import Mathlib.Data.Nat.Size
public import AuxiliaryExecutedHeight
public import MainActualDescentDepth

@[expose] public section

/-! Astra 6.2. All width arguments in the probe precision are bounded
before revealing any of the private or public search addresses. -/
noncomputable section
namespace PhysicalPrintedProbeWidths
open Filter FifthWindowCase MainRoutedSchedule MainActualDescentDepth NativeReturnedBox
open AuxiliaryPrintedFieldSupply AuxiliaryExecutedFrame AuxiliaryPrintedProfile
open NativeMixedLedger
open scoped Classical Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private theorem tree (N b : ℕ) (hi : firstBits N≤b)
    (cut : ∀e,baseBits N≤e → e≤firstBits N → step N e≤e) (h : ℕ) :
    ∀e,baseBits N≤e → e≤firstBits N → treeWidth N h e≤2^(2*b) := by
  induction h with
  | zero => intro e _ _;exact Nat.zero_le _
  | succ h ih =>
    intro e lo high
    have ex:=high.trans hi
    have bx : boxBits e (baseBits N)≤2*b := by unfold boxBits;omega
    exact max_le (Nat.pow_le_pow_right (by decide) bx) (ih _ (le_max_left _ _) ((cut e lo high).trans high))

private theorem auxList (N : ℕ) (geo : ∀R∈table,AuxiliaryExecutedFrame.width R N≤N)
    (rows : List Row) (ok : ∀R∈rows,R∈table) : NativeAuxiliaryBox.assumedWidth N rows≤N := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    exact max_le (geo r (ok r (List.mem_cons_self))) (ih (fun s hs=>ok s (List.mem_cons_of_mem _ hs)))

theorem widths : ∀ᶠ N : ℕ in atTop,∀{k : ℕ} (j : FieldSlot k),
    NativeMixedPrepared.Family.width (N:=N) j≤2^(2*N.size) := by
  filter_upwards [RoutedExecutedChildren.levels,MainActualDescentDepth.starts,
    OriginalMainRootedResidual.printedStep,MainRoutedMarked.nonzeroRoute,AuxiliaryExecutedHeight.geometry,
    eventually_ge_atTop (1:ℕ)] with N levels upper cut early aux pos
  have top : topBits N≤N.size:=(Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have cut' (e) (lo : baseBits N≤e) (up : e≤firstBits N) : step N e≤e:=(cut e lo up).2.2.1
  intro k j
  cases j with
  | none =>
    change mainWidth N≤_
    unfold mainWidth
    apply Finset.sup_le
    intro j _
    obtain ⟨lo,hi,_⟩:=levels j
    have base:=lo.trans (hi.trans upper)
    have s : levelBits N (route j)≤N.size:=by
      by_cases i : j.val<3
      · exact (early j i).2.2.2.trans top
      · rw [RoutedExecutedChildren.topRoute j i,levelBits];exact top
    have width : boxBits (levelBits N (route j)) (baseBits N)≤2*N.size:=by unfold boxBits;omega
    exact max_le (Nat.pow_le_pow_right (by decide) width) (tree N N.size upper cut' N.size.size _ lo hi)
  | some j =>
    have geom (r) (hr : r∈table) : AuxiliaryExecutedFrame.width r N≤N:=by
      have x:=(aux.2 r hr).2
      have y:=AuxiliaryExecutedHeight.heightLe pos
      omega
    have inTable (r : Row) (hr : r∈first::rest) : r∈table:=by
      rcases List.mem_cons.mp hr with eq|mem
      · exact eq.symm ▸ profile.1
      · exact (profile.2.2.2.2.2 _ mem).1
    exact (auxList N geom _ inTable).trans ((Nat.lt_size_self N).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
end PhysicalPrintedProbeWidths
#print axioms PhysicalPrintedProbeWidths.widths
