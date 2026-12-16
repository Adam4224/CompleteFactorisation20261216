module

public import BitYFlagPaidAdapter
public import BitYPivotSchedule
import all BitCantorPaidTreeBound

@[expose] public section

/-! The reported allowance dominates the two packet counts. Its own
binary width bounds both the addition work and the reserve clock. -/
noncomputable section
namespace BitYFlagPaid
open BitXCode BitYCost BitYPre BitYPrivate
open BitCantorPaidTree (Receipt Kids after consume walk atNode)
open SmallFactorDispatcher (Outcome checkedPrime divideFacts joined powered)
open BitCantorPaidTreeBound (potential)
open GuardedCantorRecognition (cutoff cutoffBits)
open private split_room power_room positive node_mono after_bound from BitCantorPaidTreeBound
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option autoImplicit false

open BitAuxiliaryPaidReport (reportAllowance)
open BitYBackend (Rate Cost)
open Filter
variable {X : ℕ → Type} {y f : Cost X} {k : ℕ}

theorem dominates (N y : ℕ) : genusScale y N.size ≤ reportAllowance N y := by
  let z := cutoff y
  let t := SmallPart.trials (cutoffBits y) N.size
  let p := BitCantorBudgetedTrial.price (N^3) z
  have hp : 1≤p := Nat.succ_pos _
  have a : z+1≤(z+1)*p := Nat.le_mul_of_pos_right _ hp
  have b : z+4≤BitCantorPaidNode.parsePrice (N^3)+(z+4)*p :=
    (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _)
  exact (Nat.add_le_add a (Nat.mul_le_mul_left t b)).trans
    (Nat.le_mul_of_pos_left _ (positive (N^3)))

theorem cube_rate (X : ℕ→Type) : Rate 0 (fun N (_ : X N)=>(N^3).size) :=
  (((Rate.c 3).left Rate.bits).add (Rate.c 1)).mono
    (Eventually.of_forall fun N _=>BitYArithmetic.size_pow N 3)

theorem potential_rate (X : ℕ→Type) : Rate 0 (fun N (_ : X N)=>potential (N^3)) :=
  (((Rate.c 2).left (cube_rate X)).add (Rate.c 1)).mono
    (Eventually.of_forall fun N _=>potential_size (N^3))

theorem budget_rate (ha : Rate 0 (fun N x=>reportAllowance N (y N x))) :
    Rate 0 (fun N x=>budget N (y N x)) := by
  have c := Rate.c (X:=X)
  have n := cube_rate X
  have g : Rate 0 (fun N x=>genusScale (y N x) N.size) :=
    ha.mono (Eventually.of_forall fun N x=>dominates N (y N x))
  have z : Rate 0 (fun N x=>cutoff (y N x)) :=
    g.mono (Eventually.of_forall fun N x=>(Nat.le_succ _).trans (Nat.le_add_right _ _))
  have t : Rate 0 (fun N x=>SmallPart.trials (cutoffBits (y N x)) N.size) :=
    g.mono (Eventually.of_forall fun N x=>(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_add_left _ _))
  have size := ((n.add z.size).add t.size).add (c 2)
  have work := (((n.left (((c 159).left n).add (c 192))).add
    ((c 100).left n)).add ((c 100).left n)).add (c 700)
  obtain ⟨m,p⟩ := node_polynomial
  refine (((((g.left (size.pow m)).add (size.pow billPower)).add work).add
    ((c 158).left ha.size)).add (c 800)).mono ?_
  refine Eventually.of_forall fun N x=>Finset.sup_le ?_
  intro b hb
  have le := Nat.size_le_size (Nat.le_of_lt_succ (Finset.mem_range.mp hb))
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply (p b _ _).trans
      apply Nat.mul_le_mul_left
      gcongr
    · unfold bill
      gcongr
  · unfold walkWork
    gcongr

def full (N fee y : ℕ) := price N fee y (budget N y)+50

theorem full_rate (ha : Rate 0 (fun N x=>reportAllowance N (y N x)))
    (hy : Rate 0 (fun N x=>(y N x).size)) (hf : Rate 0 (fun N x=>(f N x).size)) :
    Rate 0 (fun N x=>full N (f N x) (y N x)) := by
  have c := Rate.c (X:=X)
  have n := cube_rate X
  have s := Rate.bits (X:=X)
  have step {u : Cost X} (a : Rate 0 u) :
      Rate 0 (fun N x=>BitYArithmetic.powStepCost (u N x)) :=
    ((c 2).left (a.left (((c 64).left a).add (c 60)))).add (c 77)
  have prod := n.left (((c 64).left n).add (c 60))
  have ext := ((((n.left (step (n.add (c 1)))).add (n.left (prod.add (c 46)))).add prod).add
    ((c 82).left n)).add (c 220)
  have pow := ((c (3:ℕ).size).left (step ((c 1).max n))).add (c 18)
  have sch := ((hy.add s.size).add (c 2)).pow (BitYSeed.exp tree_schedule_fast)
  have p := potential_rate X
  have done := ((((c 15).left hf).add ((c 64).left ha.size)).add (p.left ext)).add (c 120)
  exact (((((((c 2).left pow).add ((c 38).left n)).add ((c 40).left s)).add sch).add
    (p.left (budget_rate ha))).add done).add (c 500) |>.add (c 50)

theorem base_rate (late : 15≤k) (X : ℕ→Type) :
    Rate 0 (fun N (_ : X N)=>full N 0 (BitAuxiliaryNumberSchedule.mount k N).base) := by
  refine full_rate (X:=X) (y:=fun N _ => (BitAuxiliaryNumberSchedule.mount k N).base)
    (f:=fun _ _ => 0) (Rate.small (X:=X)
      (u:=fun N=>reportAllowance N (BitAuxiliaryNumberSchedule.mount k N).base)
      (BitYPivot.base_report late)) ?_ ((Rate.c (X:=X) 0).size)
  refine Rate.bits.mono ?_
  filter_upwards [BitYPivot.parameters late] with N p
  exact fun _=>Nat.size_le_size p.2.1

theorem child_rate (late : 15≤k) :
    Rate 0 (fun N (x : BitYPivot.Level k N)=>full N 0 x.val.child) := by
  apply full_rate (BitYPivot.child_report late) _ ((Rate.c 0).size)
  refine Rate.bits.mono ?_
  filter_upwards [BitYPivot.parameters late] with N p
  exact fun x=>Nat.size_le_size (p.2.2 x).2.1

end BitYFlagPaid
set_option linter.hashCommand false in
#print axioms BitYFlagPaid.child_rate
