module

public import BitYPublicRank

@[expose] public section

/-! Binary search on the exact metered prefix. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost BitYFeasible BitYMetadata
open BitYProbeCount (lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 320000
set_option maxRecDepth 1400
namespace Floor
open BitPrivateStripFloorPrice (natural signed along prefixMeter)
open EuclideanFloorSum (swaps linear)
variable {S : Type} {e : S → T} {w f g : S → ℕ}
open BitYDigit (divide)
open BitYRatio (positive)
open PhysicalStripFibres (low high)
open PhysicalStripPrefix (ceilDiv start)
variable {h m a c q M V Q r s b z : S → ℕ}
namespace Rank
open BitPrivateStripDecodePrice (seek decode)
open PhysicalStripPrefix (length)
open PhysicalStripFibres (coord left edge)

def meter (x : Input) := prefixMeter x.q x.M x.V x.Q x.r x.s
structure State where
  x : Input
  lo : ℕ
  hi : ℕ
  fuel : ℕ
  wlo : lo.size ≤ size x+2
  whi : hi.size ≤ size x+2
  lim : fuel ≤ size x+2

def env (v : State) := T.pair (input v.x) (.pair (num v.lo) (.pair (num v.hi) (num v.fuel)))
def width (v : State) := size v.x
def mid (v : State) := (v.lo+v.hi)/2
def right (v : State) := (meter v.x (mid v)).1 ≤ v.x.h
instance (v : State) : Decidable (right v) := inferInstanceAs (Decidable ((meter v.x (mid v)).1 ≤ v.x.h))
def active (v : State) := decide (1≤v.fuel*(v.hi-(v.lo+1)))
def answer (v : State) := seek (meter v.x) v.x.h v.fuel v.lo v.hi
abbrev Running := {v // active v=true}

theorem active_iff (v : State) : active v=true ↔ v.fuel ≠ 0 ∧ ¬ v.hi ≤ v.lo+1 := by
  rw [active,decide_eq_true_eq]
  change 0<_ ↔ _
  simp [Nat.pos_iff_ne_zero]

def advance (v : State) : State :=
  let a := mid v
  let l := if right v then a else v.lo
  let h := if right v then v.hi else a
  have sm : a.size ≤ size v.x+2 := by
    have p := v.wlo
    have q := v.whi
    by_cases t : v.hi ≤ v.lo
    · exact (Nat.size_le_size (show a≤v.lo by unfold a mid; omega)).trans p
    · exact (Nat.size_le_size (show a≤v.hi by unfold a mid; omega)).trans q
  ⟨v.x,l,h,v.fuel-1,by unfold l; split; exact sm; exact v.wlo,
    by unfold h; split; exact v.whi; exact sm,(Nat.sub_le _ _).trans v.lim⟩

theorem stop (v : State) (h : active v=false) : answer v=(v.lo,1) := by
  have neg : ¬active v=true := by simp [h]
  rw [active_iff] at neg
  unfold answer
  cases e : v.fuel with
  | zero => rfl
  | succ l =>
    rw [seek,ite_eq_left (by omega : v.hi ≤ v.lo+1)]

theorem step (v : State) (h : active v=true) :
    answer v=((answer (advance v)).1,
      (meter v.x (mid v)).2+(answer (advance v)).2+2) := by
  have on := (active_iff v).mp h
  unfold answer advance
  dsimp only
  cases e : v.fuel with
  | zero => omega
  | succ l =>
    rw [seek,ite_eq_right on.2]
    by_cases g : right v
    · have neg : ¬v.x.h < (meter v.x (mid v)).1 := not_lt.mpr g
      simp only [mid] at neg
      simp only [g,ite_true,neg,ite_false,Nat.add_sub_cancel,mid]
    · have pos : v.x.h < (meter v.x (mid v)).1 := lt_of_not_ge g
      simp only [mid] at pos
      simp only [g,ite_false,pos,ite_true,Nat.add_sub_cancel,mid]

theorem count_width : Small width (fun v => (answer v).2.size) := by
  have fuel : Small width State.fuel := (Small.scale.add (.const 2)).mono State.lim
  have parts : Small width (fun v => (v.x.Q*v.x.q).size) :=
    ((arg_Q.mul arg_q).width.pull State.x)
  have t := ((Small.const 8).mul parts).add (.const 11)
  exact ((fuel.mul (t.add (.const 2))).add (.const 1)).bits.mono fun v =>
    Nat.size_le_size (BitPrivateStripDecodePrice.seek_bound (meter v.x)
      (8*(v.x.Q*v.x.q).size+11) _ _ _ _ (fun _ => BitPrivateStripFloorPrice.prefix_bound _ _ _ _ _ _ _))

theorem coordinate (v : State) : (answer v).1.size ≤ size v.x+2 := by
  by_cases h : active v=true
  · rw [step v h]
    exact coordinate (advance v)
  · rw [stop v (Bool.eq_false_iff.mpr h)]
    exact v.wlo
termination_by v.fuel
decreasing_by
  have p := (active_iff v).mp h
  change v.fuel - 1 < v.fuel
  omega

theorem num_lo : Num env width State.lo :=
  ⟨(Small.scale.add (.const 2)).mono State.wlo,Fast.input.right.left⟩
theorem num_hi : Num env width State.hi :=
  ⟨(Small.scale.add (.const 2)).mono State.whi,Fast.input.right.right.left⟩
theorem num_fuel : Num env width State.fuel :=
  Num.of_small ((Small.scale.add (.const 2)).mono State.lim) Fast.input.right.right.right
theorem num_mid : Num env width mid := (num_lo.add num_hi).div (.const 2)

theorem num_meter :
    Num env width (fun v => (meter v.x (mid v)).1) ∧
    Num env width (fun v => (meter v.x (mid v)).2) := by
  have x : Fast env width (fun v => input v.x) := Fast.input.left
  exact prefix_fast (arg_q.bind State.x x) (arg_M.bind State.x x) (arg_V.bind State.x x)
    (arg_Q.bind State.x x) (arg_r.bind State.x x) (arg_s.bind State.x x) num_mid

theorem tail_width : Small (fun v : Running => width v.val)
    (fun v => (answer (advance v.val)).2.size) := by
  have l := count_width.pull (fun v : Running => advance v.val)
  exact l

theorem search_fast : Fast env width (fun v => encode (answer v)) := by
  have x : Fast env width (fun v => input v.x) := Fast.input.left
  have r := arg_h.bind State.x x
  apply Fast.descend active (fun v => advance v.val) State.fuel
    ((Small.scale.add (.const 2)).mono State.lim)
  · intro v
    have h := (active_iff _).mp v.property
    change v.val.fuel-1 < v.val.fuel
    omega
  · intro v; exact le_rfl
  · exact test (.const 1) (num_fuel.mul (num_hi.sub (num_lo.add (.const 1))))
  · refine ((num_lo.fast.pull (fun v : {v // active v=false} => v.val)).pair
      (.const (num 1))).output_eq ?_
    intro v
    rw [stop v.val v.property]
    rfl
  · have l := (num_meter.1.branch r num_mid num_lo).fast
    have h := (num_meter.1.branch r num_hi num_mid).fast
    exact (x.pair (l.pair (h.pair (num_fuel.sub (.const 1)).fast))).pull
      (fun v : Running => v.val)
  · let ctx := fun v : Running => T.pair (env v.val) (encode (answer (advance v.val)))
    let w := fun v : Running => width v.val
    have prev : Num ctx w (fun v => (answer (advance v.val)).2) :=
      ⟨tail_width, Fast.right (x:=fun v => num (answer (advance v.val)).1)
        (Fast.right (x:=fun v => env v.val) Fast.input)⟩
    have lo : Fast ctx w (fun v => num (answer (advance v.val)).1) :=
      Fast.left (y:=fun v => num (answer (advance v.val)).2) (Fast.right (x:=fun v => env v.val) Fast.input)
    have t := num_meter.2.bind (fun v : Running => v.val) (show Fast ctx w _ from Fast.left (y:=fun v => encode (answer (advance v.val))) Fast.input)
    exact (lo.pair ((t.add prev).add (.const 2)).fast).output_eq
      (by intro v; rw [step v.val v.property]; rfl)

end Rank
end Floor
end BitYPublic
#print axioms BitYPublic.Floor.Rank.search_fast
