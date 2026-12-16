module

public import BitYPrivateTreeCost
public import BitYPreNodePrice
public import BitYPreSchedule
public import BitYCoin

@[expose] public section

/-! Enter one dense genus tree with binary schedules and the actual
unread tape. Schedule widths and the number of trials are kept separate. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre BitYFeasible
open BitYSeed (Bounded)
open GuardedCantorRecognition (cutoff cutoffBits)
open BitCantorPaidTreeBound (potential)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def scheduleInput (s : ℕ × ℕ) : T := .pair (num s.1) (num s.2)
def scheduleWidth (s : ℕ × ℕ) : ℕ := s.1.size+s.2.size
def scheduleValue (s : ℕ × ℕ) : T := treeParams (cutoff s.1) (SmallPart.trials (cutoffBits s.1) s.2)

theorem tree_schedule_fast : Fast scheduleInput scheduleWidth scheduleValue := by
  have y : Num scheduleInput scheduleWidth Prod.fst :=
    ⟨Small.scale.mono (fun _ => Nat.le_add_right _ _),Fast.input.left⟩
  have L : Num scheduleInput scheduleWidth Prod.snd :=
    ⟨Small.scale.mono (fun _ => Nat.le_add_left _ _),Fast.input.right⟩
  have u : Num scheduleInput scheduleWidth (fun s => cutoffBits s.1) :=
    BitYSeed.root (y.size.mul y.size.size)
  have uBound : Bounded scheduleInput scheduleWidth (fun s => cutoffBits s.1) :=
    ⟨u,y.width.mono (fun _ => cutoffBits_le _)⟩
  have z : Num scheduleInput scheduleWidth (fun s => cutoff s.1) := uBound.power
  have exp := ((((Bounded.const 1001).mul uBound).add (.const 1000)).sub (.const 1)).div (.const 1000)
  have d : Num scheduleInput scheduleWidth (fun s => SmallPart.trials (cutoffBits s.1) s.2) :=
    exp.power.mul L
  exact z.fast.pair d.fast

def runInput (y L h a : ℕ) (w : List Bool) : T :=
  .pair (scheduleInput (y,L)) (walkState h a w)

noncomputable def runAfter : T :=
  .app (.mk (.literal (treeWalk (.pair nodeCode .nil))) .arg) (.snd (.fst .outer))

noncomputable def runGenus : T :=
  .app (.lam runAfter) (.app (.lam (BitYSeed.body tree_schedule_fast)) (.fst .arg))

def genusScale (y L : ℕ) := nodeScale (cutoff y) (SmallPart.trials (cutoffBits y) L)
def genusWidth (y L h a : ℕ) := a.size+y.size+L.size+h.size+2

theorem run_genus_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {F N H : ℕ} (y L : ℕ)
    (fee : ∀ b≤N, nodePrice b (cutoff y) (SmallPart.trials (cutoffBits y) L)+walkWork b H+300≤F)
    (h a : ℕ) (hh : h≤H) (ha : a≤N) (pos : 0<a) (w : List Bool) (ρ : T) :
    Within runGenus (.pair (runInput y L h a w) ρ)
      (treeTape (BitScreenArithmeticGenusPrefix.run rh grh BitCantorBudgetedTrial.execute y L h a pos w))
      (potential a*F+(y.size+L.size+2)^BitYSeed.exp tree_schedule_fast+30) := by
  let env := T.pair (runInput y L h a w) ρ
  let scheduleBody := BitYSeed.body tree_schedule_fast
  let workEnv := T.pair (scheduleValue (y,L)) (.pair runAfter env)
  have arg : Within (.fst .arg) env (scheduleInput (y,L)) 3 := Within.arg.left
  have schedule := Within.app Within.lam arg (BitYSeed.priced tree_schedule_fast (y,L) (.pair scheduleBody env))
  have closure : Within (.mk (.literal (treeWalk (.pair nodeCode .nil))) .arg) workEnv
      (.pair (treeWalk (.pair nodeCode .nil)) (scheduleValue (y,L))) 4 :=
    Within.mk Within.literal Within.arg
  have call := dense_tree_counted rh grh y L fee h a hh ha pos w
  have input : Within (.snd (.fst .outer)) workEnv (walkState h a w) 5 := Within.outer.left.right
  suffices cap : 1+(1+3+(scheduleWidth (y,L)+2)^BitYSeed.exp tree_schedule_fast+1)+(4+5+potential a*F+1)+1
      ≤potential a*F+(y.size+L.size+2)^BitYSeed.exp tree_schedule_fast+30 by
    exact (Within.app Within.lam schedule (Within.app closure input call)).mono cap
  dsimp only [scheduleWidth]
  omega

private theorem width_round (a b h y L : ℕ) (fit : b≤a) :
    b.size+(cutoff y).size+(SmallPart.trials (cutoffBits y) L).size+2 ≤ 4*genusWidth y L h a := by
  have hb := Nat.size_le_size fit
  have hu := cutoffBits_le y
  have hz : (cutoff y).size ≤ y.size+1 := by rw [cutoff,Nat.size_pow]; omega
  have hd := trial_width (cutoffBits y) L
  unfold genusWidth
  omega

private theorem walk_width (a b h y L : ℕ) (fit : b≤a) :
    walkWork b h + 300 ≤ 1000*(genusWidth y L h a)^2 := by
  let W := genusWidth y L h a
  have ha : b.size≤W := by unfold W genusWidth; have := Nat.size_le_size fit; omega
  have hh : h.size≤W := by unfold W genusWidth; omega
  have one : 1≤W := by unfold W genusWidth; omega
  have middle := Nat.mul_le_mul ha (show 159*b.size+192≤159*W+192 by omega)
  have major : W≤W*W := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left W one
  have two : 2≤W := by unfold W genusWidth; omega
  have unit : 4≤W*W := Nat.mul_le_mul two two
  rw [show W*(159*W+192)=159*(W*W)+192*W by ring] at middle
  change walkWork b h + 300 ≤ 1000*W^2
  rw [pow_two]
  unfold walkWork
  omega

theorem genus_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ A e : ℕ, ∀ y L h a (pos : 0<a) w ρ,
    Within runGenus (.pair (runInput y L h a w) ρ)
      (treeTape (BitScreenArithmeticGenusPrefix.run rh grh BitCantorBudgetedTrial.execute y L h a pos w))
      (A*(genusWidth y L h a)^e*genusScale y L) := by
  obtain ⟨m,budget⟩ := node_polynomial
  let exponent := BitYSeed.exp tree_schedule_fast
  let D := max (max m 2) exponent
  refine ⟨3*(4^m+1000)+31,D+1,fun y L h a pos w ρ => ?_⟩
  let z := cutoff y
  let d := SmallPart.trials (cutoffBits y) L
  let S := genusScale y L
  let W := genusWidth y L h a
  let F := S*(4^m*W^m)+1000*W^2
  have room (b : ℕ) (fit : b≤a) : nodePrice b z d+walkWork b h+300≤F := by
    have part := Nat.mul_le_mul_left S (Nat.pow_le_pow_left (width_round a b h y L fit) m)
    rw [Nat.mul_pow] at part
    have node := (budget b z d).trans part
    have walk := walk_width a b h y L fit
    change nodePrice b z d≤S*(4^m*W^m) at node
    change walkWork b h+300≤1000*W^2 at walk
    unfold F
    omega
  have run := run_genus_counted rh grh y L room h a le_rfl le_rfl pos w ρ
  have goodW : 1≤W := by unfold W genusWidth; omega
  have goodS : 1≤S := by unfold S genusScale nodeScale; omega
  have exponent_le : exponent≤D := le_max_right _ _
  have m_le : m≤D := (le_max_left m 2).trans (le_max_left _ _)
  have two_le : 2≤D := (le_max_right m 2).trans (le_max_left _ _)
  have powCost : (y.size+L.size+2)^exponent≤W^D :=
    (Nat.pow_le_pow_left (by unfold W genusWidth; omega) _).trans (Nat.pow_le_pow_right goodW exponent_le)
  have p : potential a≤3*W := by have := potential_size a; unfold W genusWidth; omega
  have boundF : F≤(4^m+1000)*W^D*S := calc
    _ ≤ S*(4^m*W^D)+1000*W^D*S := Nat.add_le_add
      (Nat.mul_le_mul_left S (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right goodW m_le)))
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right goodW two_le)).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1000*W^D) goodS))
    _ = _ := by ring
  have cap : potential a*F≤3*(4^m+1000)*W^(D+1)*S :=
    (Nat.mul_le_mul p boundF).trans_eq (by rw [pow_succ']; ring)
  have grow : 1≤W^(D+1)*S := Nat.mul_pos (Nat.pow_pos goodW) goodS
  have overhead : W^D+30≤31*W^(D+1)*S := by
    have w' : W^D≤W^(D+1)*S :=
      (Nat.pow_le_pow_right goodW (Nat.le_succ D)).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (W^(D+1)) goodS)
    have cost := Nat.mul_le_mul_left 30 grow
    rw [Nat.mul_one] at cost
    calc
      _ ≤ W^(D+1)*S+30*(W^(D+1)*S) := Nat.add_le_add w' cost
      _ = _ := by ring
  refine run.mono ?_
  change potential a*F+(y.size+L.size+2)^exponent+30≤(3*(4^m+1000)+31)*W^(D+1)*S
  calc
    _ ≤ 3*(4^m+1000)*W^(D+1)*S+(31*W^(D+1)*S) := by
      have fee : W^D+30≤31*W^(D+1)*S := by simpa only [Nat.mul_assoc] using overhead
      omega
    _ = _ := by ring

end BitYPrivate
