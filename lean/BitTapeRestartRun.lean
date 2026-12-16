module

public import BitTapeRestart

@[expose] public section

noncomputable section
namespace BitTape.Restart
open BitZFair (law)
open MeasureTheory
open Watch (ticks)
open scoped ENNReal
variable {I : Type} {B : Draw.Block I} {i j : I} {m : Store I Cell}
    {n : ℕ} {ok : Store I Cell → Prop}
set_option maxHeartbeats 1800000

theorem Bound.witness (h : Bound B i j m n ok) (w : Stream) (u : ℕ)
    (hit : (repeated B i m).stop ((repeated B i m).after (initial B m) u w).control=true) :
    ∃ s xs, ok s ∧ (B.again j).Exec m s xs (3*u+3) ∧ Draw.Covers w 0 xs := by
  let M := trial B i
  let x := initial B m
  let R := repeated B i m
  induction u using Nat.strong_induction_on generalizing w with
  | ind u ih =>
    obtain ⟨s,xs,a,g,e,le,out⟩ := h.run w
    let t := ticks M w x (n+1)
    have step : B.Exec m s xs (t/2) := early g e le i
    have paid := step.travel h.guard
    by_cases yes : (s i).head?=some (.bit true)
    · rw [ite_eq_left yes] at out
      have lt : t≤u := by
        by_contra! early
        have eq : R.after x u w=M.after x u w := Again.through M Status.accept x (n+1) x.control w u early.le
        change R.stop (R.after x u w).control=true at hit
        rw [eq] at hit
        have stop := Watch.ticks_live M w x (n+1) u early
        change (M.stop (M.after x u w).control && _)=true at hit
        rw [stop] at hit
        contradiction
      exact ⟨s,xs,out.2,(paid.exit out.1).mono (by omega),e⟩
    · rw [ite_eq_right yes] at out
      subst s
      have miss := mt (attempt g e le i).mp yes
      have eq := h.ready.reset_eq w miss
      have room : t+1<u := by
        by_contra! le
        have bad := (R.absorb x w le hit).symm.trans eq
        change R.stop (R.after x u w).control=true at hit
        rw [bad] at hit
        contradiction
      let v := Retry.nextStream M x (n+1) w
      have tail : R.after x u w =
          (R.after x (u-(t+1)) v).offset (M.after x (n+1) w).cursor := by
        conv_lhs => rw [←Nat.sub_add_cancel room.le]
        exact h.ready.resumed w _ miss
      change R.stop (R.after x u w).control=true at hit
      rw [tail] at hit
      obtain ⟨s,ys,valid,b,c⟩ := ih (u-(t+1)) (by omega) v hit
      refine ⟨s,xs++ys,valid,?_,Draw.covers_append.mpr ⟨e,?_⟩⟩
      · have j' := Draw.Runs.trans (show Draw.Runs (B.again j).rule _ _ _ _ _ _ from paid) b
        exact j'.mono (by omega)
      · have z : v=Fair.drop xs.length w := by
          change Fair.drop ((trial B i).after (initial B m) (n+1) w).cursor w=_
          rw [inner g e le i]; rfl
        rw [z] at c
        simpa using (Fair.covers_drop xs.length 0 w ys).mp c

theorem Bound.ae (h : Bound B i j m n ok) (fin :
    (repeated B i m).expected (initial B m) ≠ ∞) :
    ∀ᵐ w ∂law, ∃ s xs a, ok s ∧ (B.again j).Exec m s xs a ∧ Draw.Covers w 0 xs ∧
      (a:ℝ≥0∞) ≤ 3*(repeated B i m).elapsed (initial B m) w+3 := by
  let R := repeated B i m
  let x := initial B m
  filter_upwards [ae_lt_top (R.elapsed_measurable x) fin] with w hw
  obtain ⟨t,hit⟩ := (R.elapsed_finite x w).mp hw
  let u := ticks R w x t
  have stop : R.stop (R.after x u w).control=true := by
    rw [show R.after x u w=R.after x t w from Watch.ticks_eq _ _ _ _]; exact hit
  obtain ⟨s,xs,a,b,c⟩ := h.witness w u stop
  refine ⟨s,xs,_,a,b,c,?_⟩
  have le : (u:ℝ≥0∞) ≤ R.elapsed x w := le_iSup (fun n => R.truncated x n w) t
  push_cast
  change _ ≤ 3*R.elapsed x w+3
  gcongr

end BitTape.Restart
#print axioms BitTape.Restart.Bound.ae
