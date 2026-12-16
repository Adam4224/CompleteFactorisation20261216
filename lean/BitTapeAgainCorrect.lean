module

public import BitTapeAgain

@[expose] public section

namespace BitTape.Again
open MeasureTheory BitZFair
open Retry (good nextStream success)
variable {I Q : Type} {M : Machine I Cell Q} {accept : Q → Bool}
    {x : Watch.Inner I Q} {n : ℕ} (ready : Ready M accept x n)
include ready

theorem witness (w : Stream) (u : ℕ)
    (hit : (machine M accept x.control).stop ((machine M accept x.control).after x u w).control=true) :
    ∃ p : ℕ, ∃ y : Watch.Inner I Q, M.Halts (Fair.drop p w) x y n ∧ accept y.control=true ∧
      (machine M accept x.control).after x u w = y.offset p := by
  let R := machine M accept x.control
  induction u using Nat.strong_induction_on generalizing w with
  | ind u ih =>
    by_cases g : good M accept x n w
    · let y := M.after x n w
      obtain ⟨halt,ok⟩ := Bool.and_eq_true_iff.mp (show (M.stop y.control && accept y.control)=true from g)
      refine ⟨0,y,?_,ok,?_⟩
      · rw [show Fair.drop 0 w=w by funext i;simp [Fair.drop]]
        exact Machine.AtMost.halts ⟨n,le_rfl,rfl⟩ halt
      · rw [(pass M accept x n x.control w g).final hit]
        simp [State.offset,y]
    · let r := Watch.ticks M w x n
      have eq := ready.reset_eq w g
      have room : r+1<u := by
        by_contra! le
        have bad := (R.absorb x w le hit).symm.trans eq
        change R.stop (R.after x u w).control=true at hit
        rw [bad] at hit
        have initial : M.stop x.control=true := (Bool.and_eq_true_iff.mp
          (show (M.stop x.control && accept x.control)=true from hit)).1
        exact g (by unfold good; rw [show M.after x n w=x from M.fixed initial _]; exact hit)
      let b := (M.after x n w).cursor
      let v := nextStream M x n w
      have sub : u-(r+1)<u := by omega
      have tail : R.after x u w =
          (R.after x (u-(r+1)) v).offset b := by
        conv_lhs => rw [←Nat.sub_add_cancel room.le]
        exact ready.resumed w _ g
      change R.stop (R.after _ _ _).control=true at hit
      rw [tail] at hit
      obtain ⟨p,y,ret,ok,h⟩ := ih _ sub v hit
      refine ⟨b+p,y,?_,ok,?_⟩
      · rw [show Fair.drop (b+p) w=Fair.drop p v by
          funext i; simp only [v,b,nextStream,Fair.drop,Nat.add_assoc]]
        exact ret
      · change R.after _ _ _=_
        rw [tail]
        change R.after _ _ _=_ at h
        rw [h]
        simp [State.offset,Nat.add_assoc]

theorem actual (p : ℕ) (w : Stream) (u : ℕ)
    (hit : (machine M accept x.control).stop ((machine M accept x.control).after (x.offset p) u w).control=true) :
    ∃ b≥p, ∃ y : Watch.Inner I Q, M.Halts (Fair.drop b w) x y n ∧ accept y.control=true ∧
      (machine M accept x.control).after (x.offset p) u w = y.offset b := by
  rw [Machine.after_offset] at hit ⊢
  obtain ⟨r,y,hy,a,e⟩ := witness ready (Fair.drop p w) u hit
  refine ⟨p+r,by omega,y,?_,a,?_⟩
  · rw [show Fair.drop (p+r) w=Fair.drop r (Fair.drop p w) by funext i;simp [Fair.drop,Nat.add_assoc]]
    exact hy
  · rw [e]
    simp [State.offset,Nat.add_assoc]

theorem success_ae {q : ℝ} (pos : 0<q) (ok : q≤success M accept x n) (p : ℕ) :
    ∀ᵐ w ∂law, ∃ b≥p, ∃ y : Watch.Inner I Q,
      M.Halts (Fair.drop b w) x y n ∧ accept y.control=true ∧
      ∃ d, (machine M accept x.control).Halts w (x.offset p) (y.offset b) d := by
  let R := machine M accept x.control
  let z := x.offset p
  have finite : R.expected z ≠ ⊤ := (ready.affine.summary pos ok p).2.1
  filter_upwards [ae_lt_top (R.elapsed_measurable z) finite] with w h
  obtain ⟨t,hit⟩ := (R.elapsed_finite z w).mp h
  obtain ⟨b,bp,y,ret,a,eq⟩ := actual ready p w t hit
  refine ⟨b,bp,y,ret,a,t,Machine.AtMost.halts ⟨t,le_rfl,eq⟩ ?_⟩
  rw [←eq]
  exact hit


end BitTape.Again
#print axioms BitTape.Again.success_ae
