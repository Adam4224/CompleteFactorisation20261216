module

public import BitTapeBinaryRetry

@[expose] public section

/-! The first output after any number of rollbacks is a completed
accepted run on an actual suffix with the exact binary budget restored. -/
namespace BitTape
namespace Machine
variable {I Γ Q : Type} (M : Machine I Γ Q) (x : State I Γ Q) (w : Stream)
theorem absorb {t u : ℕ} (le : t≤u) (h : M.stop (M.after x t w).control=true) :
    M.after x u w = M.after x t w := by
  conv_lhs => unfold after;rw [←Nat.sub_add_cancel le,Function.iterate_add_apply]
  exact M.fixed (w:=w) h _

theorem Halts.final {M : Machine I Γ Q} {x y : State I Γ Q} {w : Stream} {t u : ℕ}
    (h : M.Halts w x y t) (e : M.stop (M.after x u w).control=true) :
    M.after x u w=y := by
  obtain ⟨halt,v,_,eq,_⟩ := h
  change M.after x v w=y at eq
  rcases le_total v u with le|le
  · rw [M.absorb x w le (by rw [eq];exact halt),eq]
  · exact (M.absorb x w le e).symm.trans eq

end Machine

namespace BinaryRetry
open MeasureTheory BitZFair
open BinaryWatch (start finish)
open Retry (good nextStream success)
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool)
    (x : Watch.Inner I Q) (n : ℕ)

theorem witness (zero : x.cursor=0) (w : Stream) (u : ℕ)
    (hit : (trial M accept x).stop ((trial M accept x).after (start x n) u w).control=true) :
    ∃ p : ℕ, ∃ y : Watch.Inner I Q, M.Halts (Fair.drop p w) x y n ∧ accept y.control=true ∧
      (trial M accept x).after (start x n) u w = (finish y n).offset p := by
  let R := trial M accept x
  induction u using Nat.strong_induction_on generalizing w with
  | ind u ih =>
    by_cases g : good M accept x n w
    · let y := M.after x n w
      obtain ⟨halt,ok⟩ := Bool.and_eq_true_iff.mp (show (M.stop y.control && accept y.control)=true from g)
      refine ⟨0,y,?_,ok,?_⟩
      · rw [show Fair.drop 0 w=w by funext i;simp [Fair.drop]]
        exact Machine.AtMost.halts ⟨n,le_rfl,rfl⟩ halt
      · rw [(pass M accept x n w g).final hit]
        simp [State.offset,y]
    · obtain ⟨r,_,eq⟩ := restart M accept x n zero w g
      have room : r+1<u := by
        by_contra! le
        have bad := (R.absorb (start x n) w le hit).symm.trans eq
        change R.stop (R.after (start x n) u w).control=true at hit
        rw [bad] at hit
        exact Bool.false_ne_true hit
      let b := (M.after x n w).cursor
      let v := nextStream M x n w
      have sub : u-(r+1)<u := by omega
      have tail : R.after (start x n) u w =
          (R.after (start x n) (u-(r+1)) v).offset b := by
        conv_lhs => rw [←Nat.sub_add_cancel room.le]
        exact resumed M accept x n w _ _ eq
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

theorem actual (zero : x.cursor=0) (p : ℕ) (w : Stream) (u : ℕ)
    (hit : (trial M accept x).stop ((trial M accept x).after ((start x n).offset p) u w).control=true) :
    ∃ b≥p, ∃ y : Watch.Inner I Q, M.Halts (Fair.drop b w) x y n ∧ accept y.control=true ∧
      (trial M accept x).after ((start x n).offset p) u w = (finish y n).offset b := by
  rw [Machine.after_offset] at hit ⊢
  obtain ⟨r,y,hy,a,e⟩ := witness M accept x n zero (Fair.drop p w) u hit
  refine ⟨p+r,by omega,y,?_,a,?_⟩
  · rw [show Fair.drop (p+r) w=Fair.drop r (Fair.drop p w) by funext i;simp [Fair.drop,Nat.add_assoc]]
    exact hy
  · rw [e]
    simp [State.offset,Nat.add_assoc]

theorem success_ae (zero : x.cursor=0) {q : ℝ} (pos : 0<q) (ok : q≤success M accept x n) (p : ℕ) :
    ∀ᵐ w ∂law, ∃ b≥p, ∃ y : Watch.Inner I Q,
      M.Halts (Fair.drop b w) x y n ∧ accept y.control=true ∧
      ∃ d, (trial M accept x).Halts w ((start x n).offset p) ((finish y n).offset b) d := by
  let R := trial M accept x
  let z := (start x n).offset p
  have finite : R.expected z ≠ ⊤ := (summary M accept x n zero pos ok p).2.1
  filter_upwards [ae_lt_top (R.elapsed_measurable z) finite] with w h
  obtain ⟨t,hit⟩ := (R.elapsed_finite z w).mp h
  obtain ⟨b,bp,y,ret,a,eq⟩ := actual M accept x n zero p w t hit
  refine ⟨b,bp,y,ret,a,t,Machine.AtMost.halts ⟨t,le_rfl,eq⟩ ?_⟩
  rw [←eq]
  exact hit

end BinaryRetry
end BitTape
#print axioms BitTape.BinaryRetry.success_ae
