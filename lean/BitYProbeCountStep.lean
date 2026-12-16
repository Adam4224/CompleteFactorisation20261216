module

public import BitYProbeCountRetry
public import BitXCodeSeqFamily

@[expose] public section

/-! Exact cost of the compiler's existing dependent step and merge
programs, including their two short-circuit exits. -/
namespace BitYProbeCount
open BitXCode BitYCost BitProbePaidLoops
open BitProbePaidLoops (step)
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
variable {α β γ : Type} {R : Rel α} {S : Rel β} {Q : Rel γ}
  {x y a b p q ρ : T} {i j k : ℕ}

theorem lambda {r : Rel α} {u : α} (h : Realizes r u (.lam p) ρ) :
    r u (.pair p ρ) := by
  obtain ⟨_,e,h⟩ := h
  cases e
  exact h

theorem applied {r : Rel α} {u : α}
    (h : ∃ y, Apply (.pair (.lam p) ρ) x y ∧ r u y) :
    r u (.pair p (.pair x (.pair (.lam p) ρ))) := by
  obtain ⟨_,⟨_,_,eq,e⟩,v⟩ := h
  obtain ⟨rfl,rfl⟩ := T.pair.inj eq
  cases e
  exact v

theorem merge_count {t : Run β} {f : β → γ} (ht : RRun S t x)
    (hf : Arrow S (fun _ => Q) f (.pair (.lam p) y)) (k : ℕ) (c : T) :
    ∃ z, Within paidMergeBody
      (.pair (.pair x (.pair (.pair (.lam p) y) (num k))) (.pair paidMergeBody c))
      z (15*k.size+64*t.2.size+90) ∧
    RRun Q (t.1.map (fun (v,last) => (v.map f,last)),k+t.2) z := by
  obtain ⟨_,_,rfl,h,rfl⟩ := ht
  rcases t with ⟨_|⟨_|w,last⟩,fee⟩
  · change _ = T.nil at h
    subst_vars
    refine ⟨.pair .nil (num (k+fee)),?_,_,_,rfl,rfl,rfl⟩
    exact ((Within.no Within.arg.left.left Within.arg.left.left).mk
      (plus Within.arg.right.right Within.arg.left.right)).mono (by dsimp only; omega)
  · obtain ⟨_,rfl,_,v,rfl,hv,hb⟩ := h
    change _ = T.nil at hv
    subst_vars
    refine ⟨.pair (.pair (.pair .nil v) .nil) (num (k+fee)),?_,
      _,_,rfl,⟨_,rfl,_,_,rfl,rfl,hb⟩,rfl⟩
    exact ((Within.yes Within.arg.left.left (Within.no Within.arg.left.left.left.left
      Within.arg.left.left)).mk (plus Within.arg.right.right Within.arg.left.right)).mono
      (by dsimp only; omega)
  · obtain ⟨_,rfl,_,v,rfl,⟨z,rfl,hz⟩,hb⟩ := h
    have g := applied (hf w z hz)
    refine ⟨.pair (.pair (.pair (.pair _ .nil) v) .nil) (num (k+fee)),?_,
      _,_,rfl,⟨_,rfl,_,_,rfl,⟨_,rfl,g⟩,hb⟩,rfl⟩
    exact ((Within.yes Within.arg.left.left (Within.yes Within.arg.left.left.left.left
      (Within.mk (Within.mk (Within.mk (Within.app Within.arg.right.left
        Within.arg.left.left.left.left.left .lam) .literal) Within.arg.left.left.left.right)
          .literal))).mk (plus Within.arg.right.right Within.arg.left.right)).mono
      (by dsimp only; omega)

def TailCalls (S : Rel β) (tail : List Bool → Run β) (v : T) (K P : ℕ) : Prop :=
  ∀ bits, ∃ z, Call v (.bits bits) z K ∧ RRun S (tail bits) z ∧ (tail bits).2.size ≤ P

theorem step_count {d : Run α} {tail : List Bool → Run β} {attach : α → β → γ}
    {body : T} {K P : ℕ} (h : Within a ρ x i) (hd : RRun R d x)
    (g : Within b ρ y j) (ht : TailCalls S tail y K P)
    (attachOk : Realizes (Arrow R (fun _ => Arrow S (fun _ => Q))) attach
      (.lam (.lam (.lam body))) ρ) :
    ∃ z, Within (.app (.app (.app paidStepCode a) b) (.lam (.lam (.lam body)))) ρ z
      (i+j+K+30*d.2.size+64*P+240) ∧ RRun Q (step d tail attach) z := by
  obtain ⟨o,_,rfl,ho,rfl⟩ := hd
  let av := T.pair (.lam (.lam body)) ρ
  let cap := T.pair av (.pair paidStepBody (.pair y (.pair (.lam paidStepBody)
    (.pair (.pair o (num d.2)) (.pair (.lam (.lam paidStepBody)) ρ)))))
  have de := exact_cost (BitYTrie.frame_counted 2 (.pair o (num d.2)) (ρ:=cap) rfl)
  have tv := exact_cost (BitYTrie.frame_counted 1 y (ρ:=cap) rfl)
  rcases d with ⟨_|⟨_|w,last⟩,fee⟩
  · change o = T.nil at ho
    subst o
    refine ⟨.pair .nil (num (fee+1)),?_,_,_,rfl,rfl,rfl⟩
    exact (Within.app (Within.app (Within.app .lam h .lam) g .lam) .lam
      (Within.no de.left (de.left.mk (succ de.right)))).mono (by dsimp only; omega)
  · obtain ⟨_,rfl,_,v,rfl,hv,hb⟩ := ho
    change _ = T.nil at hv
    subst_vars
    refine ⟨.pair (.pair (.pair .nil v) .nil) (num (fee+1)),?_,
      _,_,rfl,⟨_,rfl,_,_,rfl,rfl,hb⟩,rfl⟩
    exact (Within.app (Within.app (Within.app .lam h .lam) g .lam) .lam
      (Within.yes de.left (Within.no de.left.left.left (de.left.mk (succ de.right))))).mono
      (by dsimp only; omega)
  · obtain ⟨_,rfl,_,v,rfl,⟨t,rfl,hw⟩,hb⟩ := ho
    have e := input_eq hb
    subst v
    have hf := applied ((lambda attachOk) w t hw)
    obtain ⟨u,eu,hu,le⟩ := ht last
    obtain ⟨z,ez,hz⟩ := merge_count hu hf (fee+1) cap
    have sz := BitYArithmetic.size_add fee 1
    rw [Nat.size_one] at sz
    refine ⟨z,?_,hz⟩
    exact (Within.app (Within.app (Within.app .lam h .lam) g .lam) .lam
      (Within.yes de.left (Within.yes de.left.left.left (Within.app .lam
        ((eu.run tv de.left.left.right).mk
          ((Within.app .arg de.left.left.left.left .lam).mk (succ de.right))) ez)))).mono
      (by dsimp only; omega)

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.step_count
