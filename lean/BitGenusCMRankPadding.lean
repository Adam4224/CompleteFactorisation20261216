module

public import BitGenusCMRankGrowth

@[expose] public section

/-! Multiplication by a coordinate nonzero at the origin preserves linear independence. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace Model
variable {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}

variable {d e n : ℕ} {J : Type} [Fintype J] {P : D.Power s q}

variable {Y : J → D.Carrier} {b : G → K}


namespace Rank
variable {m a : ℕ}

theorem increase (D : Model W) (r : Domain W) (h : Rank W d m) (le : d ≤ a) :
    Rank W a m := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (D.ne 0)
  obtain ⟨Z,inst,f,c,g,li⟩ := h
  let b := fun x => W x k ^ (a-d)
  have u : Rep W (a-d) b := by simpa only [one_mul] using (Rep.coord W k).pow (a-d)
  refine ⟨Z,inst,fun i x => f i x * b x,c,fun i => ?_,?_⟩
  · simpa only [Nat.add_sub_of_le le] using (g i).mul u
  rw [Fintype.linearIndependent_iff]
  intro t ht
  apply Fintype.linearIndependent_iff.mp li
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  refine Rep.cancel r u (Rep.sum Finset.univ (fun i => (g i).scalar (t i))) (x := 0)
    (pow_ne_zero _ hk) ?_ x
  intro y
  have z := congrFun ht y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at z
  rw [mul_comm,Finset.sum_mul]
  simpa only [mul_assoc] using z

theorem start (D : Model W) (r : Domain W) (a : ℕ) : Rank W a 1 := by
  apply increase (d := 0) D r _ (Nat.zero_le a)
  refine ⟨Unit,inferInstance,fun _ _ => 1,by simp,fun _ => Rep.const _ _,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro t ht j
  simpa using congrFun ht (0 : G)

theorem bound (r : D.Regular) (hP : ∀ i, Form q (fun X => P.F X i))
    (pull : ∀ t, ∃ b, Pull W s (3*t) (4*(q+3)*t) b)
    (surj : Function.Surjective fun x => s x - x)
    (fix : ∀ j, P.hom (Y j) = Y j) (inj : Function.Injective Y)
    (rate : 4*(q+3)+1 ≤ 3*a) (k : ℕ) :
    Rank W (3*((Fintype.card J+1)*a^k)) (Fintype.card J^k) := by
  induction k with
  | zero => rw [pow_zero]; exact start D r.dom _
  | succ k ih =>
    let t := (Fintype.card J+1)*a^k
    obtain ⟨b,v⟩ := pull t
    rw [pow_succ',pow_succ (Fintype.card J),Nat.mul_comm (Fintype.card J^k)]
    refine increase D r.dom (grow r hP v surj fix inj ih) ?_
    have ha : 0 < a := by omega
    have l : Fintype.card J ≤ t := by
      have := Nat.mul_le_mul_left (Fintype.card J+1) (show 1 ≤ a^k from Nat.pow_pos ha)
      unfold t
      omega
    have p := Nat.mul_le_mul_right t rate
    rw [Nat.add_mul,one_mul] at p
    apply le_trans (b := 3*a*t)
    · omega
    · unfold t; exact le_of_eq (by ring)
end Rank
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.Rank.bound
