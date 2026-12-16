module

public import BitGenusCMDeckTest

@[expose] public section

/-! Every family of distinct fixed points amplifies the rank of homogeneous polynomial sections. -/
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


def Rank (W : G → I → K) (d m : ℕ) :=
  ∃ (Z : Type) (_ : Fintype Z) (f : Z → G → K),
    Fintype.card Z = m ∧ (∀ i, Rep W d (f i)) ∧ LinearIndependent K f

theorem grow {m : ℕ} (r : D.Regular) (hP : ∀ i, Form q (fun X => P.F X i))
    (h : Pull W s d n b) (surj : Function.Surjective fun x => s x - x)
    (fix : ∀ j, P.hom (Y j) = Y j) (inj : Function.Injective Y) (low : Rank W d m) :
    Rank W (Fintype.card J+n) (Fintype.card J*m) := by
  obtain ⟨Z,inst,f,card,g,li⟩ := low
  choose U a l using g
  obtain ⟨H,u,one,zero⟩ := separators inj
  let k (p : J × Z) (x : G) := H p.1 (W x) * (U p.2 (W (s x-x)) * b x)
  refine ⟨J × Z,inferInstance,k,by rw [Fintype.card_prod,card],fun p =>
    (show Rep W _ (fun x => H p.1 (W x)) from ⟨_,u p.1,fun _ => rfl⟩).mul
      (h.form _ (a p.2)),?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  let F (i : J) (X : I → K) := ∑ j, c (i,j) * U j X
  have v (i) : Form d (F i) := Form.sum _ fun j => (a j).scalar _
  have eq (x) : (∑ i, H i (W x) * F i (W (s x-x))) * b x = 0 := by
    have t := congrFun hc x
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,k,Pi.zero_apply] at t
    unfold F
    simp only [Finset.mul_sum,Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_) t
    ring
  have t := deck_test r hP h surj fix u one zero v eq p.1
  refine Fintype.linearIndependent_iff.mp li (fun j => c (p.1,j)) ?_ p.2
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,l]
  exact t x
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.grow
