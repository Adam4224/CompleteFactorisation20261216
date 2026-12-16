module

public import BitGenusCMGridRelation

@[expose] public section

/-! The five-map dependence criterion. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
variable {X Y Z I J L K : Type} [Field K] {d e n m : ℕ}
variable {U : X → I → K} {V : X → J → K} {W : X → L → K}
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {A : G → I → K} {B : H → J → K}
open BitGenusPeriodic

theorem Law.dependent (a : Law A) (b : Law B) (sep : Separates A) (sep' : Separates B)
    (gr : Growth A) (neg : ∃ m, Maps B (fun y => B (-y)) m)
    (div : ∀ n : ℕ, 0 < n → ∀ x : G, ∃ y, n • y = x) (size : Nat.card (Two G) = 16)
    (grid : ∀ r, Nat.card (Killed G (2^r)) = (2^r)^4)
    (grid' : ∀ r, Nat.card (Killed H (2^r)) = (2^r)^4)
    (f : Fin 5 → G →+ H) (alg : ∀ i, AlgebraicMap A B (f i))
    (test : ∃ m : ℕ, 0 < m ∧ ∀ r, ∃ x : Killed G (2^r), ∀ v, lin f v x.val = 0 →
      ∀ y, (2^r:ℕ) • y = 0 → m • lin f v y = 0) :
    ∃ v, v ≠ 0 ∧ lin f v = 0 := by
  obtain ⟨m,hm,t⟩ := test
  obtain ⟨d,pd,g⟩ := a.degree f b neg alg Finset.univ
  obtain ⟨c,h⟩ := a.rigid sep size sep' gr
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt m (by decide : (1:ℕ)<2)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (c*d) (by decide : (1:ℕ)<2)
  let s := 4*(l+k)+1
  let r := s+l+k
  obtain ⟨x,tx⟩ := t r
  obtain ⟨v,nv,q,z⟩ := collide f s r (by unfold r s;omega) x (grid' r)
  let w := fun i => (m:ℤ)*v i
  have bw (i) : -(2^(s+l)) ≤ w i ∧ w i ≤ 2^(s+l) := by
    have u : (m:ℤ) ≤ 2^l := by exact_mod_cast hl.le
    have v' : (0:ℤ) ≤ m := by positivity
    obtain ⟨b,e⟩ := q i
    rw [pow_add]
    unfold w
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left b v',mul_le_mul_of_nonneg_left e v',
      mul_le_mul_of_nonneg_right u (by positivity : (0:ℤ) ≤ 2^s)]
  have le : c*(d*(2^(s+l))^2) ≤ (2^r)^2 := by
    rw [← Nat.mul_assoc,Nat.mul_comm (c*d),pow_add 2 (s+l) k,mul_pow]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨w,?_,finite_zero div _ (h r _ _ (by positivity) le (g _ w bw) (killed_grid (grid r)) ?_)⟩
  · intro e
    exact nv (funext fun i => (mul_eq_zero.mp (show (m:ℤ)*v i = 0 from congrFun e i)).resolve_left
      (by positivity))
  intro y hy
  rw [lin_smul,AddMonoidHom.smul_apply]
  exact tx v z y hy
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Law.dependent
