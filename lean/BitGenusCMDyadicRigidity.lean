module

public import BitGenusCMDyadicForms

@[expose] public section

/-! A homomorphism vanishing on a large dyadic grid has finite image.
Every coset of the grid would otherwise yield another full block of samples. -/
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

theorem Law.rigid (a : Law A) (sep : Separates A) (size : Nat.card (Two G) = 16)
    (b : Separates B) (gr : Growth A) :
    ∃ c : ℕ, ∀ (r d : ℕ) (f : G →+ H), 0 < d → c*d ≤ (2^r)^2 →
      Maps A (fun x => B (f x)) d →
      (∃ s : Finset G, s.card = (2^r)^4 ∧ ∀ x ∈ s, (2^r:ℕ) • x = 0) →
      (∀ x, (2^r:ℕ) • x = 0 → f x = 0) → (Set.range f).Finite := by
  obtain ⟨k,h⟩ := gr
  refine ⟨k*81+1,?_⟩
  rintro r d f pd bound u ⟨s,card,grid⟩ van
  by_contra inf
  obtain ⟨t,sub,ct⟩ := Set.Infinite.exists_subset_card_eq inf (k*81+1)
  choose! y hy using (fun z hz => show ∃ x, f x = z from sub hz)
  let D := cost r + t.card*d
  have small : D ≤ 9*(2^r)^2 := by unfold D;rw [ct];have := cost_bound r;omega
  have pos : 0 < D := by unfold D;rw [ct];positivity
  have val (i) (hi : i ∈ t) (x) (hx : x ∈ s) : f (y i+x) = i := by
    rw [map_add,hy i hi,van _ (grid _ hx),add_zero]
  have big : t.card*s.card ≤ k*D^2 := by
    refine Capacity.blocks (d := cost r) (e := d) t s (fun i x => y i + x) (h D pos) ?_ ?_
    · intro i _ x hx
      obtain ⟨p,v,m,z⟩ := a.dyadic sep size r (y i+x)
      refine ⟨_,v.pre (fun x => y i+x),m,fun w hw ne => add_left_cancel (z (y i+w) ?_ ne)⟩
      rw [smul_add,smul_add,grid _ hw,grid _ hx]
    intro i hi x hx j hj
    obtain ⟨g,r,n,z⟩ := b i j
    obtain ⟨c,l,p⟩ := u (y i+x)
    have m := Maps.pull p (r.pre f)
    rw [mul_one] at m
    exact ⟨_,m,mul_ne_zero (pow_ne_zero _ l) (by rwa [val _ hi _ hx]),
      fun ne w hw => by rw [val _ hj _ hw,z ne,mul_zero]⟩
  rw [ct,card] at big
  have q : (k*81+1)*(2^r)^4 ≤ (k*81)*(2^r)^4 :=
    big.trans ((Nat.mul_le_mul_left k (Nat.pow_le_pow_left small 2)).trans_eq (by ring))
  exact (Nat.not_succ_le_self _) (Nat.le_of_mul_le_mul_right q (by positivity))

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Law.rigid
