module

public import BitGenusCMCurveGrowth
public import BitGenusTwoTorsion

@[expose] public section

/-! Doubling separates a coset of the dyadic division group in degree O(4^r). -/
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

def Separates (A : G → I → K) :=
  ∀ x y, ∃ f, Rep A 1 f ∧ f x ≠ 0 ∧ (x ≠ y → f y = 0)

theorem Separates.two (a : Separates A) (size : Nat.card (Two G) = 16) (x : G) :
    ∃ f, Rep A 16 f ∧ f x ≠ 0 ∧ ∀ y, y+y = x+x → f y ≠ 0 → y = x := by
  let : Finite (Two G) := (Nat.card_ne_zero.mp (by rw [size];decide)).2
  let : Fintype (Two G) := Fintype.ofFinite _
  choose f h nz z using fun t : Two G => a x (x+t.val)
  have r := Rep.product Finset.univ (fun i _ => h i)
  rw [mul_one,Finset.card_univ,← Nat.card_eq_fintype_card,size] at r
  refine ⟨_,r,Finset.prod_ne_zero_iff.mpr (fun i _ => nz i),fun y e v => ?_⟩
  by_contra ne
  let t : Two G := ⟨y-x,by rw [sub_add_sub_comm,e,sub_self]⟩
  have b : x+t.val = y := add_sub_cancel _ _
  exact v (Finset.prod_eq_zero (Finset.mem_univ t)
    (by have u := z t; rw [b] at u; exact u (Ne.symm ne)))

def cost : ℕ → ℕ
  | 0 => 0
  | r+1 => 16+4*cost r

theorem cost_bound (r : ℕ) : cost r + 8 ≤ 8*(2^r)^2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [cost,pow_succ 2 r,mul_pow];omega

theorem Law.dyadic (a : Law A) (s : Separates A) (size : Nat.card (Two G) = 16)
    (r : ℕ) (x : G) :
    ∃ f, Rep A (cost r) f ∧ f x ≠ 0 ∧ ∀ y, (2^r:ℕ) • y = (2^r:ℕ) • x → f y ≠ 0 → y = x := by
  induction r generalizing x with
  | zero => exact ⟨_,Rep.const _ 1,one_ne_zero,fun _ e _ => by simpa using e⟩
  | succ r ih =>
    obtain ⟨f,u,n,z⟩ := ih (x+x)
    obtain ⟨g,v,m,w⟩ := s.two size x
    obtain ⟨c,b,h⟩ := a.add (f := id) (g := id) (Maps.same A) (Maps.same A) x
    have t := Maps.pull h (u.pre (fun x => x+x))
    refine ⟨_,v.mul t,mul_ne_zero m (mul_ne_zero (pow_ne_zero _ b) n),fun y e nz => ?_⟩
    apply w y _ (left_ne_zero_of_mul nz)
    apply z (y+y) _ (right_ne_zero_of_mul (right_ne_zero_of_mul nz))
    rwa [pow_succ,mul_smul,mul_smul,two_smul,two_smul] at e

omit [AddCommGroup G] [AddCommGroup H] in
theorem Separates.pull (b : Separates B) (f : G → H) (inj : Function.Injective f)
    (h : Maps A (fun x => B (f x)) 1) : Separates A := by
  intro x y
  obtain ⟨g,r,n,z⟩ := b (f x) (f y)
  obtain ⟨c,t,u⟩ := h x
  exact ⟨_,Maps.pull u (r.pre f),mul_ne_zero (pow_ne_zero _ t) n,
    fun e => by rw [z (inj.ne e),mul_zero]⟩

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Law.dyadic
