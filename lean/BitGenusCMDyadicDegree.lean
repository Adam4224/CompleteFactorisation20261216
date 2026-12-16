module

public import BitGenusCMDyadicRigidity

@[expose] public section

/-! Balanced binary splitting gives a quadratic degree bound for a fixed
finite family of homomorphisms with variable integer coefficients. -/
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

def AlgebraicMap (A : G → I → K) (B : H → J → K) (f : G →+ H) :=
  ∃ d, Maps A (fun x => B (f x)) d

variable {Y : Type} (f : Y → G →+ H)
def combine (s : Finset Y) (u : Y → ℤ) : G →+ H := ∑ i ∈ s, u i • f i

theorem Law.signs (a : Law A) (b : Law B)
    (neg : ∃ m, Maps B (fun y => B (-y)) m) (v : ∀ i, AlgebraicMap A B (f i))
    (s : Finset Y) : ∃ d : ℕ, 0 < d ∧ ∀ u : Y → ℤ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) →
      Maps A (fun x => B (combine f s u x)) d := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,by decide,fun u _ => ?_⟩
    simp only [combine,Finset.sum_empty,AddMonoidHom.zero_apply]
    exact (Maps.const A (B 0)).pad a.ne (by decide)
  | @insert i s hi ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨e,p⟩ := v i
    obtain ⟨m,t⟩ := neg
    let l := e+e*m
    refine ⟨(l+d)*2,by omega,fun u hu => ?_⟩
    have r : Maps A (fun x => B ((u i • f i) x)) l := by
      obtain ⟨g,k⟩ := hu i
      rcases (show u i = -1 ∨ u i = 0 ∨ u i = 1 by omega) with z|z|z
      · simp only [z,neg_one_smul,AddMonoidHom.neg_apply]
        exact (p.trans (t.pre (f i))).pad a.ne (Nat.le_add_left _ _)
      · simp only [z,zero_smul,AddMonoidHom.zero_apply]
        exact (Maps.const A (B 0)).pad a.ne (Nat.zero_le _)
      simp only [z,one_smul]
      exact p.pad a.ne (Nat.le_add_right _ _)
    simp only [combine,Finset.sum_insert hi,AddMonoidHom.add_apply]
    exact b.add (f := (u i • f i)) (g := combine f s u) r (h u hu)

theorem Law.degree (a : Law A) (b : Law B)
    (neg : ∃ m, Maps B (fun y => B (-y)) m) (v : ∀ i, AlgebraicMap A B (f i))
    (s : Finset Y) : ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, ∀ u : Y → ℤ,
      (∀ i, -(2^k) ≤ u i ∧ u i ≤ 2^k) →
      Maps A (fun x => B (combine f s u x)) (d*(2^k)^2) := by
  obtain ⟨d,hd,h⟩ := a.signs f b neg v s
  refine ⟨d,hd,?_⟩
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro u hu
    let l := fun i => u i / 2
    let r := fun i => u i - l i
    have split (i) : (-(2^k) ≤ l i ∧ l i ≤ 2^k) ∧ (-(2^k) ≤ r i ∧ r i ≤ 2^k) := by
      have q := hu i
      rw [pow_succ] at q
      unfold r l
      omega
    have eq : combine f s u = combine f s l + combine f s r := by
      unfold combine
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← add_smul];unfold r;rw [add_sub_cancel]
    rw [eq,show d*(2^(k+1))^2 = (d*(2^k)^2+d*(2^k)^2)*2 by ring]
    exact b.add (f := combine f s l) (g := combine f s r)
      (ih l fun i => (split i).1) (ih r fun i => (split i).2)

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Law.degree
