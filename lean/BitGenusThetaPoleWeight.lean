module

public import BitGenusThetaPrincipalParts

@[expose] public section

/-! Pole weights on the affine quintic. Give the two coordinates
weights two and five, respectively. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark Polynomial Module
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
variable {U K : Type} [Field K]

structure Quintic (x y : U → K) (i : U → U) where
  cover : Cover x i
  two : (2 : K) ≠ 0
  f : K[X]
  deg : f.natDegree = 5
  eq : ∀ z, y z ^ 2 = f.eval (x z)
  odd : ∀ z, y (i z) = -y z
  nz : ∀ z, i z ≠ z → y z ≠ 0

namespace Quintic

def Weight (a : K[X]) (d n : ℕ) := a = 0 ∨ 2*a.natDegree + d ≤ n

variable {a b : K[X]} {d e m n : ℕ}

theorem Weight.mono (h : Weight a d m) (mn : m ≤ n) : Weight a d n :=
  h.imp_right (fun l => l.trans mn)

theorem Weight.add (h : Weight a d n) (g : Weight b d n) : Weight (a+b) d n := by
  rcases h with rfl|h
  · rwa [zero_add]
  rcases g with rfl|g
  · rw [add_zero];exact .inr h
  right
  have := natDegree_add_le a b
  omega

theorem Weight.scale (h : Weight a d n) (c : K) : Weight (C c * a) d n := by
  rcases h with rfl|h
  · left;rw [mul_zero]
  right
  have := natDegree_C_mul_le c a
  omega

theorem Weight.mul (h : Weight a d m) (g : Weight b e n) : Weight (a*b) (d+e) (m+n) := by
  rcases h with rfl|h
  · left;rw [zero_mul]
  rcases g with rfl|g
  · left;rw [mul_zero]
  right
  have := natDegree_mul_le (p := a) (q := b)
  omega

variable {x y : U → K} {i : U → U} (Q : Quintic x y i)

include Q in
theorem odd_product (h : Weight a 5 m) (g : Weight b 5 n) :
    Weight (a*b*Q.f) 0 (m+n) := by
  rcases h.mul g with z|l
  · left;rw [z,zero_mul]
  right
  have := natDegree_mul_le (p := a*b) (q := Q.f)
  have := Q.deg
  omega

def pole (x y : U → K) (n : ℕ) : Submodule K (U → K) where
  carrier := {g | ∃ a b : K[X], Weight a 0 n ∧ Weight b 5 n ∧
    ∀ u, g u = a.eval (x u) + b.eval (x u) * y u}
  zero_mem' := ⟨0,0,.inl rfl,.inl rfl,fun u => by simp⟩
  add_mem' := by
    rintro g h ⟨a,b,ha,hb,e⟩ ⟨c,d,hc,hd,l⟩
    exact ⟨a+c,b+d,ha.add hc,hb.add hd,fun u => by
      rw [Pi.add_apply,e,l,eval_add,eval_add,add_mul,add_add_add_comm]⟩
  smul_mem' := by
    rintro c g ⟨a,b,ha,hb,e⟩
    exact ⟨C c*a,C c*b,ha.scale c,hb.scale c,fun u => by
      rw [Pi.smul_apply,smul_eq_mul,e,eval_mul,eval_mul,eval_C,mul_add,mul_assoc]⟩

def filtration (Q : Quintic x y i) : Filtration x where
  pole := pole x y
  mono := by
    rintro m n le g ⟨a,b,ha,hb,e⟩
    exact ⟨a,b,ha.mono le,hb.mono le,e⟩
  one := ⟨1,0,.inr (by simp),.inl rfl,fun u => by simp⟩
  doublePole := ⟨X,0,.inr (by simp),.inl rfl,fun u => by simp⟩
  mul := by
    rintro m n g h ⟨a,b,ha,hb,e⟩ ⟨c,d,hc,hd,t⟩
    refine ⟨a*c + b*d*Q.f,a*d+b*c,(ha.mul hc).add (Q.odd_product hb hd),
      (ha.mul hd).add (hb.mul hc),fun u => ?_⟩
    rw [Pi.mul_apply,e,t]
    simp only [eval_add,eval_mul,← Q.eq]
    ring

include Q in
theorem stable (n : ℕ) : ∀ g ∈ pole x y n, g ∘ i ∈ pole x y n := by
  rintro g ⟨a,b,ha,hb,e⟩
  refine ⟨a,C (-1)*b,ha,hb.scale _,fun u => ?_⟩
  rw [Function.comp_apply,e,Q.cover.same,Q.odd,eval_mul,eval_C]
  ring

end Quintic
end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.Quintic.filtration
