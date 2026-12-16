module

public import BitGenusCMFixedSlope

@[expose] public section

/-! Homogeneous local descriptions of sums, inverses and powers of projective maps. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K]  {n m i j : ℕ}

variable {I G : Type} [AddCommGroup G] {W : G → I → K} {D : Model W}
variable {d e : ℕ} {Y : X → D.Carrier}

variable {Z P : X → D.Carrier}


def Local (D : Model W) (Y Z : X → D.Carrier) := ∃ d, ∀ x : X,
  ∃ A : (I → K) → I → K, (∀ i, Form d (fun V => A V i)) ∧
    ∃ u : X → K, u x ≠ 0 ∧ ∀ y, A (D.vec (Y y)) = u y • D.vec (Z y)

theorem identity (Y : X → D.Carrier) : Local D Y Y :=
  ⟨1,fun _ => ⟨id,Form.coord,fun _ => 1,one_ne_zero,fun _ => (one_smul _ _).symm⟩⟩

theorem const (Y : X → D.Carrier) (a) : Local D Y (fun _ => a) :=
  ⟨0,fun _ => ⟨fun _ => D.vec a,fun _ => .const _,fun _ => 1,one_ne_zero,fun _ => (one_smul _ _).symm⟩⟩

theorem Local.add (p : Local D Y Z) (q : Local D Y P) (r : D.Regular) :
    Local D Y (fun x => Z x + P x) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,g⟩ := q
  refine ⟨d+d+(e+e),fun x => ?_⟩
  obtain ⟨A,a,u,hu,b⟩ := h x
  obtain ⟨B,c,v,hv,t⟩ := g x
  obtain ⟨j,hj⟩ := D.complete (Z x) (P x)
  choose w f using fun y => D.col_vec (Z y) (P y) j
  have ne : w x ≠ 0 := fun eq => hj ((f x).trans (by rw [eq,zero_smul]))
  refine ⟨fun V => D.col j (A V) (B V),fun i => r.column a c i j,
    fun y => (u y ^ 2*v y ^ 2)*w y,mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)) ne,fun y => ?_⟩
  dsimp only
  rw [b,t,D.scale,f,smul_smul]

theorem Local.neg (p : Local D Y Z) (r : D.Regular) : Local D Y (fun x => - Z x) := by
  obtain ⟨d,h⟩ := p
  refine ⟨d*1,fun x => ?_⟩
  obtain ⟨A,a,u,hu,b⟩ := h x
  choose w t f using fun y => norm_spec (D.rev (D.vec (Z y)))
  refine ⟨fun V => D.rev (A V),fun i => (r.rev i).comp a,fun y => u y*(w y)⁻¹,
    mul_ne_zero hu (inv_ne_zero (t x)),fun y => ?_⟩
  have v : D.vec (-Z y) = w y • D.rev (D.vec (Z y)) := f y
  dsimp only
  rw [b,v,smul_smul,mul_assoc,inv_mul_cancel₀ (t y),mul_one]
  exact funext fun i => by simpa using (r.rev i).scale (u y) (D.vec (Z y))

theorem Local.power (p : Local D Y Z) {s : G →+ G} {q} (L : D.Power s q)
    (t : ∀ i, Form q (fun X => L.F X i)) : Local D Y (fun x => L.hom (Z x)) := by
  obtain ⟨d,h⟩ := p
  refine ⟨d*q,fun x => ?_⟩
  obtain ⟨A,a,u,hu,b⟩ := h x
  choose w g f using fun y => L.repr (Z y)
  refine ⟨fun V => L.F (A V),fun i => (t i).comp a,fun y => u y^q*(w y)⁻¹,
    mul_ne_zero (pow_ne_zero _ hu) (inv_ne_zero (g x)),fun y => ?_⟩
  have v : D.vec (L.hom (Z y)) = w y • L.F (D.vec (Z y)) := f y
  dsimp only
  rw [b,v,smul_smul,mul_assoc,inv_mul_cancel₀ (g y),mul_one]
  exact funext fun i => (t i).scale (u y) (D.vec (Z y))
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.Local.power
