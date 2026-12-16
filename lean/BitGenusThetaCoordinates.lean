module

public import BitGenusThetaSections

@[expose] public section

/-! The branch is sent to infinity by a fractional linear transformation.
Obtain a compatible geometric chart from two spaces of functions, without
assuming the existence of a plane model or a regular coordinate formula. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark BitGenusSemilinearChart CantorPointCountBase
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500

variable {K : Type} [Field K]

def param : Option K → K → Option K
  | none, t => some t
  | some b, t => if t = 0 then none else some (b + t⁻¹)

theorem avoids (b : Option K) (t : K) : param b t ≠ b := by
  cases b with
  | none => simp [param]
  | some b =>
    by_cases h : t = 0
    · simp [param,h]
    simp [param,h]

theorem param_inj (b : Option K) : Function.Injective (param b) := by
  intro t u e
  cases b with
  | none => exact Option.some.inj e
  | some b =>
    by_cases h : t = 0 <;> by_cases g : u = 0 <;> simp_all [param]

theorem fills {b z : Option K} (ne : z ≠ b) : ∃ t, param b t = z := by
  cases b with
  | none =>
    cases z with
    | none => contradiction
    | some z => exact ⟨z,rfl⟩
  | some b =>
    cases z with
    | none => exact ⟨0,by simp [param]⟩
    | some z =>
      have h : z - b ≠ 0 := sub_ne_zero.mpr (fun e => ne (congrArg some e))
      exact ⟨(z-b)⁻¹,by simp [param,h]⟩

theorem param_map (σ : K →+* K) {b : Option K} (h : b.map σ = b) (t : K) :
    (param b t).map σ = param b (σ t) := by
  cases b with
  | none => rfl
  | some b =>
    have hb : σ b = b := Option.some.inj h
    by_cases e : t = 0 <;> simp [param,e,hb]

variable {D : Curve} {p : ℕ} [Fact p.Prime] [CharP K p]

structure Line (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (D : Curve) where
  q : D.Point → Option K
  onto : Function.Surjective q
  fibers : ∀ u v, q v = q u ↔ v = u ∨ v = D.invol u
  base : ∀ u, q (D.F u) = (q u).map (frobenius K p)

namespace Line

variable (B : Line p K D) (r : Mark D)

theorem disjoint (u : Away r) : B.q u.val ≠ B.q r.point := fun e =>
  u.property (((B.fibers _ _).mp e).elim id (fun h => h.trans r.branch))

def x (u : Away r) : K := (fills (B.disjoint r u)).choose

theorem param_x (u : Away r) : param (B.q r.point) (B.x r u) = B.q u.val :=
  (fills (B.disjoint r u)).choose_spec

theorem x_frob (u : Away r) : B.x r (affineF r u) = frobenius K p (B.x r u) := by
  apply param_inj (B.q r.point)
  have h := (B.base r.point).symm.trans (congrArg B.q r.fixed)
  rw [B.param_x,← param_map _ h,B.param_x]
  exact B.base _

theorem five (r : Mark D) (six : Nat.card {u // D.invol u = u} = 6) :
    Nat.card {u : Away r // affineFlip r u = u} = 5 := by
  let : Finite {u // D.invol u = u} := (Nat.card_ne_zero.mp (by rw [six]; decide)).2
  let : Fintype {u // D.invol u = u} := Fintype.ofFinite _
  let b : {u // D.invol u = u} := ⟨r.point,r.branch⟩
  let e : {u : Away r // affineFlip r u = u} ≃ {u // u ≠ b} := {
    toFun z := ⟨⟨z.val.val,congrArg Subtype.val z.property⟩,fun h => z.val.property (congrArg Subtype.val h)⟩
    invFun z := ⟨⟨z.val.val,fun h => z.property (Subtype.ext h)⟩,Subtype.ext z.val.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e]
  rw [← Nat.card_congr (Equiv.optionSubtypeNe b),Nat.card_eq_fintype_card,Fintype.card_option] at six
  rw [Nat.card_eq_fintype_card]
  omega

theorem cover (six : Nat.card {u // D.invol u = u} = 6) : Cover (B.x r) (affineFlip r) where
  onto := by
    intro t
    obtain ⟨v,hv⟩ := B.onto (param (B.q r.point) t)
    have ne : v ≠ r.point := fun h => avoids _ _ (hv.symm.trans (congrArg B.q h))
    exact ⟨⟨v,ne⟩,param_inj (B.q r.point) ((B.param_x r _).trans hv)⟩
  fibers u v := by
    rw [← (param_inj (B.q r.point)).eq_iff,B.param_x,B.param_x,B.fibers,
      Subtype.ext_iff,Subtype.ext_iff]
    rfl
  square u := Subtype.ext (D.square _)
  five := five r six

structure Functions (B : Line p K D) (r : Mark D) extends Spaces (B.x r) (affineFlip r) where
  frobenius_stable : ∀ g ∈ V, ∃ h ∈ V, ∀ u, g (affineF r u) = frobenius K p (h u)

variable [IsAlgClosed K]

theorem coordinates (L : B.Functions r) (six : Nat.card {u // D.invol u = u} = 6)
    (two : (2:K) ≠ 0) :
    ∃ A : Coordinates p K r, ∀ u, (A.e u).val.1 = B.x r u := by
  have H := B.cover r six
  obtain ⟨y,mem,nz,neg⟩ := choose_y H L.toSpaces
  obtain ⟨a,equation_y⟩ := equation H L.toSpaces two mem nz neg
  obtain ⟨deg,sf⟩ := good H two nz neg equation_y
  let e : Away r ≃ AffinePoint a.val :=
    Equiv.ofBijective _ (bijective H L.toSpaces two mem nz neg equation_y)
  have act (u : Away r) : inCoordinates e (e u) = e (affineF r u) := by simp [inCoordinates]
  obtain ⟨g,hg,s⟩ := L.frobenius_stable y mem
  have anti (u : Away r) : g (affineFlip r u) = -g u := by
    have comm : affineF r (affineFlip r u) = affineFlip r (affineF r u) := Subtype.ext (D.comm _)
    apply (frobenius K p).injective
    rw [← s,comm,neg,map_neg,← s]
  obtain ⟨c,hc⟩ := anti_line H L.toSpaces two mem nz neg hg anti
  refine ⟨⟨a.val,deg,sf,e,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro u
    exact Subtype.ext (Prod.ext (H.same u) (neg u))
  · refine ⟨Polynomial.X,0,fun P => ?_⟩
    obtain ⟨u,rfl⟩ := e.surjective P
    dsimp only
    rw [act,Polynomial.eval_X,Polynomial.eval_zero,mul_zero,add_zero]
    exact B.x_frob r u
  · refine ⟨0,Polynomial.C (frobenius K p c),fun P => ?_⟩
    obtain ⟨u,rfl⟩ := e.surjective P
    dsimp only
    rw [act,Polynomial.eval_zero,zero_add,Polynomial.eval_C]
    change y (affineF r u) = frobenius K p (y u) * _
    rw [s,hc,map_mul,mul_comm]
  · refine ⟨Polynomial.X,0,fun P => ?_⟩
    obtain ⟨P,rfl⟩ := (inCoordinates e).surjective P
    obtain ⟨u,rfl⟩ := e.surjective P
    dsimp only
    rw [Equiv.symm_apply_apply,act,Polynomial.eval_X,Polynomial.eval_zero,mul_zero,add_zero]
    exact (B.x_frob r u).symm

end Line
end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.Line.coordinates
