module

public import BitEllipticMultiplicationOnto
public import BitVeluOrdinaryCharacteristicSource
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Astra 6.2. The two integral traces of a literal composite of
finite Vélu quotients follow from its characteristic equations at
the two correct geometric degrees. Both norm identities are supplied
by the actual point duals. -/
noncomputable section
namespace BitVeluCompositeTraceCriterion
open EllipticOrdinaryLocalMass EllipticQuotientTorsion EllipticOrdinaryDualClearing
open EllipticPrimitiveOrdinaryMass
open scoped Classical WeierstrassCurve.Affine
open EllipticOrdinaryVeluAdditiveSource (two_ne_zero)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 2400

private theorem add_of_equation {X : Type*} [AddCommGroup X] (f g : AddMonoid.End X)
    (n : ℕ) (s : ℤ) (onto : Function.Surjective f) (left : g*f=(n : AddMonoid.End X))
    (ch : f*f-(s:AddMonoid.End X)*f+(n:AddMonoid.End X)=0) :
    f+g=(s:AddMonoid.End X) := by
  have r : (f+g-(s:AddMonoid.End X))*f=0 := by
    rw [sub_mul,add_mul,left]
    calc
      _ = f*f-(s:AddMonoid.End X)*f+(n:AddMonoid.End X) := by abel
      _ = 0 := ch
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := onto x
  have e := DFunLike.congr_fun r y
  change f (f y)+g (f y)-(s:AddMonoid.End X) (f y)=0 at e
  exact sub_eq_zero.mp e

variable {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : EllipticVeluFamily.Source c)
local notation "QQ" => EllipticVeluFamily.actual S
local notation "A" => fun q=>EllipticVeluPointDual.actual S q
local notation "d" => EllipticVeluPointDual.degree S

private theorem left_dual (q : Forms p m) (P : Points (Quotients.base QQ)) :
    ((A q).map) (Quotients.quotient QQ q P)=d q • P :=
  EllipticVeluPointDual.descend_left (EllipticVeluFamily.quotient S q)
    (EllipticVeluPointDual.quotient_onto S q) (d q) (EllipticVeluPointDual.degree_kills S q) P

private theorem positive (q : Forms p m) : 0<d q := by
  letI := S.finite q
  unfold EllipticVeluPointDual.degree
  letI : Nonempty (EllipticGeneratedKernel.generated S.lifts (S.basis q)) := ⟨0⟩
  exact Nat.card_pos

private theorem norm {a b : Forms p m} (g : Points (Quotients.realised QQ b) ≃+ Points (Quotients.realised QQ a)) :
    composite (Q := QQ) (a := a) (b := b) (A a) g *
      composite (Q := QQ) (a := b) (b := a) (A b) g.symm=((d a*d b:ℕ):End (Quotients.base QQ)) := by
  apply AddMonoidHom.ext
  intro P
  change (A a).map (g (Quotients.quotient QQ b ((A b).map (g.symm (Quotients.quotient QQ a P)))))=
    ((d a*d b:ℕ):End (Quotients.base QQ)) P
  rw [(A b).duality,map_nsmul,g.apply_symm_apply,map_nsmul,left_dual S a,
    AddMonoid.End.natCast_apply,mul_nsmul]
  rfl

private theorem frob_reverse (F : FrobeniusDual QQ) :
    F.dual*baseFrobEnd (Quotients.base QQ)=(p:End (Quotients.base QQ)) := by
  let π := baseFrobEnd (Quotients.base QQ)
  let t := EllipticTraceExceptions.trace p m
  have e : F.dual=(t:End (Quotients.base QQ))-π :=
    (eq_sub_iff_add_eq).mpr ((add_comm F.dual π).trans F.trace)
  have commute : F.dual*π=π*F.dual := by
    rw [e]
    apply AddMonoidHom.ext
    intro P
    change (t:End (Quotients.base QQ)) (π P) - π (π P) =
      π ((t:End (Quotients.base QQ)) P - π P)
    rw [map_sub, AddMonoid.End.intCast_apply, AddMonoid.End.intCast_apply, map_zsmul]
  exact commute.trans F.norm

local notation "Z" => End (Quotients.base QQ)

def HasEquation {X : Type*} [AddCommGroup X] (v : AddMonoid.End X) (n : ℕ) : Prop :=
  ∃ s : ℤ,∀ P : X,v (v P)-s • v P+n • P=0

private theorem pointEquation {X : Type*} [AddCommGroup X] (v : AddMonoid.End X) (n : ℕ) (s : ℤ)
    (h : ∀ P : X,v (v P)-s • v P+n • P=0) : v*v-(s:AddMonoid.End X)*v+(n:AddMonoid.End X)=0 := by
  apply AddMonoidHom.ext
  intro P
  change v (v P)-(s:AddMonoid.End X) (v P)+(n:AddMonoid.End X) P=0
  rw [AddMonoid.End.intCast_apply,AddMonoid.End.natCast_apply]
  exact h P

/-- The final arithmetic reduction to two characteristic equations
for the actual geometric composites, at degrees N and pN. -/
theorem actual (F : FrobeniusDual QQ) {a b : Forms p m}
    (g : Points (Quotients.realised QQ b) ≃+ Points (Quotients.realised QQ a)) (p3 : 3<p)
    (first : HasEquation (composite (Q := QQ) (a := a) (b := b) (A a) g) (d a*d b))
    (second : HasEquation (baseFrobEnd (Quotients.base QQ)*
      composite (Q := QQ) (a := a) (b := b) (A a) g) (p*(d a*d b))) :
    Nonempty (CompositeTrace (Q := QQ) F (a := a) (b := b) (A a) (A b) g) := by
  let η : Z := composite (Q := QQ) (a := a) (b := b) (A a) g
  let ξ : Z := composite (Q := QQ) (a := b) (b := a) (A b) g.symm
  let π : Z := baseFrobEnd (Quotients.base QQ)
  let N := d a*d b
  change HasEquation η N at first
  change HasEquation (π*η) (p*N) at second
  obtain ⟨s,hs⟩ := first
  obtain ⟨j,hj⟩ := second
  have left : ξ*η=(N:Z) := by
    simpa only [ξ,η,N,AddEquiv.symm_symm,Nat.mul_comm] using norm S (a := b) (b := a) g.symm
  have right : η*ξ=(N:Z) := norm S (a := a) (b := b) g
  have Npos : 0<N := Nat.mul_pos (positive S a) (positive S b)
  have onto : Function.Surjective η := by
    intro P
    have e := BitEllipticMultiplicationOnto.onto (a:=(FastEllipticShortOrbits.representative (Quotients.base QQ)).1.1)
      (b:=(FastEllipticShortOrbits.representative (Quotients.base QQ)).1.2)
      (FastEllipticShortOrbits.representative (Quotients.base QQ)).2.1
      (two_ne_zero p3) Npos P
    obtain ⟨R,hR⟩ := e
    refine ⟨ξ R,?_⟩
    have E := DFunLike.congr_fun right R
    exact E.trans ((AddMonoid.End.natCast_apply _ _).trans hR)
  have ontoP : Function.Surjective (π*η) :=
    (BitEllipticFrobeniusDual.geometricFrobenius (Quotients.base QQ)).surjective.comp onto
  have combined : (ξ*F.dual)*(π*η)=((p*N:ℕ):Z) := by
    calc
      _ = ξ*(F.dual*π)*η := by simp only [mul_assoc]
      _ = ξ*(p:Z)*η := by rw [frob_reverse S F]
      _ = (p:Z)*(ξ*η) := by rw [←(Nat.cast_commute p ξ).eq,mul_assoc]
      _ = (p:Z)*(N:Z) := congrArg (fun h : Z => (p:Z)*h) left
      _ = _ := by
        apply AddMonoidHom.ext
        intro P
        change (p:Z) ((N:Z) P) = ((p*N:ℕ):Z) P
        simp only [AddMonoid.End.natCast_apply, mul_nsmul] <;> exact smul_comm _ _ _
  exact ⟨⟨s,j,add_of_equation η ξ N s onto left (pointEquation η N s hs),
    add_of_equation (π*η) (ξ*F.dual) (p*N) j ontoP combined (pointEquation (π*η) (p*N) j hj)⟩⟩

end BitVeluCompositeTraceCriterion

set_option linter.hashCommand false in
#print axioms BitVeluCompositeTraceCriterion.actual
