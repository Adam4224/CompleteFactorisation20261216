module

public import EllipticOrdinaryDualClearing

@[expose] public section

/-! Astra 6.2. The original elliptic counting comparison follows from
the primitive quotient and dual diagrams on the sampled curve strata.
The rational scalar intertwiners are computed from their two traces. -/
noncomputable section
namespace EllipticPrimitiveOrdinaryMass
open EllipticTraceExceptions EllipticOrdinaryTarget EllipticOrdinaryLocalMass
open EllipticQuotientTorsion EllipticQuotientAutomorphisms EllipticQuotientFaithful
open EllipticSeparableOrdinaryMass EllipticOrdinaryDualClearing
open FastEllipticPublished FastEllipticShortOrbits GuardedEllipticArithmetic
open WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve.Affine
set_option autoImplicit false
set_option maxHeartbeats 9400000
set_option maxRecDepth 15000

structure QuotientDual {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (q : Forms p m) where
  map : Points (Q.realised q) →+ Points Q.base
  degree : ℕ
  unit : ¬p∣degree
  duality : ∀ P : Points (Q.realised q), Q.quotient q (map P)=degree • P
  quotientCommutes : ∀ P : Points Q.base,
    Q.quotient q (baseFrobenius Q.base P)=baseFrobenius (Q.realised q) (Q.quotient q P)
  dualCommutes : ∀ P : Points (Q.realised q),
    map (baseFrobenius (Q.realised q) P)=baseFrobenius Q.base (map P)

def composite {p m : ℕ} [Fact p.Prime] {Q : Quotients p m}
    {a b : Forms p m} (A : QuotientDual Q a)
    (g : Points (Q.realised b) ≃+ Points (Q.realised a)) : End Q.base :=
  A.map.comp (g.toAddMonoidHom.comp (Q.quotient b))

structure CompositeTrace {p m : ℕ} [Fact p.Prime] {Q : Quotients p m}
    (F : FrobeniusDual Q) {a b : Forms p m} (A : QuotientDual Q a) (B : QuotientDual Q b)
    (g : Points (Q.realised b) ≃+ Points (Q.realised a)) where
  s : ℤ
  j : ℤ
  sum : composite A g+composite B g.symm=(s:End Q.base)
  product : baseFrobEnd Q.base*composite A g+composite B g.symm*F.dual=(j:End Q.base)

def CompositeTrace.reverse {p m : ℕ} [Fact p.Prime] {Q : Quotients p m}
    {F : FrobeniusDual Q} {a b : Forms p m} {A : QuotientDual Q a} {B : QuotientDual Q b}
    {g : Points (Q.realised b) ≃+ Points (Q.realised a)}
    (T : CompositeTrace F A B g) : CompositeTrace F B A g.symm := by
  refine ⟨T.s,T.s*trace p m-T.j,?_,?_⟩
  · rw [AddEquiv.symm_symm]
    apply AddMonoidHom.ext
    intro P
    have e := congrArg (fun W : End Q.base => W P) T.sum
    change composite A g P+composite B g.symm P=(T.s:End Q.base) P at e
    exact (add_comm _ _).trans e
  · rw [AddEquiv.symm_symm]
    apply AddMonoidHom.ext
    intro P
    let η := composite A g
    let ξ := composite B g.symm
    let π := baseFrobEnd Q.base
    have es (X : Points Q.base) : η X+ξ X=T.s • X :=
      (congrArg (fun W : End Q.base => W X) T.sum).trans (AddMonoid.End.intCast_apply _ _)
    have et : π P+F.dual P=trace p m • P :=
      (congrArg (fun W : End Q.base => W P) F.trace).trans (AddMonoid.End.intCast_apply _ _)
    have ej : π (η P)+ξ (F.dual P)=T.j • P :=
      (congrArg (fun W : End Q.base => W P) T.product).trans (AddMonoid.End.intCast_apply _ _)
    change π (ξ P)+η (F.dual P)=((T.s*trace p m-T.j:ℤ):End Q.base) P
    rw [AddMonoid.End.intCast_apply,sub_zsmul]
    apply (eq_sub_iff_add_eq).mpr
    calc
      _ = (π (ξ P)+η (F.dual P))+(π (η P)+ξ (F.dual P)) := by rw [ej]
      _ = π (η P+ξ P)+(η (F.dual P)+ξ (F.dual P)) := by rw [map_add]; abel
      _ = T.s • (π P+F.dual P) := by rw [es,es,map_zsmul,zsmul_add]
      _ = _ := by rw [et,←mul_zsmul]

abbrev MapCommutes {p m : ℕ} [Fact p.Prime] {a b : Curves p m} (g : Points a ≃+ Points b) :=
  ∀ P, g (baseFrobenius a P)=baseFrobenius b (g P)

theorem reverseCommutes {p m : ℕ} [Fact p.Prime] {a b : Curves p m}
    (g : Points a ≃+ Points b) (eq : MapCommutes g) : MapCommutes g.symm := by
  intro P
  apply g.injective
  rw [g.apply_symm_apply,eq,g.apply_symm_apply]

def DualNumerator.ofComposition {p m : ℕ} [Fact p.Prime] {Q : Quotients p m}
    {F : FrobeniusDual Q} {a b : Forms p m} (A : QuotientDual Q a) (B : QuotientDual Q b)
    (g : Points (Q.realised b) ≃+ Points (Q.realised a)) (gF : MapCommutes g)
    (T : CompositeTrace F A B g) : DualNumerator Q F a b g.toAddMonoidHom where
  eta := composite A g
  dual := composite B g.symm
  s := T.s
  j := T.j
  degree := A.degree
  degreeUnit := A.unit
  commute := by
    apply AddMonoidHom.ext
    intro P
    change baseFrobenius Q.base (A.map (g (Q.quotient b P))) =
      A.map (g (Q.quotient b (baseFrobenius Q.base P)))
    rw [B.quotientCommutes,gF,A.dualCommutes]
  etaTrace := T.sum
  productTrace := T.product
  quotient P := A.duality (g (Q.quotient b P))

def RationalIso.fromDuals {p m : ℕ} [Fact p.Prime] {Q : Quotients p m}
    {F : FrobeniusDual Q} (neg : discriminant p m<0) (ord : ordinaryTrace p m)
    {a b : Forms p m} (A : QuotientDual Q a) (B : QuotientDual Q b)
    (g : Points (Q.realised b) ≃+ Points (Q.realised a)) (gF : MapCommutes g)
    (T : CompositeTrace F A B g) : RationalIso Q a b :=
  ⟨g,fromDual Q F neg ord (DualNumerator.ofComposition A B g gF T),
    fromDual Q F neg ord (DualNumerator.ofComposition B A g.symm
      (reverseCommutes g gF) T.reverse)⟩

theorem equalCommutes {p m : ℕ} [Fact p.Prime] {a b : Curves p m} (e : a=b) :
    MapCommutes (pointsEq e) := by cases e; intro P; rfl

private lemma coordinates_injective {p m : ℕ} [Fact p.Prime] (c : Curves p m) :
    Function.Injective (fun P : Points c=>coordinates P) := by
  intro P Q e
  cases P <;> cases Q
  · rfl
  · cases e
  · cases e
  · simp only [Point.some.injEq]
    simpa only [coordinates,RawPoint.affine.injEq] using e

private lemma powerScaleCommutes {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ)
    (P : RawPoint (Closure p)) :
    (scaleRaw u P).map (fun z => z^p)=scaleRaw u (P.map (fun z => z^p)) := by
  have up : (scalarOfUnit u)^p=scalarOfUnit u := by
    unfold scalarOfUnit
    rw [←map_pow,ZMod.pow_card]
  cases P
  · rfl
  · simp only [scaleRaw,RawPoint.map,RawPoint.affine.injEq,mul_pow]
    constructor
    · rw [←pow_mul,Nat.mul_comm 2 p,pow_mul,up]
    · rw [←pow_mul,Nat.mul_comm 3 p,pow_mul,up]

theorem scaledCommutes {p m : ℕ} [Fact p.Prime] {c : Curves p m}
    (u : Auto c) (g : Points c ≃+ Points c)
    (shape : ∀ P, coordinates (g P)=scaleRaw u.1 (coordinates P)) : MapCommutes g := by
  intro P
  apply coordinates_injective c
  change coordinates (g (baseFrobenius c P))=coordinates (baseFrobenius c (g P))
  rw [shape,show coordinates (baseFrobenius c P)=(coordinates P).map (fun z=>z^p) from
    EllipticFrobeniusGroup.frobCoordinates _ _ _ _,show coordinates (baseFrobenius c (g P))=
      (coordinates (g P)).map (fun z=>z^p) from
    EllipticFrobeniusGroup.frobCoordinates _ _ _ _,shape,powerScaleCommutes]

structure ScaledTraces {p m : ℕ} [Fact p.Prime] {Q : Quotients p m} (F : FrobeniusDual Q)
    {q : Forms p m} (A : QuotientDual Q q) (u : Auto (Q.realised q)) where
  points : Points (Q.realised q) ≃+ Points (Q.realised q)
  shape : ∀ P,coordinates (points P)=scaleRaw u.1 (coordinates P)
  traces : CompositeTrace F A A points

structure AtBase (p m : ℕ) [Fact p.Prime] (base : Curves p m) where
  Q : Quotients p m
  usesBase : Q.base=base
  F : FrobeniusDual Q
  dual : ∀ q : Forms p m, QuotientDual Q q
  matched : ∀ q r (e : Q.realised r=Q.realised q),
    Nonempty (CompositeTrace F (dual q) (dual r) (pointsEq e))
  scaled : ∀ q (u : Auto (Q.realised q)), Nonempty (ScaledTraces F (dual q) u)

def Geometry : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ m,centred p m → ordinaryTrace p m →
    ∀ c : Curves p m, Nonempty (AtBase p m c)

def weakGeometry {p m : ℕ} [Fact p.Prime] (neg : discriminant p m<0) (ord : ordinaryTrace p m)
    {c : Curves p m} (D : AtBase p m c) : EllipticSeparableOrdinaryMass.AtBase p m c where
  Q := D.Q
  usesBase := D.usesBase
  coincident q r e := by
    obtain ⟨T⟩ := D.matched q r e
    let I := RationalIso.fromDuals neg ord (D.dual q) (D.dual r) (pointsEq e) (equalCommutes e) T
    exact ⟨I.forward,I.backward⟩
  automorphism q u := by
    obtain ⟨T⟩ := D.scaled q u
    let I := RationalIso.fromDuals neg ord (D.dual q) (D.dual q) T.points
      (scaledCommutes u T.points T.shape) T.traces
    exact ⟨I,T.shape⟩

theorem separableGeometry (geometry : Geometry) : SeparableGeometry := by
  intro p hp p3 m mid ord c
  obtain ⟨D⟩ := geometry p p3 m mid ord c
  exact ⟨weakGeometry (discrRange hp.out.pos mid).2.1 ord D⟩

theorem lower (traceExists : TraceExistence) (geometry : Geometry) : OrdinaryMassLower :=
  EllipticSeparableOrdinaryMass.lower traceExists (separableGeometry geometry)

end EllipticPrimitiveOrdinaryMass
set_option linter.hashCommand false in
#print axioms EllipticPrimitiveOrdinaryMass.lower
