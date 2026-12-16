module

public import EllipticQuotientFaithful

@[expose] public section

/-! Astra 6.2. Eight-torsion coordinates detect the actual short-model
automorphisms. This supplies the stabilizer injection without a geometric
faithfulness or an endomorphism-ring counting hypothesis. -/
noncomputable section
namespace EllipticQuotientAutomorphisms
open EllipticTraceExceptions EllipticOrdinaryLocalMass EllipticLocalLatticeGlue
open EllipticPrimeLocalBasis EllipticPrimeToPComparison EllipticQuotientTorsion
open EllipticQuotientFaithful FastEllipticShortOrbits GuardedEllipticArithmetic
open EllipticAffineFrobeniusPoints WeierstrassCurve.Affine
open EllipticFrobeniusGroup (affineEq)
open scoped Classical Matrix WeierstrassCurve.Affine
set_option autoImplicit false
set_option maxHeartbeats 9800000
set_option maxRecDepth 11500

abbrev Closure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

def divisionVector (z : ℤ) : Coords := Pi.single 0 ((z:ℚ)/8)

def divisionAddress {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (q : Forms p m)
    (z : ℤ) : Coords := reciprocal (Q.basis q).C *ᵥ divisionVector z

def divisionAdd {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (q : Forms p m) :
    ℤ →+ Coords where
  toFun := divisionAddress Q q
  map_zero' := by
    have z : divisionVector 0=0 := by ext i; fin_cases i <;> simp [divisionVector]
    rw [divisionAddress,z,Matrix.mulVec_zero]
  map_add' u v := by
    have add : divisionVector (u+v)=divisionVector u+divisionVector v := by
      ext i
      by_cases e : i=0
      · subst i
        simp [divisionVector,add_div]
      · simp [divisionVector,e,add_div]
    simp only [divisionAddress,add,Matrix.mulVec_add]

def divisionPoint {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (q : Forms p m) :
    ℤ →+ Points (Q.realised q) := (Q.quotient q).comp ((Q.lift 2).comp (divisionAdd Q q))

lemma detection {p m : ℕ} [Fact p.Prime] (p3 : 3<p) (Q : Quotients p m) (q : Forms p m)
    (z : ℤ) : divisionPoint Q q z=0 ↔ integral 2 ((z:ℚ)/8) := by
  change Q.quotient q (Q.lift 2 (divisionAddress Q q z))=0 ↔ _
  rw [Q.kernel 2 (by decide) (by omega),divisionAddress,Matrix.mulVec_mulVec,
    reciprocalRight (normalizationNe (Q.basis q)),Matrix.one_mulVec]
  constructor
  · intro h
    exact h 0
  · intro h i
    fin_cases i
    · exact h
    · exact int 2 (by decide) 0

lemma denominatorEven (a b : ℤ) (b0 : 0<b) (cop : a.natAbs.Coprime b.natAbs)
    (even : (2:ℤ)∣b) : ¬integral 2 ((a:ℚ)/b) := by
  intro h
  apply h
  apply Int.natCast_dvd_natCast.mp
  rwa [Rat.den_div_eq_of_coprime b0 cop]

lemma notSmallDivisions (z : ℤ) (small : z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=6) :
    ¬integral 2 ((z:ℚ)/8) := by
  rcases small with rfl|rfl|rfl|rfl|rfl
  · exact denominatorEven 1 8 (by decide) (by decide) (by decide)
  · rw [show ((2:ℤ):ℚ)/8=(((1:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
    exact denominatorEven 1 4 (by decide) (by decide) (by decide)
  · exact denominatorEven 3 8 (by decide) (by decide) (by decide)
  · rw [show ((4:ℤ):ℚ)/8=(((1:ℤ):ℚ)/((2:ℤ):ℚ)) by norm_num]
    exact denominatorEven 1 2 (by decide) (by decide) (by decide)
  · rw [show ((6:ℤ):ℚ)/8=(((3:ℤ):ℚ)/((4:ℤ):ℚ)) by norm_num]
    exact denominatorEven 3 4 (by decide) (by decide) (by decide)

lemma pointUnequal {p m : ℕ} [Fact p.Prime] (p3 : 3<p) (Q : Quotients p m) (q : Forms p m)
    (a b : ℤ) (h : a-b=1 ∨ a-b=2 ∨ a-b=3 ∨ a-b=4 ∨ a-b=6) :
    divisionPoint Q q a≠divisionPoint Q q b := by
  intro e
  apply notSmallDivisions (a-b) h
  apply (detection p3 Q q _).mp
  rw [map_sub,e,sub_self]

lemma actualNegY {p m : ℕ} [Fact p.Prime] (c : Curves p m) (x y : Closure p) :
    (EllipticFrobeniusGroup.baseChanged (Closure p)
      (representative c).1.1 (representative c).1.2).toAffine.negY x y= -y := by
  rw [EllipticFrobeniusGroup.baseChangedModel]
  simp [WeierstrassCurve.Affine.negY,model]

/-- The two points addressed by 1/8 and 3/8 have distinct signs, and
neither is a point of order two. At least one has both coordinates
nonzero, since an abscissa of zero has only two opposite ordinates. -/
theorem usefulPoint {p m : ℕ} [Fact p.Prime] (p3 : 3<p) (Q : Quotients p m) (q : Forms p m) :
    ∃ (z : ℤ) (x y : Closure p),x≠0 ∧ y≠0 ∧
      coordinates (Q.quotient q (Q.lift 2 (divisionAddress Q q z)))=RawPoint.affine x y := by
  let P := divisionPoint Q q
  have p1 : P 1≠0 := by simpa only [map_zero] using pointUnequal p3 Q q 1 0 (by decide)
  have p3n : P 3≠0 := by simpa only [map_zero] using pointUnequal p3 Q q 3 0 (by decide)
  have ns1 : P 1≠ -P 1 := by
    rw [←map_neg]
    exact pointUnequal p3 Q q 1 (-1) (by decide)
  have ns3 : P 3≠ -P 3 := by
    rw [←map_neg]
    exact pointUnequal p3 Q q 3 (-3) (by decide)
  have sep : P 3≠P 1 := pointUnequal p3 Q q 3 1 (by decide)
  have opp : P 3≠ -P 1 := by
    rw [←map_neg]
    exact pointUnequal p3 Q q 3 (-1) (by decide)
  cases h1 : P 1 with
  | zero => exact (p1 h1).elim
  | @some x₁ y₁ s₁ =>
    have y₁n : y₁≠0 := by
      intro e
      apply ns1
      rw [h1,Point.neg_some,Point.some.injEq,actualNegY,e,neg_zero]
      exact ⟨rfl,rfl⟩
    by_cases x₁n : x₁=0
    · cases h3 : P 3 with
      | zero => exact (p3n h3).elim
      | @some x₃ y₃ s₃ =>
        have y₃n : y₃≠0 := by
          intro e
          apply ns3
          rw [h3,Point.neg_some,Point.some.injEq,actualNegY,e,neg_zero]
          exact ⟨rfl,rfl⟩
        have x₃n : x₃≠0 := by
          intro e
          let c := Q.realised q
          have u := (affineEq (Closure p) (representative c).1.1 (representative c).1.2 x₁ y₁).mp s₁.1
          have v := (affineEq (Closure p) (representative c).1.1 (representative c).1.2 x₃ y₃).mp s₃.1
          rw [x₁n] at u
          rw [e] at v
          have sq : y₃^2=y₁^2 := v.trans u.symm
          have factored : (y₃-y₁)*(y₃+y₁)=0 := by
            calc _=y₃^2-y₁^2 := by ring
                 _=0 := sub_eq_zero.mpr sq
          rcases mul_eq_zero.mp factored with same | opposite
          · apply sep
            rw [h3,h1,Point.some.injEq]
            exact ⟨e.trans x₁n.symm,sub_eq_zero.mp same⟩
          · apply opp
            rw [h3,h1,Point.neg_some,Point.some.injEq,actualNegY]
            exact ⟨e.trans x₁n.symm,eq_neg_of_add_eq_zero_left opposite⟩
        exact ⟨3,x₃,y₃,x₃n,y₃n,congrArg coordinates h3⟩
    · exact ⟨1,x₁,y₁,x₁n,y₁n,congrArg coordinates h1⟩

def scalarOfUnit {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) : Closure p :=
  algebraMap (ZMod p) (Closure p) u

def scaleRaw {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) : RawPoint (Closure p) → RawPoint (Closure p)
  | .infinity => .infinity
  | .affine x y => .affine ((scalarOfUnit u)^2*x) ((scalarOfUnit u)^3*y)

structure PhysicalAuto {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (q : Forms p m)
    (u : Auto (Q.realised q)) where
  iso : RationalIso Q q q
  coordinate : ∀ P : Points (Q.realised q),
    coordinates (iso.points P)=scaleRaw u.1 (coordinates P)

lemma recoverScalar {p : ℕ} {t : ℤ} {A : EllipticFrobeniusForms.MatrixTwo}
    (N : Normalization p t A) (S : QuasiScalar p t) :
    reciprocal N.C*inBases N N S*rational N.C=S.matrix := by
  unfold inBases
  calc
    _ = (reciprocal N.C*rational N.C)*S.matrix*(reciprocal N.C*rational N.C) := by
      simp only [mul_assoc]
    _ = _ := by
      rw [reciprocalLeft (normalizationNe N),one_mul,mul_one]

theorem faithful {p m : ℕ} [Fact p.Prime] (p3 : 3<p) (Q : Quotients p m) (q : Forms p m)
    {u v : Auto (Q.realised q)} (U : PhysicalAuto Q q u) (V : PhysicalAuto Q q v)
    (same : inBases (Q.basis q) (Q.basis q) U.iso.forward.scalar=
      inBases (Q.basis q) (Q.basis q) V.iso.forward.scalar) : u=v := by
  obtain ⟨z,x,y,xn,yn,W⟩ := usefulPoint p3 Q q
  let B := Q.basis q
  have eq := congrArg (fun M : RMatrix => reciprocal B.C*M*rational B.C) same
  change reciprocal B.C*inBases B B U.iso.forward.scalar*rational B.C=
    reciprocal B.C*inBases B B V.iso.forward.scalar*rational B.C at eq
  rw [recoverScalar,recoverScalar] at eq
  let w := divisionAddress Q q z
  let P := Q.quotient q (Q.lift 2 w)
  have ap := onLift U.iso.forward 2 w
  have bp := onLift V.iso.forward 2 w
  rw [eq] at ap
  have maps : U.iso.points P=V.iso.points P := ap.symm.trans bp
  have co := congrArg coordinates maps
  rw [U.coordinate,V.coordinate] at co
  change coordinates P=RawPoint.affine x y at W
  rw [W] at co
  simp only [scaleRaw,RawPoint.affine.injEq] at co
  have sq := mul_right_cancel₀ xn co.1
  have cb := mul_right_cancel₀ yn co.2
  have v0 : scalarOfUnit v.1≠0 := by
    unfold scalarOfUnit
    simpa only [map_zero] using
      ((algebraMap (ZMod p) (Closure p)).injective.ne (Units.ne_zero v.1))
  have equal : scalarOfUnit u.1=scalarOfUnit v.1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v0)
    rw [←sq]
    calc
      _ = (scalarOfUnit u.1)^3 := by ring
      _ = (scalarOfUnit v.1)^3 := cb
      _ = _ := by rw [sq]; ring
  apply Subtype.ext
  apply Units.ext
  exact (algebraMap (ZMod p) (Closure p)).injective equal

end EllipticQuotientAutomorphisms
set_option linter.hashCommand false in
#print axioms EllipticQuotientAutomorphisms.faithful
