module

public import EllipticQuotientTorsion

@[expose] public section

/-! Astra 6.2. The finite-kernel quotient representation detects all
rational Frobenius conjugacies. Inverse point maps give inverse rational
matrices by a single auxiliary torsion prime. -/
noncomputable section
namespace EllipticQuotientFaithful
open EllipticTraceExceptions EllipticOrdinaryLocalMass EllipticLocalLatticeGlue
open EllipticPrimeLocalBasis EllipticPrimeToPComparison EllipticQuotientTorsion
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 9400000
set_option maxRecDepth 13000

/-- Test a nonzero entry in a single column after rescaling it to
denominator two. This is why equality of induced quotient point actions
really determines a rational matrix. -/
theorem matrixFaithful {p m : ℕ} [Fact p.Prime] (p3 : 3<p) (Q : Quotients p m)
    (q : Forms p m) {A B : RMatrix}
    (same : ∀ v : Coords,
      Q.quotient q (Q.lift 2 (A *ᵥ v))=Q.quotient q (Q.lift 2 (B *ᵥ v))) : A=B := by
  let C := rational (Q.basis q).C
  let U := C*(A-B)
  have zero : U=0 := by
    ext i j
    by_contra notZero
    have nz : U i j≠0 := by simpa only [Matrix.zero_apply] using notZero
    let v : Coords := Pi.single j ((1:ℚ)/2/(U i j))
    have geom : Q.quotient q (Q.lift 2 ((A-B) *ᵥ v))=0 := by
      rw [Matrix.sub_mulVec,map_sub,map_sub,sub_eq_zero]
      exact same v
    have h := (Q.kernel 2 (by decide) (by omega) q _).mp geom i
    change integral 2 ((C *ᵥ ((A-B) *ᵥ v)) i) at h
    rw [Matrix.mulVec_mulVec] at h
    change integral 2 ((U *ᵥ Pi.single j ((1:ℚ)/2/(U i j))) i) at h
    rw [Matrix.mulVec_single] at h
    change integral 2 (U i j*((1:ℚ)/2/(U i j))) at h
    have e : U i j*((1:ℚ)/2/(U i j))=(1:ℚ)/2 := by field_simp <;> ring
    rw [e] at h
    have den := Rat.den_div_eq_of_coprime (a:=1) (b:=2) (by decide) (by decide)
    have hh : (2:ℤ)∣((((1:ℤ):ℚ)/((2:ℤ):ℚ)).den:ℤ) := by rw [den]
    exact h (Int.natCast_dvd_natCast.mp hh)
  have result := congrArg (fun W : RMatrix => reciprocal (Q.basis q).C*W) zero
  change reciprocal (Q.basis q).C*(C*(A-B))=reciprocal (Q.basis q).C*0 at result
  change reciprocal (Q.basis q).C*(rational (Q.basis q).C*(A-B))=
    reciprocal (Q.basis q).C*0 at result
  rw [←mul_assoc,reciprocalLeft (normalizationNe (Q.basis q)),one_mul,mul_zero,sub_eq_zero] at result
  exact result

structure RationalIso {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (a b : Forms p m) where
  points : Points (Q.realised b) ≃+ Points (Q.realised a)
  forward : ClearedMap Q a b points.toAddMonoidHom
  backward : ClearedMap Q b a points.symm.toAddMonoidHom

theorem inverseScalars {p m : ℕ} [Fact p.Prime] (p3 : 3<p)
    {Q : Quotients p m} {a b : Forms p m} (D : RationalIso Q a b) :
    D.forward.scalar.matrix*D.backward.scalar.matrix=1 := by
  apply matrixFaithful p3 Q a
  intro v
  rw [←Matrix.mulVec_mulVec,onLift D.forward,onLift D.backward,Matrix.one_mulVec]
  exact D.points.apply_symm_apply _

def integralComparison {p m : ℕ} [Fact p.Prime] (p3 : 3<p) (ord : ¬(p:ℤ)∣trace p m)
    {Q : Quotients p m} {a b : Forms p m} (D : RationalIso Q a b) :
    LocalChange p (reducedMatrix a).1 (reducedMatrix b).1 :=
  close p3 ord
    ⟨D.forward.scalar,D.backward.scalar,inverseScalars p3 D,
      fun _ lp diff => ⟨away D.forward lp diff,away D.backward lp diff⟩⟩

/-- If an integer trace and norm are supplied for the integral
endomorphism numerator of a separable quasi-isogeny, its rational
scalar has the two characteristic-prime bounds used by the comparison. -/
def fromIntegralNumerator {p : ℕ} {t : ℤ} (x y : ℚ) (d : ℕ)
    (unit : ¬p∣d)
    (tr : ∃ r : ℤ,(d:ℚ)*scalarTrace t x y=(r:ℚ))
    (nm : ∃ r : ℤ,(d:ℚ)^2*scalarNorm p t x y=(r:ℚ)) [Fact p.Prime] :
    QuasiScalar p t where
  x := x
  y := y
  trace := by
    obtain ⟨r,e⟩:=tr
    have d0 : (d:ℚ)≠0 := by
      have n : d≠0 := fun e=>unit (e ▸ dvd_zero _)
      exact_mod_cast n
    have eq : scalarTrace t x y=(r:ℚ)/d := (eq_div_iff d0).mpr (by rw [mul_comm]; exact e)
    rw [eq]
    exact fraction (a:=r) (b:=(d:ℤ)) (fun h=>unit (Int.natCast_dvd_natCast.mp h))
  norm := by
    obtain ⟨r,e⟩:=nm
    have d0 : (d:ℚ)≠0 := by
      have n : d≠0 := fun e=>unit (e ▸ dvd_zero _)
      exact_mod_cast n
    have eq : scalarNorm p t x y=(r:ℚ)/((d:ℚ)^2) :=
      (eq_div_iff (pow_ne_zero 2 d0)).mpr (by rw [mul_comm]; exact e)
    rw [eq,←Nat.cast_pow]
    have pp : p.Prime := Fact.out
    exact fraction (a:=r) (b:=((d^2:ℕ):ℤ))
      (fun h=>unit (pp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h)))

end EllipticQuotientFaithful
set_option linter.hashCommand false in
#print axioms EllipticQuotientFaithful.integralComparison
