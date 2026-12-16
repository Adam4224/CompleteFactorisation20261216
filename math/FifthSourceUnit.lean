module

public import FifthSourceIdealPair
public import PhysicalCommonContent

@[expose] public section

/-! Astra 6.2. The actual fifth-source numerator and binary parity force
the fixed divided evaluation to be a unit modulo its physical step. -/

noncomputable section
namespace FifthSourceUnit
open Finset Polynomial FifthIncoming FifthWindowCase
open CoefficientPhaseLattice PhysicalCoefficientGrid BinaryCoefficientLaw PhysicalCommonContent
open scoped Classical BigOperators

private theorem evaluationCast {d p : ℕ} (f : FieldIncidences.Form d) (v : ℕ×ℕ) :
    (FieldIncidences.evaluation f v:ZMod p)=
      ProjectiveRoots.homogeneous (fun i => (f i:ZMod p)) (v.1:ZMod p) (v.2:ZMod p) := by
  simp only [FieldIncidences.evaluation,ProjectiveRoots.homogeneous,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

private theorem finiteEvaluation {d p : ℕ} [Fact p.Prime] (f : FieldIncidences.Form d) (v : ℕ×ℕ)
    (b0 : (v.2:ZMod p)≠0) :
    (FieldIncidences.evaluation f v:ZMod p)=(v.2:ZMod p)^d*(baseForm p f).eval ((v.1:ZMod p)/v.2) := by
  rw [evaluationCast,ProjectiveRoots.finiteValue _ _ _ b0]
  simp only [baseForm,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

private theorem baseCoeff {d : ℕ} (f : FieldIncidences.Form d) (j : ℕ) :
    (baseForm 2 f).coeff j=∑ i : Fin (d+1), (f i:ZMod 2)*(if (i:ℕ)=j then 1 else 0) := by
  simp only [baseForm,finsetSum_coeff,coeff_C_mul,coeff_X_pow,eq_comm]

private theorem baseTop {d : ℕ} (f : FieldIncidences.Form d) :
    (baseForm 2 f).coeff d=(f (Fin.last d):ZMod 2) := by
  rw [baseCoeff,sum_eq_single (Fin.last d)]
  · simp
  · intro i _ different
    have ne : (i:ℕ)≠d := fun eq => different (Fin.ext eq)
    simp [ne]
  · simp

private theorem binaryDegree {d : ℕ} (f : FieldIncidences.Form d)
    (leading : (f (Fin.last d):ZMod 2)=1) : (baseForm 2 f).natDegree=d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply (natDegree_le_iff_coeff_eq_zero).mpr
    intro j hj
    rw [baseCoeff]
    exact sum_eq_zero fun i _ => by
      have different : (i:ℕ)≠j := by have := i.isLt;omega
      simp [different]
  · rw [baseTop,leading]
    exact one_ne_zero

/-- Oddness at every primitive point follows from the prescribed monic
irreducible binary polynomial, including the point at infinity. -/
theorem oddAtPrimitive {d : ℕ} (f : FieldIncidences.Form d) (v : ℕ×ℕ)
    (prim : v.1.Coprime v.2) (deg : 2≤d) (binary : Irreducible (baseForm 2 f))
    (leading : (f (Fin.last d):ZMod 2)=1) : (FieldIncidences.evaluation f v:ZMod 2)≠0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have noRoot (s : ZMod 2) : (baseForm 2 f).eval s≠0 := by
    intro root
    have one := degree_eq_one_of_irreducible_of_root binary (show IsRoot (baseForm 2 f) s from root)
    rw [degree_eq_natDegree binary.ne_zero,binaryDegree f leading] at one
    have eq : d=1 := by exact_mod_cast one
    omega
  by_cases b : (v.2:ZMod 2)=0
  · have a0 : (v.1:ZMod 2)≠0 := by
      intro a
      have da := (ZMod.natCast_eq_zero_iff _ _).mp a
      have db := (ZMod.natCast_eq_zero_iff _ _).mp b
      exact (by decide : ¬(2:ℕ)∣1) (prim.gcd_eq_one ▸ Nat.dvd_gcd da db)
    rw [evaluationCast,b,ProjectiveRoots.infinityValue,leading,one_mul]
    exact pow_ne_zero _ a0
  · rw [finiteEvaluation f v b]
    exact mul_ne_zero (pow_ne_zero _ b) (noRoot _)

/-- The exact parity input used by the fifth-source diagonal estimate. -/
theorem binaryParity {d : ℕ} (f : FieldIncidences.Form d) (v : ℕ×ℕ)
    (prim : v.1.Coprime v.2) (deg : 2≤d) (binary : Irreducible (baseForm 2 f))
    (monic : (baseForm 2 f).Monic) (degree : (baseForm 2 f).natDegree=d) :
    IsCoprime (FieldIncidences.evaluation f v) (2:ℤ) := by
  have top : (f (Fin.last d):ZMod 2)=1 := by
    calc
      _ = (baseForm 2 f).coeff d := (baseTop f).symm
      _ = (baseForm 2 f).coeff (baseForm 2 f).natDegree := congrArg (baseForm 2 f).coeff degree.symm
      _ = 1 := by rw [coeff_natDegree];exact monic
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change (FieldIncidences.evaluation f v).natAbs.Coprime 2
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro dv
  exact oddAtPrimitive f v prim deg binary top
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd_left.mpr dv))

/-- On the source strip the signed perturbation multiplier is negative.
This is its positive step in the physical input. -/
def step (Q r : ℕ) (v : ℕ×ℕ) : ℤ := -FifthSourceIdealPair.multiplier Q r v

theorem stepHeight {q y M V P Q r : ℕ} (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) : step Q r v=2*(FifthSourceIdealPair.rationalHeight Q r v:ℤ) := by
  obtain ⟨_,eq,_⟩ := FifthSourceIdealPair.heightData s hv
  have cast : (Q:ℤ)*v.1+(FifthSourceIdealPair.rationalHeight Q r v:ℤ)=(r:ℤ)*v.2 := by exact_mod_cast eq
  unfold step FifthSourceIdealPair.multiplier
  linarith only [cast]

theorem stepPositive {q y M V P Q r : ℕ} (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) : 0<step Q r v := by
  rw [stepHeight s hv]
  exact mul_pos (by norm_num) (Int.natCast_pos.mpr (FifthSourceIdealPair.heightData s hv).1)

theorem dividedUnit {h F q x j : ℤ} (base : F-h*j=q*x) (unit : IsCoprime F h) :
    h.natAbs.Coprime x.natAbs := by
  obtain ⟨u,v,bez⟩ := unit
  have after : IsCoprime x h := by
    refine ⟨u*q,v+u*j,?_⟩
    linear_combination bez-u*base
  exact Int.isCoprime_iff_gcd_eq_one.mp after.symm

/-- The base-field evaluation uses the same coefficients as the source test. -/
theorem fixedEvaluation {n : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (b0 : (v.2:ℤ)≠0) :
    PairGeometry.value (CoefficientPhaseLattice.form (n+2) f) (v.1:ℤ) v.2=FieldIncidences.evaluation f v := by
  calc
    _ = ScalarCoefficientPlane.target (n+1) (v.1:ℤ) v.2 f := (associated (n+1) v.1 v.2 b0 f).symm
    _ = _ := rfl

/-- The field form used by the determinant-content proof consists of the
actual fixed polynomial and the common linear step `-2Q a+2r b`. -/
def fixedField {n : ℕ} (g : Geometry) (root : Root g n) (a : Input g n root)
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (v w : ℕ×ℕ)
    (left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ))) (right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)))
    (eval₁ : a.F=FieldIncidences.evaluation f v) (eval₂ : a.F'=FieldIncidences.evaluation f w)
    (step₁ : a.h=step Q r v) (step₂ : a.h'=step Q r w) : FieldForm g n root a := by
  have la : g.a=(v.1:ℤ) := congrArg Prod.fst left
  have lb : g.b=(v.2:ℤ) := congrArg Prod.snd left
  have ra : g.A=(w.1:ℤ) := congrArg Prod.fst right
  have rb : g.B=(w.2:ℤ) := congrArg Prod.snd right
  refine ⟨CoefficientPhaseLattice.form (n+2) f,-2*(Q:ℤ),2*(r:ℤ),?_,?_,?_,?_⟩
  · rw [la,lb,eval₁]
    exact fixedEvaluation f v (lb ▸ g.hb)
  · rw [ra,rb,eval₂]
    exact fixedEvaluation f w (rb ▸ g.hB)
  · rw [la,lb,step₁,step,FifthSourceIdealPair.multiplier]
    ring
  · rw [ra,rb,step₂,step,FifthSourceIdealPair.multiplier]
    ring

/-- Both actual base evaluations pass the unit tests needed by the native
rectangle. The supplied geometry identifies the two original source points. -/
theorem sourcePair {n q y M V P Q r A B : ℕ} (ap : A.Prime) (bp : B.Prime)
    (sizeA : M*V<8*A) (sizeB : M*V<8*B) (Vc : V≤3*M/4)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) {v w : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) (hw : w∈sourcePoints q y M V P Q r s)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(A*B:ℕ))
    (binary : Irreducible (baseForm 2 f)) (monic : (baseForm 2 f).Monic)
    (degree : (baseForm 2 f).natDegree=n+2) (g : Geometry) (root : Root g n) (a : Input g n root)
    (left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ))) (right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)))
    (eval₁ : a.F=FieldIncidences.evaluation f v) (eval₂ : a.F'=FieldIncidences.evaluation f w)
    (step₁ : a.h=step Q r v) (step₂ : a.h'=step Q r w) :
    a.h.natAbs.Coprime a.x.natAbs ∧ a.h'.natAbs.Coprime a.y.natAbs ∧
      ∃ form : FieldForm g n root a, form.fixed=CoefficientPhaseLattice.form (n+2) f ∧
        form.s= -2*(Q:ℤ) ∧ form.t=2*(r:ℤ) := by
  have first := (sourcePointGeometry s hQ hr hv).2.2.1
  have second := (sourcePointGeometry s hQ hr hw).2.2.1
  have one := FifthSourceIdealPair.sourceBaseUnit ap bp sizeA sizeB Vc hQ hr s hv f anchor
    (binaryParity f v first (by omega) binary monic degree)
  have two := FifthSourceIdealPair.sourceBaseUnit ap bp sizeA sizeB Vc hQ hr s hw f anchor
    (binaryParity f w second (by omega) binary monic degree)
  have xUnit : IsCoprime a.F a.h := by rw [eval₁,step₁,step];exact one.neg_right
  have yUnit : IsCoprime a.F' a.h' := by rw [eval₂,step₂,step];exact two.neg_right
  exact ⟨dividedUnit a.base₁ xUnit,dividedUnit a.base₂ yUnit,
    fixedField g root a f Q r v w left right eval₁ eval₂ step₁ step₂,rfl,rfl,rfl⟩

private def constantCoefficients (n : ℕ) (c : ℤ) (i : Fin (n+2)) : ℤ := if i=0 then c else 0

private theorem constantEvaluation (n : ℕ) (v : ℕ×ℕ) (c : ℤ) :
    ScalarCoefficientPlane.target n v.1 v.2 (constantCoefficients n c)=c*(v.2:ℤ)^(n+1) := by
  unfold ScalarCoefficientPlane.target EvaluationPlane.homogeneous constantCoefficients
  rw [sum_eq_single (0:Fin (n+2))]
  · simp
  · intro i _ unequal
    simp [unequal]
  · simp

/-- An admissible incoming root gives a common lattice anchor for two
original source points. The anchor uses a single constant coefficient;
the random coefficients remain those of the conditioned original law. -/
theorem commonRootInput {n q y M V P Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (qv : q≤V/2) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (s : ZMod q) (hs : admissible q Q r s) {v w : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) (hw : w∈sourcePoints q y M V P Q r s)
    (g : Geometry) (left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ))) (right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ))) :
    ∃ (root : Root g n) (a : Input g n root),
      root.q=(q:ℤ) ∧ a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
      a.h=step Q r v ∧ a.h'=step Q r w ∧
      FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val := by
  have la : g.a=(v.1:ℤ) := congrArg Prod.fst left
  have lb : g.b=(v.2:ℤ) := congrArg Prod.snd left
  have ra : g.A=(w.1:ℤ) := congrArg Prod.fst right
  have rb : g.B=(w.2:ℤ) := congrArg Prod.snd right
  have eqDet : PairGeometry.det g.a g.b g.A g.B=FifthIncoming.sourceDet v w := by
    rw [la,lb,ra,rb]
    rfl
  have distinct : v≠w := by
    intro same
    have det := g.distinct
    change PairGeometry.det g.a g.b g.A g.B≠0 at det
    exact det (by rw [eqDet,same];simp [FifthIncoming.sourceDet])
  have detDvd := (sourcePairDeterminant s hq hr hv hw distinct).2
  let leftRoot := FifthSourceIdealPair.sourceRoot f q2 qv hq hr s hs hv
  have leftB := FifthSourceIdealPair.denominatorUnit qv hq hr s hv
  have rightB := FifthSourceIdealPair.denominatorUnit qv hq hr s hw
  have b0 : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr leftB).ne_zero
  let c₀ : ℤ := ((((leftRoot.j₀:ZMod q)/(v.2:ZMod q)^(n+1)).val):ℕ)
  let C := constantCoefficients n c₀
  let F := sampledForm Q r f (VectorCoefficientLaw.listed C)
  have castC : (c₀:ZMod q)=(leftRoot.j₀:ZMod q)/(v.2:ZMod q)^(n+1) := by
    simp only [c₀,Int.cast_natCast,ZMod.natCast_zmod_val]
  have same : (ScalarCoefficientPlane.target n v.1 v.2 C:ZMod q)=(leftRoot.j₀:ZMod q) := by
    rw [constantEvaluation]
    push_cast
    rw [castC,div_mul_cancel₀ _ (pow_ne_zero _ b0)]
  have rootEq : FieldIncidences.evaluation f v+FifthSourceIdealPair.multiplier Q r v*leftRoot.j₀=(q:ℤ)*leftRoot.x₀ := by
    simpa only [leftRoot,FifthSourceIdealPair.sourceRoot,FifthSourceIdealPair.makeRoot] using leftRoot.base
  have modEq := congrArg (fun z : ℤ => (z:ZMod q)) rootEq
  push_cast at modEq
  rw [ZMod.natCast_self,zero_mul] at modEq
  have leftDvd : (q:ℤ)∣FieldIncidences.evaluation F v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed C)) v:ZMod q)=0
    rw [FifthSourceIdealPair.listedObservation,Int.cast_add,Int.cast_mul,same]
    exact modEq
  have known : FieldIncidences.isRoot F q s.val := by
    rw [←FifthSourceIdealPair.pointSlope qv hq hr s hv]
    exact (FieldIncidences.rootAtSlope F v leftB).mp (Int.ofNat_dvd_left.mp leftDvd)
  have rightDvd : (q:ℤ)∣FieldIncidences.evaluation F w := by
    apply Int.ofNat_dvd_left.mpr
    apply (FieldIncidences.rootAtSlope F w rightB).mpr
    rwa [FifthSourceIdealPair.pointSlope qv hq hr s hw]
  let root : Root g n := ⟨(q:ℤ),FifthIncoming.sourceDet v w/(q:ℤ),
    Int.natCast_pos.mpr (Fact.out : q.Prime).pos,
    eqDet.trans (Int.mul_ediv_cancel' detDvd).symm,C⟩
  let z := FieldIncidences.evaluation F v
  let z' := FieldIncidences.evaluation F w
  have observeLeft : z=FieldIncidences.evaluation f v-step Q r v*CoefficientPhaseLattice.left g n root.base := by
    change FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed C)) v=_
    rw [FifthSourceIdealPair.listedObservation]
    unfold step CoefficientPhaseLattice.left
    rw [la,lb]
    change _=FieldIncidences.evaluation f v-(-FifthSourceIdealPair.multiplier Q r v)*ScalarCoefficientPlane.target n v.1 v.2 C
    ring
  have observeRight : z'=FieldIncidences.evaluation f w-step Q r w*CoefficientPhaseLattice.right g n root.base := by
    change FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed C)) w=_
    rw [FifthSourceIdealPair.listedObservation]
    unfold step CoefficientPhaseLattice.right
    rw [ra,rb]
    change _=FieldIncidences.evaluation f w-(-FifthSourceIdealPair.multiplier Q r w)*ScalarCoefficientPlane.target n w.1 w.2 C
    ring
  have bpos : 0<g.b := by
    rw [lb]
    exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt (sourcePointGeometry s hq hr hv).2.1)
  have Bpos : 0<g.B := by
    rw [rb]
    exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt (sourcePointGeometry s hq hr hw).2.1)
  refine ⟨root,⟨bpos,Bpos,_,_,_,_,stepPositive s hv,stepPositive s hw,z/root.q,z'/root.q,?_,?_⟩,
    rfl,rfl,rfl,rfl,rfl,known⟩
  · exact observeLeft.symm.trans (Int.mul_ediv_cancel' leftDvd).symm
  · exact observeRight.symm.trans (Int.mul_ediv_cancel' rightDvd).symm

end FifthSourceUnit

#print axioms FifthSourceUnit.binaryParity
#print axioms FifthSourceUnit.fixedField
#print axioms FifthSourceUnit.sourcePair
#print axioms FifthSourceUnit.commonRootInput
