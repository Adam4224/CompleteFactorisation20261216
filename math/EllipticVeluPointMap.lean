module

public import EllipticVeluCurveEquation

@[expose] public section

/-! Astra 6.2. The literal geometric point map is onto and has exactly
the finite kernel even before its addition law is proved. This lets the
descent of a chord norm use target preimages without circularity. -/
noncomputable section
namespace EllipticVeluPointMap
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticVeluOnto EllipticVeluPolynomial EllipticVeluCurveEquation
open FastEllipticModelFibres (modelEquation)
open WeierstrassCurve.Affine Polynomial
open EllipticFrobeniusGroup (smooth_ext)
open scoped Classical Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 9500000
set_option maxRecDepth 16000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
variable (stable : Stable G) (two : (2:K)≠0) (three : (3:K)≠0) (unit : (Nat.card G:K)≠0)
variable (source : (model a b).Δ≠0)

abbrev value := EllipticVeluCurveEquation.pointMap G stable two three unit source
private theorem coordinates_formula (P : Points K a b) :
    coordinates (value G stable two three unit source P)=raw G P :=
  pointMap_coordinates G stable two three unit source (equation G source two) P

private theorem coords_inj {W : WeierstrassCurve.Affine K} :
    Function.Injective (fun P : W.Point=>coordinates P) := by
  intro P Q e
  cases P <;> cases Q
  · rfl
  · cases e
  · cases e
  · simp only [Point.some.injEq]
    simpa only [coordinates,RawPoint.affine.injEq] using e

private theorem eq_of_xy {A B : ZMod p} {P Q : Points K A B}
    (hp : P≠0) (hq : Q≠0) (x : pointX P=pointX Q) (y : pointY P=pointY Q) : P=Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some =>
      rw [Point.some.injEq]
      exact ⟨x,y⟩

theorem kernel (P : Points K a b) :
    value G stable two three unit source P=0 ↔ P∈G := by
  rw [←infinity_iff,coordinates_formula,rawInfinity]

theorem coset (P : Points K a b) (q : G) :
    value G stable two three unit source (P+q.val)=value G stable two three unit source P := by
  apply coords_inj
  change coordinates (value G stable two three unit source (P+q.val))=
    coordinates (value G stable two three unit source P)
  rw [coordinates_formula,coordinates_formula,rawCoset]

theorem odd (P : Points K a b) :
    value G stable two three unit source (-P)= -value G stable two three unit source P := by
  by_cases gp : P∈G
  · rw [(kernel G stable two three unit source (-P)).mpr (G.neg_mem gp),
      (kernel G stable two three unit source P).mpr gp,neg_zero]
  have gn : -P∉G := fun h=>gp (by simpa only [neg_neg] using G.neg_mem h)
  have p0 : P≠0 := fun e=>gp (e.symm ▸ G.zero_mem)
  have n0 : -P≠0 := neg_ne_zero.mpr p0
  have off := off_kernel_abscissas G gp
  have away := off_kernel_abscissas G gn
  have v0 := fun h=>gp ((kernel G stable two three unit source P).mp h)
  have vn := fun h=>gn ((kernel G stable two three unit source (-P)).mp h)
  apply eq_of_xy vn (neg_ne_zero.mpr v0)
  · rw [x_neg]
    change xCoord (coordinates (value G stable two three unit source (-P)))=
      xCoord (coordinates (value G stable two three unit source P))
    rw [coordinates_formula,coordinates_formula,raw_x G n0 away two,raw_x G p0 off two,x_neg]
  · rw [y_neg]
    change yCoord (coordinates (value G stable two three unit source (-P)))=
      -yCoord (coordinates (value G stable two three unit source P))
    rw [coordinates_formula,coordinates_formula,raw_y G n0 away two,raw_y G p0 off two,x_neg,y_neg,neg_mul]

theorem onto : Function.Surjective (value G stable two three unit source) := by
  intro Q
  by_cases zero : Q=0
  · exact ⟨0,((kernel G stable two three unit source 0).mpr G.zero_mem).trans zero.symm⟩
  obtain ⟨x,off,hit⟩ := EllipticPoleSurjectivity.reaches (abscissas G) (order G) (numerator G)
    (fun u _=>order_positive G u) (fun u _=>exponent_bound G u)
    (fun _ hu=>numerator_nonzero G two hu) (pointX Q)
  obtain ⟨y,ey⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+coefficient a K*x+coefficient b K) (by decide : 0<2)
  have onCurve : (baseChanged K a b).toAffine.Equation x y := by
    rw [baseChangedModel, equation_iff]
    simpa only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add, coefficient] using ey
  let n := ((baseChanged K a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (smooth_ext K a b source)).mp onCurve
  let P : Points K a b := Point.some x y n
  have hp : P≠0 := by
    change Point.some x y n≠Point.zero
    intro h
    cases h
  have xp : pointX P=x := rfl
  have avoided : pointX P∉abscissas G := by rw [xp]; exact off
  have hitX : pointX (value G stable two three unit source P)=pointX Q := by
    change xCoord (coordinates (value G stable two three unit source P))=_
    rw [coordinates_formula,raw_abscissa G hp avoided two,xp]
    exact hit
  have nonzero : value G stable two three unit source P≠0 :=
    fun h=>not_kernel G hp avoided ((kernel G stable two three unit source P).mp h)
  rcases eq_or_neg nonzero zero hitX with hit|other
  · exact ⟨P,hit⟩
  · exact ⟨-P,by rw [odd,other,neg_neg]⟩

private theorem finite_abscissa (x : K) : Set.Finite {P : Points K a b | pointX P=x} := by
  classical
  by_cases h : ∃ Q : Points K a b,Q≠0 ∧ pointX Q=x
  · obtain ⟨Q,q0,qx⟩ := h
    refine (((Set.finite_singleton (0:Points K a b)).union (Set.finite_singleton Q)).union
      (Set.finite_singleton (-Q))).subset ?_
    intro P px
    change pointX P=x at px
    by_cases z : P=0
    · exact Or.inl (Or.inl z)
    · rcases eq_or_neg z q0 (px.trans qx.symm) with same|opposite
      · exact Or.inl (Or.inr same)
      · exact Or.inr opposite
  · refine (Set.finite_singleton (0:Points K a b)).subset ?_
    intro P px
    by_contra pn
    exact h ⟨P,pn,px⟩

theorem finite_pulled_abscissa (x : K) :
    Set.Finite {P : Points K a b | pointX (value G stable two three unit source P)=x} := by
  classical
  let Q := num G-C x*den G
  have Qdeg : Q.natDegree=(num G).natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (dominant G))
  have nonzero : Q≠0 := by
    intro e
    rw [e,natDegree_zero] at Qdeg
    have dom := dominant G
    omega
  have roots := Polynomial.finite_setOf_isRoot nonzero
  have baseFinite : (G:Set (Points K a b)).Finite := Set.toFinite _
  refine (baseFinite.union (roots.biUnion (fun u _=>finite_abscissa u))).subset ?_
  intro P hx
  by_cases pG : P∈G
  · exact Or.inl pG
  have p0 : P≠0 := fun e=>pG (e.symm ▸ G.zero_mem)
  have off := off_kernel_abscissas G pG
  have n0 : (den G).eval (pointX P)≠0 := EllipticPoleSurjectivity.eval_denominator_ne (abscissas G) (order G) off
  change xCoord (coordinates (value G stable two three unit source P))=x at hx
  rw [coordinates_formula,raw_x G p0 off two] at hx
  have root : Q.IsRoot (pointX P) := by
    change (num G-C x*den G).eval (pointX P)=0
    rw [eval_sub,eval_mul,eval_C,sub_eq_zero]
    exact (div_eq_iff n0).mp hx
  exact Or.inr (Set.mem_iUnion.mpr ⟨pointX P,Set.mem_iUnion.mpr ⟨root,rfl⟩⟩)

end EllipticVeluPointMap
set_option linter.hashCommand false in
#print axioms EllipticVeluPointMap.onto
set_option linter.hashCommand false in
#print axioms EllipticVeluPointMap.finite_pulled_abscissa
