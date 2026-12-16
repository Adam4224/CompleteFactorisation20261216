module

public import EllipticVeluPointMap
public import EllipticShortFunctionField
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluOrdinate
import all EllipticVeluPointMap

@[expose] public section

/-! Astra 6.2. The abscissas of one kernel coset exhaust the roots of
the actual pulled abscissa over a nonbranch target point. This gives
generic distinctness of the three target abscissas without using
additivity of the quotient. -/
noncomputable section
namespace BitVeluNonbranchFiber
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticVeluPolynomial EllipticShortFunctionField
open EllipticCoordinateIsomorphism (cubic)
open EllipticVeluOnto (order)
open WeierstrassCurve.Affine
open private finite_abscissa coordinates_formula from EllipticVeluPointMap
open EllipticVeluPointMap (value)
open private equation_of_point from EllipticVeluOrdinate
open scoped Classical Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 9500000
set_option maxRecDepth 17000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p}

private theorem cubic_nonzero (u v : K) : cubic u v≠0 := fun h=>by
  have d := cubic_degree u v
  rw [h,natDegree_zero] at d
  omega

private theorem branch_abscissas (a b : ZMod p) :
    ({0} ∪ {x : K | (cubic (coefficient a K) (coefficient b K)).IsRoot x} : Set K).Finite :=
  (Set.finite_singleton _).union (Polynomial.finite_setOf_isRoot (cubic_nonzero _ _))

private theorem branch_x {P : Points K a b} (y0 : pointY P=0) :
    pointX P∈({0} ∪ {x : K | (cubic (coefficient a K) (coefficient b K)).IsRoot x} : Set K) := by
  by_cases p0 : P=0
  · exact Or.inl (by rw [p0]; rfl)
  · apply Or.inr
    have e := equation_of_point p0
    rw [y0,zero_pow (by decide : 2≠0)] at e
    change (cubic (coefficient a K) (coefficient b K)).eval (pointX P)=0
    simpa only [cubic,eval_add,eval_mul,eval_pow,eval_X,eval_C] using e.symm

private theorem double_fiber_finite [IsAlgClosed K] (two : (2:K)≠0) (V : Points K a b) :
    Set.Finite {P : Points K a b | P+P=V} := by
  classical
  have ker : Set.Finite {P : Points K a b | P+P=0} := by
    refine ((branch_abscissas (K:=K) a b).biUnion (fun x _=>finite_abscissa (a:=a) (b:=b) x)).subset ?_
    intro P e
    have neg : P= -P := eq_neg_of_add_eq_zero_left e
    have y := congrArg pointY neg
    rw [y_neg] at y
    have sum : (2:K)*pointY P=0 := by linear_combination y
    exact Set.mem_iUnion.mpr ⟨pointX P,Set.mem_iUnion.mpr
      ⟨branch_x ((mul_eq_zero.mp sum).resolve_left two),rfl⟩⟩
  by_cases existsP : ∃ P : Points K a b,P+P=V
  · obtain ⟨P₀,hP₀⟩ := existsP
    have inj : Function.Injective (fun P : Points K a b=>P-P₀) := by
      intro P R e
      change P-P₀=R-P₀ at e
      calc
        P = (P-P₀)+P₀ := by abel
        _ = (R-P₀)+P₀ := by rw [e]
        _ = R := by abel
    refine (ker.preimage (inj.injOn)).subset ?_
    show {P : Points K a b | P+P=V} ⊆ (fun P=>P-P₀) ⁻¹' {P : Points K a b | P+P=0}
    intro P h
    change P+P=V at h
    change (P-P₀)+(P-P₀)=0
    calc
      _ = (P+P)-(P₀+P₀) := by abel
      _ = _ := by rw [h,hP₀,sub_self]
  · have empty : {P : Points K a b | P+P=V}=∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun P h=>existsP ⟨P,h⟩)
    rw [empty]
    exact Set.finite_empty

variable [IsAlgClosed K] (G : AddSubgroup (Points K a b)) [Finite G]
variable (stable : Stable G) (two : (2:K)≠0) (three : (3:K)≠0) (unit : (Nat.card G:K)≠0)
variable (source : (model a b).Δ≠0)

local notation "f" => value G stable two three unit source

private theorem same_opposite_impossible {P : Points K a b} (nonbranch : pointY (f P)≠0)
    (opposite : f P= -(f P)) : False := by
  have y := congrArg pointY opposite
  rw [y_neg] at y
  have sum : (2:K)*pointY (f P)=0 := by linear_combination y
  exact nonbranch ((mul_eq_zero.mp sum).resolve_left two)

private theorem pulled_root {P : Points K a b} (away : P∉G) (u : K) (hx : pointX (f P)=u) :
    (num G-C u*den G).IsRoot (pointX P) := by
  have nonzero : P≠0 := fun e=>away (e.symm ▸ G.zero_mem)
  have off := off_kernel_abscissas G away
  have denom := EllipticPoleSurjectivity.eval_denominator_ne (abscissas G) (order G) off
  change xCoord (coordinates (f P))=u at hx
  rw [coordinates_formula,raw_x G nonzero off two] at hx
  change (num G-C u*den G).eval (pointX P)=0
  rw [eval_sub,eval_mul,eval_C,sub_eq_zero]
  exact (div_eq_iff denom).mp hx

/-- A point in the same nonbranch abscissa fibre is in one of the two
kernel cosets. This uses only the literal point map and its degree. -/
theorem same_abscissa {P R : Points K a b} (nonbranch : pointY (f P)≠0)
    (offR : R∉G) (same : pointX (f R)=pointX (f P)) :
    ∃ q : G,R=P+q.val ∨ R= -(P+q.val) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let u := pointX (f P)
  let H := num G-C u*den G
  have hdeg : H.natDegree=(num G).natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (dominant G))
  have h0 : H≠0 := fun e=>by
    have d := dominant G
    rw [e,natDegree_zero] at hdeg
    omega
  have lifted (q : G) : f (P+q.val)=f P := EllipticVeluPointMap.coset G stable two three unit source P q
  have away (q : G) : P+q.val∉G := fun h=>nonbranch (by
    rw [←lifted q,(EllipticVeluPointMap.kernel G stable two three unit source _).mpr h]
    rfl)
  have nz (q : G) : P+q.val≠0 := fun e=>away q (e.symm ▸ G.zero_mem)
  let S := H.roots.toFinset
  let F := {u : K // u∈S}
  let g (q : G) : F := ⟨pointX (P+q.val),Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots h0).mpr (pulled_root G stable two three unit source (away q) u
      (congrArg pointX (lifted q))))⟩
  have inj : Function.Injective g := by
    intro i j e
    have sameX : pointX (P+i.val)=pointX (P+j.val) := congrArg Subtype.val e
    rcases eq_or_neg (nz i) (nz j) sameX with eq|opp
    · exact Subtype.ext (add_left_cancel eq)
    · have bad := congrArg f opp
      rw [EllipticVeluPointMap.odd G stable two three unit source,lifted,lifted] at bad
      exact (same_opposite_impossible G stable two three unit source nonbranch bad).elim
  have hcard : Fintype.card F≤Fintype.card G := by
    rw [Fintype.card_of_subtype S (fun _=>Iff.rfl),←Nat.card_eq_fintype_card,
      ←EllipticVeluPolynomial.degree G two,←hdeg]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have surj : Function.Surjective g := by
    by_contra notSurj
    exact (not_lt_of_ge hcard) (Fintype.card_lt_of_injective_not_surjective g inj notSurj)
  let v : F := ⟨pointX R,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots h0).mpr (pulled_root G stable two three unit source offR u same))⟩
  obtain ⟨q,hq⟩ := surj v
  have hR : R≠0 := fun e=>offR (e.symm ▸ G.zero_mem)
  exact ⟨q,eq_or_neg hR (nz q) (congrArg Subtype.val hq).symm⟩

private theorem finite_branch_preimage : Set.Finite {P : Points K a b | pointY (f P)=0} := by
  let t := EllipticVeluQuotient.groundValues G stable
  refine ((branch_abscissas (K:=K) t.1 t.2).biUnion
    (fun x _=>EllipticVeluPointMap.finite_pulled_abscissa G stable two three unit source x)).subset ?_
  intro P hp
  exact Set.mem_iUnion.mpr ⟨pointX (f P),Set.mem_iUnion.mpr ⟨branch_x hp,rfl⟩⟩

/-- For a fixed nonkernel Q, the source secant and the three image
abscissas are generic off one explicitly finite set. -/
theorem generic_pairs (Q : Points K a b) (offQ : Q∉G) :
    ∃ bad : Set (Points K a b),bad.Finite ∧ ∀ P∉bad,
      P∉G ∧ P+P∉G ∧ -(P+Q)∉G ∧ pointX P≠pointX Q ∧
      pointX (f P)≠pointX (f Q) ∧ pointX (f (-(P+Q)))≠pointX (f P) ∧
      pointX (f (-(P+Q)))≠pointX (f Q) := by
  classical
  let t (P : Points K a b) := -(P+Q)
  have tr : Function.Injective t := fun P R e=>add_right_cancel (neg_injective e)
  let S : Set (Points K a b) := {P | pointY (f P)=0}
  let X := {P : Points K a b | pointX P=pointX Q}
  let U := {P : Points K a b | pointX (f P)=pointX (f Q)}
  let D := ⋃ q : G,{P : Points K a b | P+P= -Q-q.val}
  have gFinite : (G:Set (Points K a b)).Finite := Set.toFinite _
  have xFinite : X.Finite := finite_abscissa _
  have uFinite : U.Finite := EllipticVeluPointMap.finite_pulled_abscissa G stable two three unit source _
  have dFinite : D.Finite := Set.finite_iUnion (fun q=>double_fiber_finite two (-Q-q.val))
  let bad := ((((S ∪ X) ∪ U) ∪ t ⁻¹' U) ∪ t ⁻¹' (G:Set (Points K a b))) ∪ D
  have baseFinite : (S ∪ X ∪ U).Finite :=
    ((finite_branch_preimage G stable two three unit source).union xFinite).union uFinite
  have badFinite : bad.Finite :=
    ((baseFinite.union (uFinite.preimage (tr.injOn))).union (gFinite.preimage (tr.injOn))).union dFinite
  refine ⟨bad,badFinite,?_⟩
  intro P good
  have noD : P∉D := fun e=>good (Or.inr e)
  have trOff : t P∉G := fun e=>good (Or.inl (Or.inr e))
  have trDist : pointX (f (t P))≠pointX (f Q) := fun e=>good (Or.inl (Or.inl (Or.inr e)))
  have pqDist : pointX (f P)≠pointX (f Q) := fun e=>good (Or.inl (Or.inl (Or.inl (Or.inr e))))
  have srcDist : pointX P≠pointX Q := fun e=>good (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr e)))))
  have nonbranch : pointY (f P)≠0 := fun e=>good (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl e)))))
  have offP : P∉G := fun h=>nonbranch (by
    rw [(EllipticVeluPointMap.kernel G stable two three unit source P).mpr h]
    rfl)
  have doubleOff : P+P∉G := by
    intro h
    have e := EllipticVeluPointMap.coset G stable two three unit source (-P) ⟨P+P,h⟩
    have hsum : -P+(P+P)=P := by abel
    change f (-P+(P+P))=f (-P) at e
    rw [hsum,EllipticVeluPointMap.odd G stable two three unit source] at e
    exact same_opposite_impossible G stable two three unit source nonbranch e
  refine ⟨offP,doubleOff,trOff,srcDist,pqDist,?_,trDist⟩
  intro e
  obtain ⟨q,hq|hq⟩ := same_abscissa G stable two three unit source nonbranch trOff e
  · have doubled : P+P= -Q-q.val := by
      change -(P+Q)=P+q.val at hq
      have opp : P+Q= -(P+q.val) := by rw [←hq,neg_neg]
      calc
        P+P = P+(P+Q)-Q := by abel
        _ = P+ -(P+q.val)-Q := by rw [opp]
        _ = -Q-q.val := by abel
    exact noD (Set.mem_iUnion.mpr ⟨q,doubled⟩)
  · have target : Q=q.val := add_left_cancel (neg_injective hq)
    exact offQ (target.symm ▸ q.property)

end BitVeluNonbranchFiber

set_option linter.hashCommand false in
#print axioms BitVeluNonbranchFiber.generic_pairs
