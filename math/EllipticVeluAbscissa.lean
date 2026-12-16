module

public import EllipticVeluDescent

@[expose] public section

/-! Astra 6.2. The abscissa of the literal Vélu formula away from the
kernel abscissas. Negation cancels the terms depending on the ordinate of
the source point. -/
noncomputable section
namespace EllipticVeluAbscissa
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open FastEllipticModelFibres (modelEquation)
open WeierstrassCurve.Affine Finset
open scoped Classical BigOperators WeierstrassCurve.Affine
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p}

abbrev pointX (P : Points K a b) : K := xCoord (coordinates P)
abbrev pointY (P : Points K a b) : K := yCoord (coordinates P)
abbrev coefficient (a : ZMod p) (K : Type*) [Field K] [Algebra (ZMod p) K] :=
  algebraMap (ZMod p) K a

theorem shortNeg (x y : K) : (baseChanged K a b).toAffine.negY x y= -y := by
  rw [baseChangedModel]
  simp [WeierstrassCurve.Affine.negY,model]

theorem x_neg (P : Points K a b) : pointX (-P)=pointX P := by
  cases P with
  | zero => rfl
  | some nonsing => rw [Point.neg_some]; rfl

theorem y_neg (P : Points K a b) : pointY (-P)= -pointY P := by
  cases P with
  | zero => change (0:K)= -0; rw [neg_zero]
  | some nonsing => rw [Point.neg_some]; exact shortNeg _ _

theorem eq_or_neg {P Q : Points K a b} (hp : P≠0) (hq : Q≠0) (same : pointX P=pointX Q) :
    P=Q ∨ P= -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | @some x y prime =>
    cases Q with
    | zero => exact (hq rfl).elim
    | @some u v other =>
      change x=u at same
      subst u
      rcases Y_eq_of_X_eq prime.1 other.1 rfl with left|right
      · subst v
        exact Or.inl rfl
      · exact Or.inr (by rw [Point.neg_some,Point.some.injEq]; exact ⟨rfl,right⟩)

theorem derivative_not_zero {P : Points K a b} (nonzero : P≠0) (zeroY : pointY P=0) :
    3*(pointX P)^2+coefficient a K≠0 := by
  cases P with
  | zero => exact (nonzero rfl).elim
  | @some x y good =>
    change y=0 at zeroY
    subst y
    change 3*x^2+coefficient a K≠0
    rw [baseChangedModel] at good
    have test := ((model (coefficient a K) (coefficient b K)).toAffine.nonsingular_iff' x 0).mp good
    intro eq
    rcases test.2 with nx|ny
    · exact nx (by simp only [model,zero_mul,mul_zero,add_zero,zero_sub,eq,neg_zero])
    · exact ny (by simp only [model,zero_mul,mul_zero,add_zero])

private theorem curve_eq {x y : K} (h : (baseChanged K a b).toAffine.Nonsingular x y) :
    y^2=x^3+coefficient a K*x+coefficient b K := by
  have eq := h.1
  rw [baseChangedModel] at eq
  rw [equation_iff] at eq
  simpa only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add, coefficient] using eq

theorem x_add_term {P Q : Points K a b} (hp : P≠0) (hq : Q≠0) (different : pointX P≠pointX Q) :
    pointX (P+Q)-pointX Q =
      (3*(pointX Q)^2+coefficient a K)/(pointX P-pointX Q)+
        (2*(pointY Q)^2-2*pointY P*pointY Q)/(pointX P-pointX Q)^2 := by
  cases P with
  | zero => exact (hp rfl).elim
  | @some x y nonsing =>
    cases Q with
    | zero => exact (hq rfl).elim
    | @some u v other =>
      change x≠u at different
      have ey := curve_eq nonsing
      have ev := curve_eq other
      rw [Point.add_of_X_ne different]
      change (baseChanged K a b).toAffine.addX x u
        ((baseChanged K a b).toAffine.slope x u y v)-u =
          (3*u^2+coefficient a K)/(x-u)+(2*v^2-2*y*v)/(x-u)^2
      rw [slope_of_X_ne different,baseChangedModel]
      simp only [WeierstrassCurve.Affine.addX,model,zero_mul,add_zero,sub_zero]
      have nz : x-u≠0 := sub_ne_zero.mpr different
      calc
        _ = ((y-v)^2-(x+2*u)*(x-u)^2)/(x-u)^2 := by
          rw [div_pow]
          field_simp [nz]
          ring
        _ = ((3*u^2+coefficient a K)*(x-u)+(2*v^2-2*y*v))/(x-u)^2 := by
          congr 1
          linear_combination ey-ev
        _ = _ := by rw [add_div,pow_two (x-u),mul_div_mul_right _ _ nz]

variable (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFintype : Fintype G := Fintype.ofFinite G

def nonzeroMembers : Finset G := Finset.univ.erase 0

abbrev memberX (q : G) : K := pointX q.val
abbrev memberY (q : G) : K := pointY q.val

def abscissas : Finset K := (nonzeroMembers G).image (memberX G)

def fiber (u : K) : Finset G := (nonzeroMembers G).filter (fun q=>memberX G q=u)

theorem nonzero_in_set {Q : G} (h : Q≠0) : Q∈nonzeroMembers G := by
  simp [nonzeroMembers,h]

theorem member_point_nonzero {Q : G} (h : Q∈nonzeroMembers G) : Q.val≠0 := by
  intro zero
  exact (Finset.mem_erase.mp h).1 (Subtype.ext zero)

theorem fiber_nonempty {u : K} (h : u∈abscissas G) : (fiber G u).Nonempty := by
  obtain ⟨q,member,eq⟩ := Finset.mem_image.mp h
  exact ⟨q,Finset.mem_filter.mpr ⟨member,eq⟩⟩

theorem not_kernel {P : Points K a b} (hp : P≠0) (off : pointX P∉abscissas G) : P∉G := by
  intro h
  let q : G := ⟨P,h⟩
  exact off (Finset.mem_image.mpr ⟨q,nonzero_in_set G (fun z=>hp (congrArg Subtype.val z)),rfl⟩)

theorem off_kernel_abscissas {P : Points K a b} (outside : P∉G) : pointX P∉abscissas G := by
  have nonzero : P≠0 := fun h=>outside (h.symm ▸ G.zero_mem)
  intro inAbscissas
  obtain ⟨q,hq,hx⟩ := Finset.mem_image.mp inAbscissas
  rcases eq_or_neg nonzero (member_point_nonzero G hq) hx.symm with e|e
  · exact outside (e.symm ▸ q.property)
  · exact outside (e.symm ▸ G.neg_mem q.property)

theorem cross_cancels (x : K) (two : (2:K)≠0) :
    ∑ q∈nonzeroMembers G,memberY G q/(x-memberX G q)^2=0 := by
  let F (q : G) : K := memberY G q/(x-memberX G q)^2
  let S := nonzeroMembers G
  have flip : ∑ q∈S,F q=∑ q∈S,-F q := by
    symm
    apply Finset.sum_equiv (Equiv.neg G)
    · intro q
      simp [S,nonzeroMembers]
    · intro q _
      change -F q=F (-q)
      dsimp only [F]
      change -(pointY q.val/(x-pointX q.val)^2)=pointY (-q.val)/(x-pointX (-q.val))^2
      rw [x_neg,y_neg,neg_div]
  rw [Finset.sum_neg_distrib] at flip
  have z : (2:K)*(∑ q∈S,F q)=0 := by linear_combination flip
  exact (mul_eq_zero.mp z).resolve_left two

/-- The exact order of the sum over the nonzero kernel members can be
grouped later by abscissa. Its dependence on the source ordinate has
already disappeared. -/
theorem translate_x {P : Points K a b} (hp : P≠0) (off : pointX P∉abscissas G) (two : (2:K)≠0) :
    xCoord (raw G P)=pointX P+∑ q∈nonzeroMembers G,
      ((3*(memberX G q)^2+coefficient a K)/(pointX P-memberX G q)+
        2*(memberY G q)^2/(pointX P-memberX G q)^2) := by
  let x := pointX P
  let S := nonzeroMembers G
  let simple (q : G) := (3*(memberX G q)^2+coefficient a K)/(x-memberX G q)
  let double (q : G) := 2*(memberY G q)^2/(x-memberX G q)^2
  let cross (q : G) := 2*(pointY P)*memberY G q/(x-memberX G q)^2
  let F (q : G) : K := pointX (P+q.val)-memberX G q
  have split : ∑ q : G,F q=x+∑ q∈S,F q := by
    rw [←Finset.sum_erase_add Finset.univ F (Finset.mem_univ 0)]
    simp [F,S,nonzeroMembers,x,coordinates,xCoord,add_comm]
    rfl
  have terms : ∑ q∈S,F q=∑ q∈S,(simple q+double q-cross q) := by
    apply Finset.sum_congr rfl
    intro q hq
    have different : x≠memberX G q := fun e=>off (Finset.mem_image.mpr ⟨q,hq,e.symm⟩)
    have rawTerm := x_add_term hp (member_point_nonzero G hq) different
    change F q=simple q+double q-cross q
    rw [show F q=simple q+(2*(memberY G q)^2-2*(pointY P)*memberY G q)/(x-memberX G q)^2 from rawTerm,
      sub_div,←add_sub_assoc]
  have cancel : ∑ q∈S,cross q=0 := by
    have h := cross_cancels G x two
    change ∑ q∈S, memberY G q / (x - memberX G q)^2 = 0 at h
    simp only [cross,mul_div_assoc,←Finset.mul_sum,h,mul_zero]
  rw [raw,if_neg (not_kernel G hp off)]
  change (∑ q : G,F q)=x+∑ q∈S,(simple q+double q)
  rw [split,terms,Finset.sum_sub_distrib,cancel,sub_zero]

end EllipticVeluAbscissa
set_option linter.hashCommand false in
#print axioms EllipticVeluAbscissa.x_add_term
set_option linter.hashCommand false in
#print axioms EllipticVeluAbscissa.translate_x
