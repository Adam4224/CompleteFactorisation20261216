module

public import EllipticVeluAbscissa
public import EllipticPoleSurjectivity
public import EllipticVeluQuotient

@[expose] public section

/-! Astra 6.2. A smooth additive realization of the literal Vélu formula
is onto on geometric points. Its rational abscissa has a genuine pole at
every kernel abscissa, including the 2-torsion case. -/
noncomputable section
namespace EllipticVeluOnto
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent EllipticVeluAbscissa
open FastEllipticModelFibres (modelEquation)
open WeierstrassCurve.Affine Finset Polynomial
open EllipticFrobeniusGroup (smooth_ext)
open scoped Classical BigOperators Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 11500000
set_option maxRecDepth 16000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFintype : Fintype G := Fintype.ofFinite G

def simpleCoefficient (u : K) : K := ∑ q∈fiber G u,(3*(memberX G q)^2+coefficient a K)
def doubleCoefficient (u : K) : K := ∑ q∈fiber G u,2*(memberY G q)^2

theorem fiber_card_le {u : K} {q : G} (hq : q∈fiber G u) : (fiber G u).card≤2 := by
  have cover : fiber G u⊆({q,-q}:Finset G) := by
    intro r hr
    have hx := (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hq).2.symm
    have h := eq_or_neg (member_point_nonzero G (Finset.mem_filter.mp hr).1)
      (member_point_nonzero G (Finset.mem_filter.mp hq).1) hx
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact h.imp (fun e=>Subtype.ext e) (fun e=>Subtype.ext e)
  exact (Finset.card_le_card cover).trans (by simpa only [Finset.card_singleton] using
    (Finset.card_insert_le q ({-q}:Finset G)))

theorem constant_simple (u : K) : simpleCoefficient G u=((fiber G u).card:K)*(3*u^2+coefficient a K) := by
  unfold simpleCoefficient
  calc
    _ = ∑ _q∈fiber G u,(3*u^2+coefficient a K) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(Finset.mem_filter.mp hq).2]
    _ = _ := by simp [nsmul_eq_mul,mul_add]

theorem constant_double {u : K} {q : G} (hq : q∈fiber G u) :
    doubleCoefficient G u=((fiber G u).card:K)*(2*(memberY G q)^2) := by
  unfold doubleCoefficient
  calc
    _ = ∑ _r∈fiber G u,2*(memberY G q)^2 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hx := (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hq).2.symm
      rcases eq_or_neg (member_point_nonzero G (Finset.mem_filter.mp hr).1)
          (member_point_nonzero G (Finset.mem_filter.mp hq).1) hx with left|right
      · change 2*(pointY r.val)^2=2*(pointY q.val)^2
        rw [left]
      · change 2*(pointY r.val)^2=2*(pointY q.val)^2
        rw [right,y_neg,neg_sq]
    _ = _ := by simp [nsmul_eq_mul]

theorem simple_nonzero (two : (2:K)≠0) {u : K} (hu : u∈abscissas G) (double_zero : doubleCoefficient G u=0) :
    simpleCoefficient G u≠0 := by
  obtain ⟨q,hq⟩ := fiber_nonempty G hu
  have positive : 0<(fiber G u).card := Finset.card_pos.mpr ⟨q,hq⟩
  have upper := fiber_card_le G hq
  have card : ((fiber G u).card:K)≠0 := by
    rcases (show (fiber G u).card=1 ∨ (fiber G u).card=2 by omega) with h|h
    · rw [h,Nat.cast_one]
      exact one_ne_zero
    · rw [h,Nat.cast_ofNat]
      exact two
  rw [constant_double G hq] at double_zero
  have y0 : memberY G q=0 := by
    by_contra hy
    exact (mul_ne_zero card (mul_ne_zero two (pow_ne_zero _ hy))) double_zero
  have diff := derivative_not_zero (member_point_nonzero G (Finset.mem_filter.mp hq).1) y0
  change 3*(memberX G q)^2+coefficient a K≠0 at diff
  rw [(Finset.mem_filter.mp hq).2] at diff
  rw [constant_simple]
  exact mul_ne_zero card diff

def order (u : K) : ℕ := if doubleCoefficient G u=0 then 1 else 2

def numerator (u : K) : K[X] :=
  if doubleCoefficient G u=0 then C (simpleCoefficient G u)
  else C (simpleCoefficient G u)*(X-C u)+C (doubleCoefficient G u)

theorem order_positive (u : K) : 0<order G u := by unfold order; split <;> decide

theorem exponent_bound (u : K) : (numerator G u).natDegree<order G u := by
  by_cases h : doubleCoefficient G u=0
  · simp [numerator,order,h]
  · simp only [numerator,order,if_neg h]
    apply (natDegree_add_le _ _).trans_lt
    rw [natDegree_C]
    apply max_lt
    · apply (natDegree_mul_le).trans_lt
      simp
    · decide

theorem numerator_nonzero (two : (2:K)≠0) {u : K} (hu : u∈abscissas G) : (numerator G u).eval u≠0 := by
  by_cases h : doubleCoefficient G u=0
  · simpa [numerator,h] using simple_nonzero G two hu h
  · simp [numerator,h]

theorem fraction_at (x u : K) (different : x≠u) :
    (∑ q∈fiber G u,((3*(memberX G q)^2+coefficient a K)/(x-memberX G q)+
      2*(memberY G q)^2/(x-memberX G q)^2))=(numerator G u).eval x/(x-u)^(order G u) := by
  calc
    _ = simpleCoefficient G u/(x-u)+doubleCoefficient G u/(x-u)^2 := by
      simp only [simpleCoefficient,doubleCoefficient,div_eq_mul_inv,Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      rw [(Finset.mem_filter.mp hq).2]
    _ = _ := by
      by_cases zero : doubleCoefficient G u=0
      · simp [numerator,order,zero]
      · simp only [numerator,order,if_neg zero,eval_add,eval_mul,eval_sub,eval_C,eval_X]
        field_simp [sub_ne_zero.mpr different] <;> ring

theorem raw_abscissa {P : Points K a b} (hp : P≠0) (off : pointX P∉abscissas G) (two : (2:K)≠0) :
    xCoord (raw G P)=pointX P+∑ u∈abscissas G,(numerator G u).eval (pointX P)/(pointX P-u)^(order G u) := by
  rw [translate_x G hp off two]
  congr 1
  let f (q : G) : K := ((3*(memberX G q)^2+coefficient a K)/(pointX P-memberX G q)+
    2*(memberY G q)^2/(pointX P-memberX G q)^2)
  change (∑ q∈nonzeroMembers G,f q)=_
  rw [←sum_fiberwise_of_maps_to (t:=abscissas G) (g:=memberX G) (fun _ hq=>Finset.mem_image_of_mem _ hq) f]
  apply Finset.sum_congr rfl
  intro u hu
  have different : pointX P≠u := by
    intro e
    rw [e] at off
    exact off hu
  exact fraction_at G _ _ different

theorem onto [IsAlgClosed K] (stable : Stable G) (sourceSmooth : (model a b).Δ≠0) (two : (2:K)≠0)
    (f : Points K a b→+Points K (EllipticVeluQuotient.groundValues G stable).1
      (EllipticVeluQuotient.groundValues G stable).2)
    (formula : ∀ P,coordinates (f P)=raw G P) : Function.Surjective f := by
  intro Q
  by_cases zero : Q=0
  · exact ⟨0,(map_zero f).trans zero.symm⟩
  obtain ⟨x,off,hit⟩ := EllipticPoleSurjectivity.reaches (abscissas G) (order G) (numerator G)
    (fun u _=>order_positive G u) (fun u _=>exponent_bound G u) (fun _ hu=>numerator_nonzero G two hu) (pointX Q)
  obtain ⟨y,ey⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+coefficient a K*x+coefficient b K) (by decide : 0<2)
  have onCurve : (baseChanged K a b).toAffine.Equation x y := by
    rw [baseChangedModel, equation_iff]
    simpa only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add, coefficient] using ey
  let nonsing := ((baseChanged K a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (smooth_ext K a b sourceSmooth)).mp onCurve
  let P : Points K a b := Point.some x y nonsing
  have hp : P≠0 := by
    change Point.some x y nonsing≠Point.zero
    intro h
    cases h
  have xP : pointX P=x := rfl
  have avoided : pointX P∉abscissas G := by rw [xP]; exact off
  have hitX : pointX (f P)=pointX Q := by
    change xCoord (coordinates (f P))=_
    rw [formula,raw_abscissa G hp avoided two,xP]
    exact hit
  have nonzero : f P≠0 := by
    intro h
    have point := formula P
    rw [h,raw,if_neg (not_kernel G hp avoided)] at point
    cases point
  rcases eq_or_neg nonzero zero hitX with same|opposite
  · exact ⟨P,same⟩
  · refine ⟨-P,?_⟩
    rw [map_neg,opposite,neg_neg]

/-! The onto field of the earlier decoded source can be populated from
its point formula over the algebraic closure. -/
def decode [IsAlgClosed K] (stable : Stable G) (sourceSmooth : (model a b).Δ≠0) (two : (2:K)≠0)
    (smooth : (model (EllipticVeluQuotient.groundValues G stable).1 (EllipticVeluQuotient.groundValues G stable).2).Δ≠0)
    (f : Points K a b→+Points K (EllipticVeluQuotient.groundValues G stable).1
      (EllipticVeluQuotient.groundValues G stable).2)
    (formula : ∀ P,coordinates (f P)=raw G P) : EllipticVeluQuotient.Decoded G stable :=
  ⟨smooth,f,onto G stable sourceSmooth two f formula,formula⟩

end EllipticVeluOnto
set_option linter.hashCommand false in
#print axioms EllipticVeluOnto.raw_abscissa
set_option linter.hashCommand false in
#print axioms EllipticVeluOnto.onto
