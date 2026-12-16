module

public import EllipticOrdinaryTarget
public import FastEllipticModelFibres
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section

/-! Astra 6.2. At the actual sampled smooth short model, compute Frobenius
trace modulo p by the Hasse-invariant coefficient of the cubic. -/
noncomputable section
namespace EllipticTraceHasseInvariant
open Finset Polynomial GuardedEllipticArithmetic FastEllipticModelFibres
open scoped Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 9500

private theorem sum_power {p i : ℕ} [Fact p.Prime] (hi : i<2*(p-1)) :
    (∑ x : ZMod p,x^i)=if i=p-1 then -1 else 0 := by
  by_cases i0 : i=0
  · have b : i≠p-1 := by omega
    rw [if_neg b]
    simp only [i0,pow_zero,sum_const,nsmul_one,card_univ,ZMod.card,ZMod.natCast_self]
  let f : (ZMod p)ˣ ↪ ZMod p := ⟨fun x=>x,Units.val_injective⟩
  have unitsSet : (univ : Finset (ZMod p)ˣ).map f=univ\{(0:ZMod p)} := by
    ext x
    simpa only [mem_map,mem_univ,Function.Embedding.coeFn_mk,true_and,mem_sdiff,
      mem_singleton,f,IsUnit] using (isUnit_iff_ne_zero : IsUnit x↔x≠0)
  have divisible : p-1∣i ↔ i=p-1 := by
    constructor
    · rintro ⟨k,hk⟩
      have kp : 0<k := by
        by_contra hn
        have e : k=0 := by omega
        simp only [e,mul_zero] at hk
        exact i0 hk
      have kOne : k=1 := by
        by_contra bad
        have big : 2≤k := by omega
        have b := Nat.mul_le_mul_left (p-1) big
        rw [mul_comm (p-1) 2,←hk] at b
        exact (not_le_of_gt hi) b
      rwa [kOne,mul_one] at hk
    · rintro rfl
      exact dvd_rfl
  calc
    _ = ∑ x ∈ univ\{(0:ZMod p)},x^i := by
      rw [←sum_sdiff ({0}:Finset (ZMod p)).subset_univ,sum_singleton,zero_pow i0,add_zero]
    _ = ∑ x : (ZMod p)ˣ,(x^i:ZMod p) := by simp [f,←unitsSet,univ.sum_map]
    _ = _ := by
      rw [FiniteField.sum_pow_units (ZMod p),ZMod.card]
      by_cases hz : i=p-1
      · rw [if_pos (divisible.mpr hz),if_pos hz]
      · rw [if_neg (fun e=>hz (divisible.mp e)),if_neg hz]

private theorem sum_evaluation {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    (deg : f.natDegree<2*(p-1)) : (∑ x : ZMod p,f.eval x)=-f.coeff (p-1) := by
  have p1 : 0<p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have inside : p-1∈range (2*(p-1)) := mem_range.mpr (by omega)
  simp_rw [eval_eq_sum_range' deg]
  rw [sum_comm]
  have each (i : ℕ) (hi : i∈range (2*(p-1))) :
      (∑ x : ZMod p,f.coeff i*x^i)=if i=p-1 then -f.coeff (p-1) else 0 := by
    rw [←mul_sum,sum_power (mem_range.mp hi)]
    split_ifs with k
    · simp only [k,mul_neg,mul_one]
    · exact mul_zero _
  rw [sum_congr rfl each,sum_ite_eq',if_pos inside]

/-- The invariant coefficient for the actual affine cubic. -/
def invariant {p : ℕ} (a b : ZMod p) : ZMod p :=
  (((X^3 + C a * X + C b : (ZMod p)[X])^((p-1)/2))).coeff (p-1)

private theorem cubic_degree {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (X^3+C a*X+C b : (ZMod p)[X]).natDegree≤3 := by
  have mul : (C a*X : (ZMod p)[X]).natDegree≤1 :=
    (natDegree_mul_le.trans_eq (by simp))
  have first : (X^3+C a*X : (ZMod p)[X]).natDegree≤3 := by
    exact (natDegree_add_le _ _).trans (max_le (by simp) (mul.trans (by decide)))
  exact (natDegree_add_le _ _).trans (max_le first (by simp))

private theorem sum_cubic {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (∑ x : ZMod p,(x^3+a*x+b)^((p-1)/2))=-invariant a b := by
  let f := (X^3+C a*X+C b : (ZMod p)[X])^((p-1)/2)
  have d := (natDegree_pow_le (p:=X^3+C a*X+C b) (n:=(p-1)/2)).trans
    (Nat.mul_le_mul_left _ (cubic_degree a b))
  have ds : ((p-1)/2)*3<2*(p-1) := by
    have p1 := (Fact.out : p.Prime).one_lt
    omega
  have h := sum_evaluation f (d.trans_lt ds)
  simpa only [f,invariant,eval_pow,eval_add,eval_mul,eval_X,eval_C] using h

private def byAbscissa {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    AffineLocus (model a b) ≃ Σ x : ZMod p,{y : ZMod p // y^2=x^3+a*x+b} where
  toFun xy := ⟨xy.1.1,xy.1.2,(modelEquation a b xy.1.1 xy.1.2).mp xy.2⟩
  invFun xy := ⟨(xy.1,xy.2.1),(modelEquation a b xy.1 xy.2.1).mpr xy.2.2⟩
  left_inv xy := by rcases xy with ⟨⟨x,y⟩,_⟩; rfl
  right_inv xy := by rcases xy with ⟨x,y,_⟩; rfl

private theorem point_order {p : ℕ} [Fact p.Prime] (p3 : 3<p) (a b : ZMod p)
    (smooth : (model a b).Δ≠0) :
    (Nat.card (model a b).toAffine.Point:ZMod p)=1+∑x : ZMod p,(x^3+a*x+b)^((p-1)/2) := by
  have ch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  letI : Fintype (model a b).toAffine.Point := Fintype.ofFinite _
  have e := Nat.card_congr ((pointEquiv (model a b) smooth).trans
    (Equiv.sumCongr (Equiv.refl Unit) (byAbscissa a b)))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_unit,Fintype.card_sigma] at e
  have inner (x : ZMod p) :
      (Fintype.card {y : ZMod p // y^2=x^3+a*x+b}:ZMod p) = (x^3+a*x+b)^((p-1)/2)+1 := by
    have h := quadraticChar_card_sqrts ch (x^3+a*x+b)
    rw [Set.toFinset_card] at h
    have g := congrArg (fun z : ℤ=>(z:ZMod p)) h
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_one] at g
    have odd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    have expEq : p/2=(p-1)/2 := by omega
    rw [quadraticChar_eq_pow_of_char_ne_two' ch,ZMod.card,expEq] at g
    exact g
  rw [Nat.card_eq_fintype_card,e,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  simp_rw [inner]
  rw [sum_add_distrib,sum_const,nsmul_one,card_univ,ZMod.card,ZMod.natCast_self,add_zero]

/-- The native point count and the cubic Hasse invariant give the same
trace in the prime field, including the point at infinity. -/
theorem trace_mod {p : ℕ} [Fact p.Prime] (p3 : 3<p) (a b : ZMod p)
    (smooth : (model a b).Δ≠0) :
    (EllipticTraceExceptions.trace p (Nat.card (model a b).toAffine.Point):ZMod p)=invariant a b := by
  unfold EllipticTraceExceptions.trace
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,ZMod.natCast_self,zero_add]
  rw [point_order p3 a b smooth,sum_cubic]
  ring

/-- The actual sampler's ordinary trace restriction is exactly nonvanishing
of the Hasse-invariant coefficient of its sampled smooth cubic. -/
theorem ordinary_iff {p : ℕ} [Fact p.Prime] (p3 : 3<p) (a b : ZMod p)
    (smooth : (model a b).Δ≠0) :
    EllipticOrdinaryTarget.ordinaryTrace p (Nat.card (model a b).toAffine.Point) ↔ invariant a b≠0 := by
  unfold EllipticOrdinaryTarget.ordinaryTrace
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,trace_mod p3 a b smooth]

end EllipticTraceHasseInvariant
set_option linter.hashCommand false in
#print axioms EllipticTraceHasseInvariant.trace_mod
set_option linter.hashCommand false in
#print axioms EllipticTraceHasseInvariant.ordinary_iff
