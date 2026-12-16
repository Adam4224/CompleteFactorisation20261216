module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. An explicit finite reduced-form sum with Lenstra's
proper automorphism weights, including the square and hexagonal cases. -/
namespace EllipticReducedKronecker
open Finset
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

abbrev Form := ℤ×ℤ×ℤ

def disc (x : Form) : ℤ := x.2.1^2-4*x.1*x.2.2

def reduced (D : ℤ) (x : Form) : Prop :=
  disc x=D ∧ 0<x.1 ∧ x.1≤x.2.2 ∧ |x.2.1|≤x.1 ∧
  (|x.2.1|=x.1 ∨ x.1=x.2.2 → 0≤x.2.1)

instance (D : ℤ) : DecidablePred (reduced D) := fun x=>by
  unfold reduced
  infer_instance

def finiteForms (D : ℤ) : Finset Form :=
  ((Icc 1 (D.natAbs:ℤ))×ˢ((Icc (-(D.natAbs:ℤ)) (D.natAbs:ℤ))×ˢ
    (Icc 1 (D.natAbs:ℤ)))).filter (reduced D)

def weight (x : Form) : ℚ :=
  if x.1=x.2.2 ∧ x.2.1=x.1 then 1/6
  else if x.1=x.2.2 ∧ x.2.1=0 then 1/4 else 1/2

def H (D : ℤ) : ℚ := ∑x ∈ finiteForms D,weight x

theorem membership {D : ℤ} {x : Form} : x∈finiteForms D ↔ reduced D x := by
  constructor
  · exact fun h=>(mem_filter.mp h).2
  · rintro ⟨eq,apos,ac,ba,border⟩
    rcases x with ⟨a,b,c⟩
    change b^2-4*a*c=D at eq
    change 0<a at apos
    change a≤c at ac
    change |b|≤a at ba
    have a1 : 1≤a := by omega
    have c1 : 1≤c := a1.trans ac
    have bs : b^2≤a^2 := by
      rw [←sq_abs b]
      exact pow_le_pow_left₀ (abs_nonneg _) ba 2
    have aabs : a≤ -D := by nlinarith only [eq,bs,mul_le_mul_of_nonneg_left ac apos.le,
      mul_le_mul_of_nonneg_left a1 apos.le]
    have cabs : c≤ -D := by
      nlinarith only [eq,bs,mul_le_mul_of_nonneg_left ac apos.le,
        mul_le_mul_of_nonneg_right a1 (show 0≤c by omega)]
    have d0 : D<0 := by omega
    have natD : (D.natAbs:ℤ)= -D := by rw [Int.natCast_natAbs,abs_of_neg d0]
    have lb := (abs_le.mp ba).1
    have ub := (abs_le.mp ba).2
    apply mem_filter.mpr
    refine ⟨?_,⟨eq,apos,ac,ba,border⟩⟩
    simp only [mem_product,mem_Icc,natD]
    exact ⟨⟨a1,aabs⟩,⟨by omega,ub.trans aabs⟩,⟨c1,cabs⟩⟩

theorem nonnegative (D : ℤ) : 0≤H D :=
  sum_nonneg (fun x _=>by unfold weight; split_ifs <;> norm_num)

private theorem smallAB {D a b c : ℤ} (d8 : -8≤D) (h : reduced D (a,b,c)) :
    a=1 ∧ (b=0 ∨ b=1) := by
  obtain ⟨e,ap,ac,ab,sgn⟩ := h
  change b^2-4*a*c=D at e
  change 0<a at ap
  change a≤c at ac
  change |b|≤a at ab
  have bSq : b^2≤a^2 := by rw [←sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) ab 2
  have square : 3*a^2≤ -D := by
    nlinarith only [e,bSq,mul_le_mul_of_nonneg_left ac ap.le]
  have aOne : a=1 := by
    by_contra bad
    have aa : 2≤a := by omega
    have s := pow_le_pow_left₀ (show (0:ℤ)≤2 by decide) aa 2
    linarith only [square,d8,s]
  subst a
  have bRange := abs_le.mp ab
  have bn : b≠ -1 := by
    intro e'
    have q : 0≤b := sgn (Or.inl (by change |b|=1; rw [e']; decide))
    omega
  exact ⟨rfl,by omega⟩

theorem smallThree : H (-3)=1/6 := by
  have F : finiteForms (-3)=({(1,1,1)}:Finset Form) := by
    ext x
    rw [membership,mem_singleton]
    constructor
    · rcases x with ⟨a,b,c⟩
      intro h
      obtain ⟨rfl,b0|b1⟩ := smallAB (by decide) h
      · have e := h.1
        change b^2-4*1*c= -3 at e
        rw [b0] at e
        norm_num at e
        omega
      · subst b
        have e := h.1
        change 1^2-4*1*c= -3 at e
        norm_num at e
        obtain rfl : c=1 := by omega
        rfl
    · rintro rfl
      decide
  norm_num [H,F,weight]

theorem smallFour : H (-4)=1/4 := by
  have F : finiteForms (-4)=({(1,0,1)}:Finset Form) := by
    ext x
    rw [membership,mem_singleton]
    constructor
    · rcases x with ⟨a,b,c⟩
      intro h
      obtain ⟨rfl,b0|b1⟩ := smallAB (by decide) h
      · subst b
        have e := h.1
        change 0^2-4*1*c= -4 at e
        norm_num at e
        obtain rfl : c=1 := by omega
        rfl
      · have e := h.1
        change b^2-4*1*c= -4 at e
        rw [b1] at e
        norm_num at e
        omega
    · rintro rfl
      decide
  norm_num [H,F,weight]

theorem smallSeven : H (-7)=1/2 := by
  have F : finiteForms (-7)=({(1,1,2)}:Finset Form) := by
    ext x
    rw [membership,mem_singleton]
    constructor
    · rcases x with ⟨a,b,c⟩
      intro h
      obtain ⟨rfl,b0|b1⟩ := smallAB (by decide) h
      · have e := h.1
        change b^2-4*1*c= -7 at e
        rw [b0] at e
        norm_num at e
        omega
      · subst b
        have e := h.1
        change 1^2-4*1*c= -7 at e
        norm_num at e
        obtain rfl : c=2 := by omega
        rfl
    · rintro rfl
      decide
  norm_num [H,F,weight]

end EllipticReducedKronecker
#print axioms EllipticReducedKronecker.membership
#print axioms EllipticReducedKronecker.smallThree
#print axioms EllipticReducedKronecker.smallFour
#print axioms EllipticReducedKronecker.smallSeven
