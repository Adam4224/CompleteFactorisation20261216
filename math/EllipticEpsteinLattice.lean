module

public import EllipticGaussReduction
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Astra 6.2. A finite pointwise bound for all integral representations by
the actual positive quadratic forms. Completing the square yields the
required X/sqrt(|D|) leading term without an area calculation. -/

noncomputable section
namespace EllipticEpsteinLattice
open EllipticReducedKronecker EllipticGaussReduction Finset Real
open scoped Classical BigOperators
set_option maxHeartbeats 4000000

def realValue (q : Form) (x y : ℝ) : ℝ :=
  (q.1:ℝ)*x^2+(q.2.1:ℝ)*x*y+(q.2.2:ℝ)*y^2

theorem castValue (q : Form) (x y : ℤ) : (value q x y:ℝ)=realValue q x y := by
  unfold realValue value
  push_cast
  rfl

def xWidth (q : Form) (X : ℝ) : ℝ := sqrt X/sqrt (q.1:ℝ)

def yWidth (q : Form) (X : ℝ) : ℝ := 2*sqrt (q.1:ℝ)*sqrt X/sqrt (-(disc q:ℝ))

def xCentre (q : Form) (y : ℝ) : ℝ := -(q.2.1:ℝ)*y/(2*(q.1:ℝ))

theorem completedSquare (q : Form) (a0 : 0<q.1) (x y : ℝ) :
    realValue q x y=(q.1:ℝ)*(x-xCentre q y)^2+
      (-(disc q:ℝ))*y^2/(4*(q.1:ℝ)) := by
  unfold realValue xCentre disc
  have a : (q.1:ℝ)≠0 := by exact_mod_cast a0.ne'
  push_cast
  field_simp [a]
  ring

theorem bounds (q : Form) (a0 : 0<q.1) (d0 : disc q<0) {X x y : ℝ}
    (X0 : 0≤X) (h : realValue q x y≤X) :
    |x-xCentre q y|≤xWidth q X ∧ |y|≤yWidth q X := by
  have ap : (0:ℝ)<q.1 := by exact_mod_cast a0
  have dp : (0:ℝ)< -(disc q:ℝ) := by exact_mod_cast (neg_pos.mpr d0)
  rw [completedSquare q a0] at h
  have hp : 0≤(q.1:ℝ)*(x-xCentre q y)^2 := by positivity
  have hd : 0≤(-(disc q:ℝ))*y^2/(4*(q.1:ℝ)) := by positivity
  have hx : (x-xCentre q y)^2≤X/(q.1:ℝ) :=
    (le_div_iff₀ ap).mpr (by nlinarith only [h,hd])
  have hy : y^2≤4*(q.1:ℝ)*X/(-(disc q:ℝ)) := by
    have pp : 0<4*(q.1:ℝ) := by positivity
    have b : (-(disc q:ℝ))*y^2≤X*(4*(q.1:ℝ)) := (div_le_iff₀ pp).mp (by linarith)
    exact (le_div_iff₀ dp).mpr (by linarith only [b])
  constructor
  · have e : (xWidth q X)^2=X/(q.1:ℝ) := by
      rw [xWidth,div_pow,sq_sqrt X0,sq_sqrt ap.le]
    have width0 : 0≤xWidth q X := by unfold xWidth; positivity
    have out := (sq_le_sq).mp (hx.trans_eq e.symm)
    rwa [abs_of_nonneg width0] at out
  · have e : (yWidth q X)^2=4*(q.1:ℝ)*X/(-(disc q:ℝ)) := by
      rw [yWidth,div_pow,mul_pow,mul_pow,sq_sqrt ap.le,sq_sqrt X0,sq_sqrt dp.le]
      norm_num
    have width0 : 0≤yWidth q X := by unfold yWidth; positivity
    have out := (sq_le_sq).mp (hy.trans_eq e.symm)
    rwa [abs_of_nonneg width0] at out

def segment (L U : ℝ) : Finset ℤ := Icc ⌈L⌉ ⌊U⌋

theorem integerSegment (L U : ℝ) (z : ℤ) :
    z∈segment L U ↔ L≤(z:ℝ) ∧ (z:ℝ)≤U := by
  rw [segment,mem_Icc,Int.ceil_le,Int.le_floor]

theorem intervalCard (L U : ℝ) (ordered : L≤U) :
    ((segment L U).card:ℝ)≤U-L+1 := by
  by_cases e : ⌈L⌉≤⌊U⌋
  · have d : 0≤⌊U⌋+1-⌈L⌉ := by omega
    have s : (((segment L U).card:ℕ):ℤ)=⌊U⌋+1-⌈L⌉ := by
      rw [segment,Int.card_Icc,Int.toNat_of_nonneg d]
    have sr : ((segment L U).card:ℝ)=(⌊U⌋:ℝ)+1-(⌈L⌉:ℝ) := by exact_mod_cast s
    rw [sr]
    linarith only [Int.floor_le U,Int.le_ceil L]
  · have out : segment L U=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x
      rw [segment,mem_Icc]
      omega
    simp [out]
    linarith

def integralBox (q : Form) (X : ℝ) : Finset (Σ _ : ℤ,ℤ) :=
  (segment (-yWidth q X) (yWidth q X)).sigma (fun y=>
    segment (xCentre q y-xWidth q X) (xCentre q y+xWidth q X))

def countBox (q : Form) (X : ℝ) : Finset (Σ _ : ℤ,ℤ) :=
  (integralBox q X).filter (fun z=>realValue q z.2 z.1≤X ∧ z.1≠0 ∨
    realValue q z.2 z.1≤X ∧ z.2≠0)

def Actual (q : Form) (X : ℝ) :=
  {z : ℤ×ℤ // (z.1≠0 ∨ z.2≠0) ∧ realValue q z.1 z.2≤X}

theorem boxMember (q : Form) (a0 : 0<q.1) (d0 : disc q<0) (X : ℝ) (X0 : 0≤X)
    (w : Actual q X) : (⟨w.1.2,w.1.1⟩ : Σ _ : ℤ,ℤ)∈countBox q X := by
  have bb := bounds q a0 d0 X0 w.2.2
  obtain ⟨yL,yU⟩ := abs_le.mp bb.2
  obtain ⟨xL,xU⟩ := abs_le.mp bb.1
  have lo : xCentre q w.1.2-xWidth q X≤(w.1.1:ℝ) := by linarith only [xL]
  have hi : (w.1.1:ℝ)≤xCentre q w.1.2+xWidth q X := by linarith only [xU]
  apply mem_filter.mpr
  refine ⟨mem_sigma.mpr ⟨(integerSegment _ _ _).mpr ⟨yL,yU⟩, (integerSegment _ _ _).mpr ⟨lo,hi⟩⟩,?_⟩
  rcases w.2.1 with x|y
  · exact Or.inr ⟨w.2.2,x⟩
  · exact Or.inl ⟨w.2.2,y⟩

def boxEquiv (q : Form) (a0 : 0<q.1) (d0 : disc q<0) (X : ℝ) (X0 : 0≤X) :
    Actual q X ≃ ↥(countBox q X) where
  toFun w := ⟨⟨w.1.2,w.1.1⟩,boxMember q a0 d0 X X0 w⟩
  invFun w := by
    refine ⟨(w.1.2,w.1.1),?_⟩
    rcases (mem_filter.mp w.2).2 with ⟨h,y⟩|⟨h,x⟩
    · exact ⟨Or.inr y,h⟩
    · exact ⟨Or.inl x,h⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y,x⟩,proof⟩
    rfl

theorem pointBound (q : Form) (a0 : 0<q.1) (d0 : disc q<0) {X : ℝ} (X0 : 0≤X) :
    (Nat.card (Actual q X):ℝ)≤8*X/sqrt (-(disc q:ℝ))+
      2*xWidth q X+2*yWidth q X+1 := by
  have c := Nat.card_congr (boxEquiv q a0 d0 X X0)
  have h : Nat.card ↥(countBox q X)=(countBox q X).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have f := card_filter_le (s:=integralBox q X)
    (p:=fun z=>realValue q z.2 z.1≤X ∧ z.1≠0 ∨ realValue q z.2 z.1≤X ∧ z.2≠0)
  have castF : ((countBox q X).card:ℝ)≤(integralBox q X).card := by exact_mod_cast f
  have wX : 0≤xWidth q X := by unfold xWidth; positivity
  have wY : 0≤yWidth q X := by unfold yWidth; positivity
  have cc : ((integralBox q X).card:ℝ)≤(2*yWidth q X+1)*(2*xWidth q X+1) := by
    unfold integralBox
    rw [card_sigma,Nat.cast_sum]
    calc
      _ ≤ ∑_y∈segment (-yWidth q X) (yWidth q X), (2*xWidth q X+1) :=
        sum_le_sum fun y _=>by
          have h := intervalCard (xCentre q y-xWidth q X) (xCentre q y+xWidth q X)
            (by linarith only [wX])
          linarith only [h]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hi := intervalCard (-yWidth q X) (yWidth q X) (by linarith only [wY])
        linarith only [hi]
  have ap : (0:ℝ)<q.1 := by exact_mod_cast a0
  have dp : (0:ℝ)< -(disc q:ℝ) := by exact_mod_cast (neg_pos.mpr d0)
  have wxy : yWidth q X*xWidth q X=2*X/sqrt (-(disc q:ℝ)) := by
    unfold yWidth xWidth
    field_simp [(sqrt_pos.mpr ap).ne',(sqrt_pos.mpr dp).ne'] <;>
      simp [Real.sq_sqrt X0, Real.mul_self_sqrt X0]
  rw [c,h]
  apply castF.trans (cc.trans_eq ?_)
  calc
    _ = 4*(yWidth q X*xWidth q X)+2*xWidth q X+2*yWidth q X+1 := by ring
    _ = _ := by rw [wxy]; ring

end EllipticEpsteinLattice

#print axioms EllipticEpsteinLattice.pointBound
