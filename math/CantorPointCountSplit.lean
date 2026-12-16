module

public import CantorPointCountBase

@[expose] public section

/-! Astra 6.2. Exact cardinalities of the base-abscissa part of
the degree-two root-marked reduced representatives. -/
noncomputable section
namespace CantorPointCountSplit
open Polynomial GuardedCantorAffine GuardedCantorStep CantorPointCountBase
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

variable {K : Type*} [Field K]

def quadratic (r s : K) : K[X] := (X-C r)*(X-C s)

theorem quadratic_monic (r s : K) : (quadratic r s).Monic :=
  (monic_X_sub_C r).mul (monic_X_sub_C s)

theorem quadratic_degree (r s : K) : (quadratic r s).natDegree = 2 := by
  rw [quadratic,natDegree_mul (monic_X_sub_C r).ne_zero (monic_X_sub_C s).ne_zero,
    natDegree_X_sub_C,natDegree_X_sub_C]

theorem quadratic_coeff (r s : K) : (quadratic r s).coeff 1 = -(r+s) := by
  have e : quadratic r s = X^2-C (r+s)*X+C (r*s) := by
    simp only [quadratic,map_add,map_mul]
    ring
  simp [e,coeff_X_pow,coeff_C_mul]

theorem eval_quadratic (r s x : K) : (quadratic r s).eval x = (x-r)*(x-s) := by
  simp [quadratic]

abbrev BaseMark (f : K[X]) :=
  {z : Part f 2 × K // z.1.1.1.u.eval z.2 = 0}

def other {f : K[X]} (z : BaseMark f) : K := -z.1.1.1.1.u.coeff 1-z.1.2

theorem mark_shape {f : K[X]} (z : BaseMark f) :
    z.1.1.1.1.u = quadratic z.1.2 (other z) :=
  quadratic_factor z.1.1.1.2.1.1 z.1.1.2 z.2

theorem other_root {f : K[X]} (z : BaseMark f) : z.1.1.1.1.u.eval (other z) = 0 := by
  rw [mark_shape z,eval_quadratic,sub_self,mul_zero]

abbrev DistinctMark (f : K[X]) := {z : BaseMark f // z.1.2 ≠ other z}
abbrev TangentMark (f : K[X]) := {z : BaseMark f // z.1.2 = other z}

abbrev DistinctPair (f : K[X]) :=
  {z : AffinePoint f × AffinePoint f // z.1.1.1 ≠ z.2.1.1}
abbrev SamePair (f : K[X]) :=
  {z : AffinePoint f × AffinePoint f // z.1.1.1 = z.2.1.1}

def splitPoints {f : K[X]} (z : DistinctMark f) : DistinctPair f :=
  ⟨(pointAt z.1.1.1.1 z.1.1.2 z.1.2,pointAt z.1.1.1.1 (other z.1) (other_root z.1)),z.2⟩

theorem splitPoints_bijective (f : K[X]) : Function.Bijective (splitPoints (f:=f)) := by
  constructor
  · intro a b e
    have r := congrArg (fun z : DistinctPair f => z.1.1.1.1) e
    have s := congrArg (fun z : DistinctPair f => z.1.2.1.1) e
    have y := congrArg (fun z : DistinctPair f => z.1.1.1.2) e
    have w := congrArg (fun z : DistinctPair f => z.1.2.1.2) e
    change a.1.1.2 = b.1.1.2 at r
    change other a.1 = other b.1 at s
    change a.1.1.1.1.1.v.eval a.1.1.2 = b.1.1.1.1.1.v.eval b.1.1.2 at y
    change a.1.1.1.1.1.v.eval (other a.1) = b.1.1.1.1.1.v.eval (other b.1) at w
    rw [← r] at y
    rw [← s] at w
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      refine pair_eq ?_ (line_unique (v_degree_quadratic a.1.1.1)
          (v_degree_quadratic b.1.1.1) a.2 y w)
      rw [mark_shape a.1,mark_shape b.1,r,s]
    · exact r
  · intro target
    let r := target.1.1.1.1
    let s := target.1.2.1.1
    let y := target.1.1.1.2
    let w := target.1.2.1.2
    have rs : r ≠ s := target.2
    let v := line r y ((w-y)/(s-r))
    have vr : v.eval r = y := by simp [v,line]
    have vs : v.eval s = w := by
      have nz : s-r ≠ 0 := sub_ne_zero.mpr rs.symm
      simp only [v,line,eval_add,eval_mul,eval_sub,eval_C,eval_X]
      rw [div_mul_cancel₀ _ nz,sub_add_cancel]
    have dv : quadratic r s ∣ f-v^2 := by
      apply (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr rs).isUnit).mul_dvd
      · apply dvd_iff_isRoot.mpr
        simp [IsRoot,vr,target.1.1.2,show y^2 = f.eval r from target.1.1.2]
      · apply dvd_iff_isRoot.mpr
        simp [IsRoot,vs,target.1.2.2,show w^2 = f.eval s from target.1.2.2]
    let z := makeQuadratic (quadratic_monic r s) (quadratic_degree r s) (line_degree _ _ _) dv
    let mark : BaseMark f := ⟨(z,r),by simp [z,makeQuadratic,eval_quadratic]⟩
    have os : other mark = s := by
      simp [other,mark,z,makeQuadratic,quadratic_coeff]
    refine ⟨⟨mark,by simpa [mark,os] using rs⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext
    · rfl
    · exact vr
    · exact os
    · change v.eval (other mark) = w
      rwa [os]

def distinctMarkEquiv (f : K[X]) : DistinctMark f ≃ DistinctPair f :=
  Equiv.ofBijective splitPoints (splitPoints_bijective f)

theorem tangent_equations {f : K[X]} (sq : Squarefree f) (z : TangentMark f) :
    z.1.1.1.1.1.v.eval z.1.1.2 ≠ 0 ∧
    2*z.1.1.1.1.1.v.eval z.1.1.2*z.1.1.1.1.1.v.coeff 1 = f.derivative.eval z.1.1.2 := by
  let r := z.1.1.2
  let v := z.1.1.1.1.1.v
  have u : z.1.1.1.1.1.u = (X-C r)^2 := by
    rw [mark_shape z.1,← z.2]
    exact (pow_two (X-C r)).symm
  have dv : (X-C r)^2 ∣ f-v^2 := u ▸ z.1.1.1.1.2.1.2
  have h := (doubleRoot_iff r _).mp dv
  have ve := line_expand (v_degree_quadratic z.1.1.1) r
  have slope : v.derivative.eval r = v.coeff 1 := by
    have e := congrArg (fun z : K[X] => z.derivative.eval r) ve
    simpa [line,derivative_mul] using e
  have d : 2*v.eval r*v.coeff 1 = f.derivative.eval r := by
    have e := h.2
    rw [derivative_sub, derivative_pow, eval_sub, eval_mul, eval_mul, eval_pow, slope] at e
    simp at e
    linear_combination -e
  refine ⟨?_,d⟩
  intro y
  change v.eval r = 0 at y
  have e := h.1
  rw [eval_sub, eval_pow, y, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at e
  have df : f.derivative.eval r = 0 := by
    rw [← d, y, mul_zero, zero_mul]
  have unit := sq (X-C r) (by simpa [pow_two] using (doubleRoot_iff r f).mpr ⟨e,df⟩)
  have one := (monic_X_sub_C r).isUnit_iff.mp unit
  have dg := congrArg (fun g : K[X] => g.natDegree) one
  simp at dg

def tangentPoint {f : K[X]} (sq : Squarefree f) (z : TangentMark f) : SmoothPoint f :=
  ⟨pointAt z.1.1.1.1 z.1.1.2 z.1.2,(tangent_equations sq z).1⟩

theorem tangentPoint_bijective (f : K[X]) (two : (2:K) ≠ 0) (sq : Squarefree f) :
    Function.Bijective (tangentPoint sq) := by
  constructor
  · intro a b e
    have r : a.1.1.2 = b.1.1.2 := congrArg (fun z : SmoothPoint f => z.1.1.1) e
    have y : a.1.1.1.1.1.v.eval a.1.1.2 = b.1.1.1.1.1.v.eval b.1.1.2 :=
      congrArg (fun z : SmoothPoint f => z.1.1.2) e
    have hd₁ := (tangent_equations sq a).2
    have hd₂ := (tangent_equations sq b).2
    rw [←y,←r] at hd₂
    have h := mul_left_cancel₀ (mul_ne_zero two (tangent_equations sq a).1) (hd₁.trans hd₂.symm)
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      refine pair_eq ?_ ?_
      · rw [mark_shape a.1,mark_shape b.1,← a.2,← b.2,r]
      · calc
          _ = line a.1.1.2 (a.1.1.1.1.1.v.eval a.1.1.2) (a.1.1.1.1.1.v.coeff 1) :=
            line_expand (v_degree_quadratic a.1.1.1) a.1.1.2
          _ = line b.1.1.2 (b.1.1.1.1.1.v.eval b.1.1.2) (b.1.1.1.1.1.v.coeff 1) := by
            rw [y,h,r]
          _ = _ := (line_expand (v_degree_quadratic b.1.1.1) b.1.1.2).symm
    · exact r
  · intro target
    let r := target.1.1.1
    let y := target.1.1.2
    let s := f.derivative.eval r / (2*y)
    let v := line r y s
    have vy : v.eval r = y := by simp [v,line]
    have vd : v.derivative.eval r = s := by simp [v,line,derivative_mul]
    have d : 2*y*s = f.derivative.eval r := by
      change 2*y*(f.derivative.eval r/(2*y)) = f.derivative.eval r
      rw [mul_comm,div_mul_cancel₀ _ (mul_ne_zero two target.2)]
    have dv : quadratic r r ∣ f-v^2 := by
      change (X-C r)*(X-C r) ∣ f-v^2
      rw [← pow_two,doubleRoot_iff]
      constructor
      · simp [vy,show y^2 = f.eval r from target.1.2]
      · rw [derivative_sub,derivative_pow,eval_sub,eval_mul,eval_mul,eval_pow,vd,vy]
        simp
        linear_combination -d
    let z := makeQuadratic (quadratic_monic r r) (quadratic_degree r r) (line_degree _ _ _) dv
    let mark : BaseMark f := ⟨(z,r),by simp [z,makeQuadratic,eval_quadratic]⟩
    have os : other mark = r := by simp [other,mark,z,makeQuadratic,quadratic_coeff]
    refine ⟨⟨mark,by simpa [mark] using os.symm⟩,?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext rfl vy))

def tangentMarkEquiv (f : K[X]) (two : (2:K) ≠ 0) (sq : Squarefree f) :
    TangentMark f ≃ SmoothPoint f :=
  Equiv.ofBijective (tangentPoint sq) (tangentPoint_bijective f two sq)

abbrev DoublePart (f : K[X]) := {z : Part f 2 // ∃ r : K,z.1.1.u = quadratic r r}

def doublePartEquiv (f : K[X]) : TangentMark f ≃ DoublePart f :=
  Equiv.ofBijective (fun z => ⟨z.1.1.1,⟨z.1.1.2,by rw [mark_shape z.1,← z.2]⟩⟩) (by
    constructor
    · intro a b e
      have z := congrArg (fun w : DoublePart f => w.1) e
      change a.1.1.1 = b.1.1.1 at z
      have ae : a.1.1.1.1.1.u = quadratic a.1.1.2 a.1.1.2 := by rw [mark_shape a.1,← a.2]
      have br := b.1.2
      change b.1.1.1.1.1.u.eval b.1.1.2 = 0 at br
      rw [←z,ae,eval_quadratic,mul_self_eq_zero,sub_eq_zero] at br
      exact Subtype.ext (Subtype.ext (Prod.ext z br.symm))
    · rintro ⟨z,r,shape⟩
      let m : BaseMark f := ⟨(z,r),by simp [shape,eval_quadratic]⟩
      have e : other m = r := by simp [m,other,shape,quadratic_coeff]
      exact ⟨⟨m,e.symm⟩,rfl⟩)

def reflect {f : K[X]} (z : AffinePoint f) : AffinePoint f :=
  ⟨(z.1.1,-z.1.2),by simpa using z.2⟩

def samePairEquiv (f : K[X]) (two : (2:K) ≠ 0) : AffinePoint f ⊕ SmoothPoint f ≃ SamePair f :=
  Equiv.ofBijective (fun z => z.elim
    (fun z => ⟨(z,z),rfl⟩)
    (fun z => ⟨(z.1,reflect z.1),rfl⟩)) (by
      have diff (z : SmoothPoint f) : z.1 ≠ reflect z.1 := by
        intro e
        have eq : z.1.1.2 = -z.1.1.2 := congrArg (fun t : AffinePoint f => t.1.2) e
        have neg : 2*z.1.1.2 = 0 := by linear_combination eq
        exact (mul_ne_zero two z.2) neg
      constructor
      · rintro (a | a) (b | b) e
        · exact congrArg Sum.inl (congrArg (fun w : SamePair f => w.1.1) e)
        · have fst : a = b.1 := congrArg (fun w : SamePair f => w.1.1) e
          have snd : a = reflect b.1 := congrArg (fun w : SamePair f => w.1.2) e
          exact (diff b (fst.symm.trans snd)).elim
        · have fst : a.1 = b := congrArg (fun w : SamePair f => w.1.1) e
          have snd : reflect a.1 = b := congrArg (fun w : SamePair f => w.1.2) e
          exact (diff a (fst.trans snd.symm)).elim
        · exact congrArg Sum.inr (Subtype.ext (congrArg (fun w : SamePair f => w.1.1) e))
      · rintro ⟨⟨a,b⟩,r⟩
        have e : a.1.2^2 = b.1.2^2 := by rw [a.2,b.2,r]
        have fac : (a.1.2-b.1.2)*(a.1.2+b.1.2)=0 := by linear_combination e
        rcases mul_eq_zero.mp fac with h | h
        · have ab : a=b := Subtype.ext (Prod.ext r (sub_eq_zero.mp h))
          exact ⟨Sum.inl a,Subtype.ext (Prod.ext rfl ab)⟩
        · have ab : reflect a=b :=
            Subtype.ext (Prod.ext r (by
              change -a.1.2 = b.1.2
              linear_combination -h))
          by_cases ha : a.1.2 = 0
          · have re : a = reflect a := Subtype.ext (Prod.ext rfl (by simp [reflect,ha]))
            exact ⟨Sum.inl a,Subtype.ext (Prod.ext rfl (re.trans ab))⟩
          · exact ⟨Sum.inr ⟨a,ha⟩,Subtype.ext (Prod.ext rfl ab)⟩)

theorem mark_card [Finite K] (f : K[X]) (two : (2:K) ≠ 0) (sq : Squarefree f) :
    Nat.card (BaseMark f) + Nat.card (AffinePoint f) = Nat.card (AffinePoint f)^2 := by
  letI := reducedFinite f
  let distinct (z : BaseMark f) := z.1.2 ≠ other z
  have e : {z : BaseMark f // ¬distinct z} ≃ TangentMark f :=
    ⟨fun z => ⟨z.1,not_not.mp z.2⟩,fun z => ⟨z.1,not_not.mpr z.2⟩,fun _ => rfl,fun _ => rfl⟩
  have c := Nat.card_congr (Equiv.sumCompl distinct)
  rw [Nat.card_sum,Nat.card_congr e] at c
  change Nat.card (DistinctMark f) + Nat.card (TangentMark f) = _ at c
  rw [Nat.card_congr (distinctMarkEquiv f),Nat.card_congr (tangentMarkEquiv f two sq)] at c
  have a := Nat.card_congr (Equiv.sumCompl (fun z : AffinePoint f × AffinePoint f =>
    z.1.1.1 = z.2.1.1))
  rw [Nat.card_sum,Nat.card_prod,← pow_two] at a
  change Nat.card (SamePair f) + Nat.card (DistinctPair f) = _ at a
  rw [← Nat.card_congr (samePairEquiv f two),Nat.card_sum] at a
  omega

theorem double_card [Finite K] (f : K[X]) (two : (2:K) ≠ 0) (sq : Squarefree f) :
    Nat.card (DoublePart f) + Nat.card (BranchPoint f) = Nat.card (AffinePoint f) := by
  rw [← Nat.card_congr (doublePartEquiv f),Nat.card_congr (tangentMarkEquiv f two sq)]
  have e := Nat.card_congr (Equiv.sumCompl (fun z : AffinePoint f => z.1.2 = 0))
  rw [Nat.card_sum] at e
  change Nat.card (BranchPoint f) + Nat.card (SmoothPoint f) = _ at e
  omega


end CantorPointCountSplit
