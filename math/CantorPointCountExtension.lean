module

public import CantorPointCountField
public import CantorPointCountSplit

@[expose] public section

/-! Astra 6.2. A marked root outside the prime field gives one
actual reduced quadratic through its two conjugate points. -/
noncomputable section
namespace CantorPointCountExtension
open Polynomial GuardedCantorAffine GuardedCantorStep CantorPointCountBase
open CantorPointCountSplit CantorPointCountField
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

variable {p : ℕ} [Fact p.Prime] [NeZero p]

abbrev ExtPoint (f : (Base p)[X]) := AffinePoint (f.map (lift p))

abbrev ExtMark (f : (Base p)[X]) :=
  {z : Part f 2 × Ext p // (z.1.1.1.u.map (lift p)).eval z.2 = 0}

def IsBase (x : Ext p) : Prop := ∃ r : Base p,lift p r = x

abbrev OuterMark (f : (Base p)[X]) := {z : ExtMark f // ¬IsBase z.1.2}
abbrev OuterPoint (f : (Base p)[X]) := {z : ExtPoint f // ¬IsBase z.1.1}

theorem conjugate_distinct (x : Ext p) (h : ¬IsBase x) : x ≠ conjugate p x := by
  intro e
  exact h ((fixed_iff_base x).mp e.symm)

theorem descended_quadratic (x : Ext p) :
    ∃ u : (Base p)[X],u.Monic ∧ u.natDegree=2 ∧ u.map (lift p) = quadratic x (conjugate p x) := by
  have ht : conjugate p (x+conjugate p x) = x+conjugate p x := by
    rw [map_add,conjugate_twice,add_comm]
  have hn : conjugate p (x*conjugate p x) = x*conjugate p x := by
    rw [map_mul,conjugate_twice,mul_comm]
  obtain ⟨t,et⟩ := (fixed_iff_base _).mp ht
  obtain ⟨n,en⟩ := (fixed_iff_base _).mp hn
  let u : (Base p)[X] := X^2-C t*X+C n
  have e : u.map (lift p) = quadratic x (conjugate p x) := by
    simp only [u,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,et,en,quadratic,map_add,map_mul]
    ring
  refine ⟨u,?_,?_ ,e⟩
  · apply (monic_map_iff (f := lift p)).mp
    rw [e]
    exact quadratic_monic _ _
  · rw [←natDegree_map_eq_of_injective lift_injective u,e,quadratic_degree]

theorem descended_line (x y : Ext p) (hx : x ≠ conjugate p x) :
    ∃ v : (Base p)[X],v.degree ≤ 1 ∧ (v.map (lift p)).eval x = y := by
  let a := (conjugate p y-y)/(conjugate p x-x)
  let b := y-a*x
  have nz : conjugate p x-x ≠ 0 := sub_ne_zero.mpr hx.symm
  have eq : a*(conjugate p x-x) = conjugate p y-y := div_mul_cancel₀ _ nz
  have fa : conjugate p a = a := by
    change conjugate p ((conjugate p y-y)/(conjugate p x-x)) = _
    rw [map_div₀,map_sub,map_sub,conjugate_twice,conjugate_twice,
      show y-conjugate p y = -(conjugate p y-y) by ring,
      show x-conjugate p x = -(conjugate p x-x) by ring,neg_div_neg_eq]
  have fb : conjugate p b = b := by
    change conjugate p (y-a*x) = y-a*x
    rw [map_sub,map_mul,fa]
    linear_combination -eq
  obtain ⟨A,ea⟩ := (fixed_iff_base a).mp fa
  obtain ⟨B,eb⟩ := (fixed_iff_base b).mp fb
  let v : (Base p)[X] := C A*X+C B
  refine ⟨v,?_,?_⟩
  · simpa [v,line] using (line_degree (0:Base p) B A)
  · simp only [v,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
      eval_add,eval_mul,eval_X,eval_C,ea,eb,b]
    ring

private theorem quadratic_unique {u : (Ext p)[X]} (mon : u.Monic) (d : u.natDegree = 2)
    {x y : Ext p} (ne : x ≠ y) (hx : u.eval x = 0) (hy : u.eval y = 0) :
    u = quadratic x y := by
  apply eq_of_monic_of_dvd_of_natDegree_le (quadratic_monic _ _) mon
  · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit).mul_dvd
      (dvd_iff_isRoot.mpr hx) (dvd_iff_isRoot.mpr hy)
  · rw [d,quadratic_degree]

theorem ext_ordinate {f : (Base p)[X]} (z : ExtMark f) :
    ((z.1.1.1.1.v.map (lift p)).eval z.1.2)^2 = (f.map (lift p)).eval z.1.2 := by
  have div := Polynomial.map_dvd (lift p) z.1.1.1.2.1.2
  rw [Polynomial.map_sub,Polynomial.map_pow] at div
  have e := eval_eq_zero_of_dvd_of_eval_eq_zero div z.2
  rwa [eval_sub,eval_pow,sub_eq_zero,eq_comm] at e

def pointFromOuterMark {f : (Base p)[X]} (z : OuterMark f) : OuterPoint f :=
  ⟨⟨(z.1.1.2,(z.1.1.1.1.1.v.map (lift p)).eval z.1.1.2),ext_ordinate z.1⟩,z.2⟩

theorem outer_bijective (f : (Base p)[X]) :
    Function.Bijective (pointFromOuterMark (f:=f)) := by
  constructor
  · intro a b e
    have x : a.1.1.2 = b.1.1.2 := congrArg (fun t : OuterPoint f => t.1.1.1) e
    have y : (a.1.1.1.1.1.v.map (lift p)).eval a.1.1.2 =
        (b.1.1.1.1.1.v.map (lift p)).eval b.1.1.2 :=
      congrArg (fun t : OuterPoint f => t.1.1.2) e
    let r := a.1.1.2
    let s := conjugate p r
    have ne : r ≠ s := conjugate_distinct r a.2
    have ureps (z : OuterMark f) (h : z.1.1.2 = r) :
        z.1.1.1.1.1.u.map (lift p) = quadratic r s := by
      have mon := z.1.1.1.1.2.1.1.map (lift p)
      have dg := z.1.1.1.2
      have hr : (z.1.1.1.1.1.u.map (lift p)).eval r = 0 := h ▸ z.1.2
      have hs : (z.1.1.1.1.1.u.map (lift p)).eval s = 0 := by
        change (z.1.1.1.1.1.u.map (lift p)).eval (conjugate p r) = 0
        rw [eval_conjugate,hr,map_zero]
      apply quadratic_unique mon _ ne hr hs
      rwa [natDegree_map_eq_of_injective lift_injective]
    have u := (ureps a rfl).trans (ureps b x.symm).symm
    have yr : (a.1.1.1.1.1.v.map (lift p)).eval r =
        (b.1.1.1.1.1.v.map (lift p)).eval r := by
      rw [←x] at y
      exact y
    have ys : (a.1.1.1.1.1.v.map (lift p)).eval s =
        (b.1.1.1.1.1.v.map (lift p)).eval s := by
      change _ = (b.1.1.1.1.1.v.map (lift p)).eval (conjugate p r)
      rw [show s = conjugate p r from rfl,eval_conjugate,eval_conjugate,yr]
    have v := line_unique
      (by rw [degree_map_eq_of_injective lift_injective]; exact v_degree_quadratic a.1.1.1)
      (by rw [degree_map_eq_of_injective lift_injective]; exact v_degree_quadratic b.1.1.1)
      ne yr ys
    exact Subtype.ext (Subtype.ext (Prod.ext
      (Subtype.ext (Subtype.ext (pair_eq (Polynomial.map_injective _ lift_injective u)
        (Polynomial.map_injective _ lift_injective v)))) x))
  · intro P
    let r := P.1.1.1
    let y := P.1.1.2
    let s := conjugate p r
    have ne : r ≠ s := conjugate_distinct r P.2
    obtain ⟨u,um,ud,ue⟩ := descended_quadratic r
    obtain ⟨v,vd,ve⟩ := descended_line r y ne
    have vr : (f.map (lift p) - (v.map (lift p))^2).eval r = 0 := by
      simp [ve,show y^2 = (f.map (lift p)).eval r from P.1.2]
    have vs : (f.map (lift p) - (v.map (lift p))^2).eval s = 0 := by
      have e := eval_conjugate (f-v^2) r
      simp only [Polynomial.map_sub,Polynomial.map_pow,vr,map_zero] at e
      exact e
    have d : u ∣ f-v^2 := by
      apply map_monic_dvd um
      rw [ue,Polynomial.map_sub,Polynomial.map_pow]
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit).mul_dvd
        (dvd_iff_isRoot.mpr vr) (dvd_iff_isRoot.mpr vs)
    let z := makeQuadratic um ud vd d
    let m : ExtMark f := ⟨(z,r),by simp [z,makeQuadratic,ue,eval_quadratic]⟩
    exact ⟨⟨m,P.2⟩,Subtype.ext (Subtype.ext (Prod.ext rfl ve))⟩

def outerEquiv (f : (Base p)[X]) : OuterMark f ≃ OuterPoint f :=
  Equiv.ofBijective pointFromOuterMark (outer_bijective f)


end CantorPointCountExtension
