module

public import GuardedCantorAffine
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

/-! Astra 6.2. The degree-zero, linear, and split quadratic parts of
the actual reduced Mumford representatives. -/
noncomputable section
namespace CantorPointCountBase
open Polynomial GuardedCantorAffine GuardedCantorStep
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {K : Type*} [Field K]

abbrev AffinePoint (f : K[X]) := {r : K × K // r.2 ^ 2 = f.eval r.1}
abbrev SmoothPoint (f : K[X]) := {r : AffinePoint f // r.1.2 ≠ 0}
abbrev BranchPoint (f : K[X]) := {r : AffinePoint f // r.1.2 = 0}

abbrev Part (f : K[X]) (d : ℕ) := {z : Reduced f // z.1.u.natDegree = d}

theorem pair_eq {a b : Pair K} (u : a.u = b.u) (v : a.v = b.v) : a = b := by
  cases a
  cases b
  simp_all

theorem eval_ordinate {f : K[X]} (z : Reduced f) {r : K} (h : z.1.u.eval r = 0) :
    (z.1.v.eval r)^2 = f.eval r := by
  have e := eval_eq_zero_of_dvd_of_eval_eq_zero z.2.1.2 h
  rwa [eval_sub, eval_pow, sub_eq_zero, eq_comm] at e

def pointAt {f : K[X]} (z : Reduced f) (r : K) (h : z.1.u.eval r = 0) :
    AffinePoint f := ⟨(r,z.1.v.eval r),eval_ordinate z h⟩

theorem part_card_zero (f : K[X]) : Nat.card (Part f 0) = 1 := by
  have shape (z : Part f 0) : z.1.1 = ⟨1,0⟩ := by
    have u := (Polynomial.Monic.natDegree_eq_zero z.1.2.1.1).mp z.2
    have v := z.1.2.2.2
    rw [u, degree_one] at v
    exact pair_eq u (degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp v))
  let z : Part f 0 := ⟨⟨⟨1,0⟩,⟨monic_one,one_dvd _⟩,by simp [Pair.reduced]⟩,by simp⟩
  have e : Part f 0 ≃ Unit :=
    ⟨fun _ => (), fun _ => z,
      fun a => Subtype.ext (Subtype.ext ((shape z).trans (shape a).symm)),
      fun _ => rfl⟩
  simpa using Nat.card_congr e

theorem linear_shapes {f : K[X]} (z : Part f 1) :
    z.1.1.u = X - C (-z.1.1.u.coeff 0) ∧ z.1.1.v = C (z.1.1.v.coeff 0) := by
  constructor
  · simpa only [map_neg,sub_neg_eq_add] using z.1.2.1.1.eq_X_add_C z.2
  · apply eq_C_of_natDegree_eq_zero
    by_cases h : z.1.1.v = 0
    · simp [h]
    · have d := natDegree_lt_natDegree h z.1.2.2.2
      omega

def linearPair {f : K[X]} (P : AffinePoint f) : Part f 1 := by
  let u : K[X] := X - C P.1.1
  let v : K[X] := C P.1.2
  have ud : u.degree = 1 := degree_X_sub_C _
  refine ⟨⟨⟨u,v⟩,⟨monic_X_sub_C _,?_⟩,⟨?_,?_⟩⟩,?_⟩
  · apply dvd_iff_isRoot.mpr
    simp [IsRoot,v,P.2]
  · change u.natDegree ≤ 2
    rw [natDegree_eq_of_degree_eq_some ud]
    decide
  · change v.degree < u.degree
    rw [ud]
    exact degree_C_le.trans_lt (by decide)
  · exact natDegree_eq_of_degree_eq_some ud

def affineEquivLinear (f : K[X]) : AffinePoint f ≃ Part f 1 :=
  Equiv.ofBijective linearPair (by
    constructor
    · intro a b e
      have r := congrArg (fun z : Part f 1 => z.1.1.u.coeff 0) e
      have y := congrArg (fun z : Part f 1 => z.1.1.v.coeff 0) e
      simp [linearPair] at r y
      exact Subtype.ext (Prod.ext r y)
    · intro z
      have hu := (linear_shapes z).1
      have hv := (linear_shapes z).2
      let r := -z.1.1.u.coeff 0
      have root : z.1.1.u.eval r = 0 := by
        have e := congrArg (eval r) hu
        simpa [show (-z.1.1.u.coeff 0) = r from rfl] using e
      let P := pointAt z.1 r root
      refine ⟨P,Subtype.ext (Subtype.ext (pair_eq ?_ ?_))⟩
      · simpa [linearPair, P, pointAt, r] using hu.symm
      · have e := congrArg (eval r) hv
        have h : z.1.1.v.eval r = z.1.1.v.coeff 0 := by simpa using e
        simpa [linearPair, P, pointAt, h] using hv.symm)

theorem reduced_card_parts [Finite K] (f : K[X]) :
    Nat.card (Reduced f) = 1 + Nat.card (AffinePoint f) + Nat.card (Part f 2) := by
  letI := reducedFinite f
  let condition (z : Reduced f) := z.1.u.natDegree = 0
  let second (z : {z : Reduced f // ¬condition z}) := z.1.1.u.natDegree = 1
  have one : {z : {z : Reduced f // ¬condition z} // second z} ≃ Part f 1 :=
    ⟨fun z => ⟨z.1.1,z.2⟩, fun z => ⟨⟨z.1,by simp [condition,z.2]⟩,z.2⟩,
       fun _ => rfl, fun _ => rfl⟩
  have two : {z : {z : Reduced f // ¬condition z} // ¬second z} ≃ Part f 2 :=
    ⟨fun z => ⟨z.1.1,by
       have b := z.1.1.2.2.1
       have h₀ : z.1.1.1.u.natDegree ≠ 0 := z.1.2
       have h₁ : z.1.1.1.u.natDegree ≠ 1 := z.2
       omega⟩,
     fun z => ⟨⟨z.1,by simp [condition,z.2]⟩,by simp [second,z.2]⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr (Equiv.sumCompl condition),Nat.card_sum,
    ← Nat.card_congr (Equiv.sumCompl second),Nat.card_sum,
    Nat.card_congr one,Nat.card_congr two,← Nat.card_congr (affineEquivLinear f)]
  change Nat.card (Part f 0) + _ = _
  rw [part_card_zero, Nat.add_assoc]

theorem quadratic_factor {u : K[X]} (mon : u.Monic) (deg : u.natDegree = 2)
    {r : K} (root : u.eval r = 0) :
    u = (X - C r) * (X - C (-u.coeff 1-r)) := by
  obtain ⟨v,e⟩ := dvd_iff_isRoot.mpr root
  have vm := (monic_X_sub_C r).of_mul_monic_left (e ▸ mon)
  have vd : v.natDegree = 1 := by
    have d := congrArg natDegree e
    rw [deg,natDegree_mul (monic_X_sub_C r).ne_zero vm.ne_zero,natDegree_X_sub_C] at d
    omega
  have form := e.trans (congrArg (fun q => (X - C r)*q) (vm.eq_X_add_C vd))
  have co := congrArg (fun q : K[X] => q.coeff 1) form
  have ce : u.coeff 1 = v.coeff 0-r := by
    change u.coeff 1 = ((X - C r) * (X + C (v.coeff 0))).coeff 1 at co
    rw [show (X - C r) * (X + C (v.coeff 0)) =
       X^2 + C (v.coeff 0-r)*X-C (r*v.coeff 0) by simp only [map_sub,map_mul]; ring] at co
    simpa [coeff_C_mul, coeff_X_pow] using co
  have sol : -u.coeff 1-r = -v.coeff 0 := by rw [ce]; ring
  simpa [sol,sub_eq_add_neg] using form

theorem doubleRoot_iff (r : K) (v : K[X]) :
    (X - C r)^2 ∣ v ↔ v.eval r = 0 ∧ v.derivative.eval r = 0 := by
  constructor
  · intro h
    obtain ⟨q,e⟩ := h
    simp [e, derivative_pow]
  · rintro ⟨a,b⟩
    obtain ⟨q,h⟩ := dvd_iff_isRoot.mpr a
    have dq : q.eval r = 0 := by simpa [h,derivative_mul] using b
    obtain ⟨s,hs⟩ := dvd_iff_isRoot.mpr dq
    refine ⟨s,?_⟩
    rw [h,hs,pow_two,mul_assoc]

def line (x y a : K) : K[X] := C a * (X - C x) + C y

theorem line_degree (x y a : K) : (line x y a).degree ≤ 1 := by
  refine degree_add_le _ _ |>.trans (max_le ?_ (degree_C_le.trans (by decide)))
  apply (degree_mul_le _ _).trans
  rw [degree_X_sub_C]
  simpa using add_le_add_left (degree_C_le (a := a)) 1

theorem line_expand {v : K[X]} (dv : v.degree ≤ 1) (r : K) :
    v = line r (v.eval r) (v.coeff 1) := by
  have e := eq_X_add_C_of_degree_le_one dv
  have ev := congrArg (eval r) e
  simp only [eval_add,eval_mul,eval_C,eval_X] at ev
  rw [line,ev,map_add,map_mul]
  linear_combination e

theorem line_unique {v w : K[X]} (dv : v.degree ≤ 1) (dw : w.degree ≤ 1)
    {r s : K} (distinct : r ≠ s) (hr : v.eval r = w.eval r)
    (hs : v.eval s = w.eval s) : v = w := by
  have ve := line_expand dv r
  have we := line_expand dw r
  have eq := hs
  rw [ve,we,hr] at eq
  simp only [line,eval_add,eval_mul,eval_sub,eval_C,eval_X] at eq
  have coeff : v.coeff 1 = w.coeff 1 :=
    mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm distinct)) (add_right_cancel eq)
  rw [ve,we,hr,coeff]

theorem v_degree_quadratic {f : K[X]} (z : Part f 2) : z.1.1.v.degree ≤ 1 := by
  have h := z.1.2.2.2
  rw [degree_eq_natDegree z.1.2.1.1.ne_zero,z.2] at h
  by_cases nv : z.1.1.v = 0
  · simp [nv]
  rw [degree_eq_natDegree nv] at h ⊢
  have e : z.1.1.v.natDegree < 2 := by exact_mod_cast h
  exact_mod_cast (show z.1.1.v.natDegree ≤ 1 by omega)

def makeQuadratic {f u v : K[X]} (mon : u.Monic) (deg : u.natDegree = 2)
    (lv : v.degree ≤ 1) (h : u ∣ f-v^2) : Part f 2 := by
  refine ⟨⟨⟨u,v⟩,⟨mon,h⟩,⟨deg.le,?_⟩⟩,deg⟩
  change v.degree < u.degree
  rw [degree_eq_natDegree mon.ne_zero,deg]
  exact lv.trans_lt (by decide)


end CantorPointCountBase
