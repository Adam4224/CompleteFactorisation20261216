module

public import EllipticShortFunctionField
public import RationalMapEmbedding
public import Batteries.Tactic.OpenPrivate
import all RationalMapEmbedding

@[expose] public section

/-! Astra 6.2. Pole bounds on the actual short-curve function field.
The rational and ordinate terms have even and odd orders, respectively.
The separation is used to infer regularity of a translated ordinate
from its cubic equation and to read off the descended chord's shape. -/
noncomputable section
namespace BitVeluInfinityOrder
open Polynomial EllipticShortFunctionField EllipticFrobeniusDegree
open private dominant from RationalMapEmbedding
open scoped Polynomial
set_option maxHeartbeats 9500000
set_option maxRecDepth 15000

variable {K : Type*} [Field K] (A B : K)

def pair (r s : RatFunc K) : F A B := embed A B r+yField (W A B)*embed A B s

theorem pair_add (r s t u : RatFunc K) :
    pair A B (r+t) (s+u)=pair A B r s+pair A B t u := by
  simp only [pair,map_add,mul_add]
  abel

theorem pair_sub (r s t u : RatFunc K) :
    pair A B (r-t) (s-u)=pair A B r s-pair A B t u := by
  simp only [pair,map_sub,mul_sub]
  abel

theorem pair_mul (r s t u : RatFunc K) :
    pair A B (r*t+cubicFunc A B*(s*u)) (r*u+s*t)=pair A B r s*pair A B t u := by
  simp only [pair,map_add,map_mul,←y_square_field]
  ring

@[simp] theorem pair_rational (r : RatFunc K) : pair A B r 0=embed A B r := by
  simp only [pair,map_zero,mul_zero,add_zero]

@[simp] theorem pair_ordinate : pair A B 0 1=yField (W A B) := by
  simp only [pair,map_zero,map_one,mul_one,zero_add]

private theorem pair_zero (r s : RatFunc K) (eq : pair A B r s=0) : r=0 ∧ s=0 := by
  by_cases hs : s=0
  · refine ⟨(embed A B).injective ?_,hs⟩
    rw [hs,pair_rational] at eq
    exact eq.trans (map_zero _).symm
  · exfalso
    apply y_not_abscissa A B (-r/s)
    rw [map_div₀,map_neg]
    have embNZ : embed A B s≠0 := fun e=>hs ((embed A B).injective (e.trans (map_zero _).symm))
    exact ((eq_div_iff embNZ).mpr (eq_neg_of_add_eq_zero_right eq)).symm

theorem pair_injective {r s t u : RatFunc K} (eq : pair A B r s=pair A B t u) : r=t ∧ s=u := by
  have h := pair_zero A B (r-t) (s-u) (by rw [pair_sub,eq,sub_self])
  exact ⟨sub_eq_zero.mp h.1,sub_eq_zero.mp h.2⟩

/-- The bound for a rational coefficient, including the zero coefficient. -/
def Weight (shift : ℤ) (r : RatFunc K) (cap : ℤ) : Prop :=
  r≠0 → shift+2*r.intDegree≤cap

theorem weight_zero (shift cap : ℤ) : Weight shift (0 : RatFunc K) cap := fun h=>(h rfl).elim

theorem weight_exact {shift cap : ℤ} {r : RatFunc K} (h : shift+2*r.intDegree≤cap) :
    Weight shift r cap := fun _=>h

theorem weight_mono {shift n m : ℤ} {r : RatFunc K} (h : Weight shift r n) (ord : n≤m) :
    Weight shift r m := fun nz=>(h nz).trans ord

theorem weight_add {shift n : ℤ} {r s : RatFunc K} (hr : Weight shift r n) (hs : Weight shift s n) :
    Weight shift (r+s) n := by
  intro total
  by_cases hz : r=0
  · rw [hz,zero_add] at total ⊢
    exact hs total
  by_cases sz : s=0
  · rw [sz,add_zero] at total ⊢
    exact hr hz
  have upper := RatFunc.intDegree_add_le total
  have dr := hr hz
  have ds := hs sz
  omega

theorem weight_neg {shift n : ℤ} {r : RatFunc K} (h : Weight shift r n) : Weight shift (-r) n := by
  intro nz
  rw [RatFunc.intDegree_neg]
  exact h (neg_ne_zero.mp nz)

theorem weight_mul {shift₁ shift₂ n m : ℤ} {r s : RatFunc K}
    (hr : Weight shift₁ r n) (hs : Weight shift₂ s m) : Weight (shift₁+shift₂) (r*s) (n+m) := by
  intro nz
  have r0 : r≠0 := fun e=>nz (by rw [e,zero_mul])
  have s0 : s≠0 := fun e=>nz (by rw [e,mul_zero])
  rw [RatFunc.intDegree_mul r0 s0]
  have pr := hr r0
  have ps := hs s0
  omega

theorem rational_inverse_degree {r : RatFunc K} (nz : r≠0) : (r⁻¹).intDegree= -r.intDegree := by
  have h := RatFunc.intDegree_mul nz (inv_ne_zero nz)
  rw [mul_inv_cancel₀ nz,RatFunc.intDegree_one] at h
  omega

theorem cubic_weight : Weight (-6) (cubicFunc A B) 0 := by
  apply weight_exact
  norm_num [RatFunc.intDegree_polynomial,cubic_degree]

private theorem cubic_nonzero : cubicFunc A B≠0 := RatFunc.algebraMap_ne_zero (fun e=>by
  have h := cubic_degree A B
  rw [e,natDegree_zero] at h
  omega)

private theorem separated {r s : RatFunc K} {n : ℤ} (h : Weight 0 (r^2+cubicFunc A B*s^2) (2*n)) :
    Weight 0 r n ∧ Weight 3 s n := by
  have shift : (cubicFunc A B).intDegree=3 := by norm_num [RatFunc.intDegree_polynomial,cubic_degree]
  have squared (t : RatFunc K) (nz : t≠0) : (t^2).intDegree=2*t.intDegree := by
    rw [pow_two,RatFunc.intDegree_mul nz nz,two_mul]
  by_cases hr : r=0
  · refine ⟨by rw [hr]; exact weight_zero 0 n,fun hs=>?_⟩
    have nz : r^2+cubicFunc A B*s^2≠0 := by
      rw [hr,zero_pow (by decide : 2≠0),zero_add]
      exact mul_ne_zero (cubic_nonzero A B) (pow_ne_zero _ hs)
    have p := h nz
    simp only [hr,zero_pow (by decide : 2≠0),zero_add] at p
    rw [RatFunc.intDegree_mul (cubic_nonzero A B) (pow_ne_zero _ hs),shift,squared s hs] at p
    omega
  by_cases hs : s=0
  · refine ⟨fun _=>?_,by rw [hs]; exact weight_zero 3 n⟩
    have p := h (by rw [hs,zero_pow (by decide : 2≠0),mul_zero,add_zero]; exact pow_ne_zero _ hr)
    rw [hs,zero_pow (by decide : 2≠0),mul_zero,add_zero,squared r hr] at p
    omega
  have dl := squared r hr
  have dr : (cubicFunc A B*s^2).intDegree=3+2*s.intDegree := by
    rw [RatFunc.intDegree_mul (cubic_nonzero A B) (pow_ne_zero _ hs),shift,squared s hs]
  have rightNZ : cubicFunc A B*s^2≠0 := mul_ne_zero (cubic_nonzero A B) (pow_ne_zero _ hs)
  by_cases order : (cubicFunc A B*s^2).intDegree<(r^2).intDegree
  · obtain ⟨nz,deg⟩ := dominant (pow_ne_zero 2 hr) rightNZ order
    have p := h nz
    rw [deg,dl] at p
    constructor <;> intro _ <;> omega
  · have other : (r^2).intDegree<(cubicFunc A B*s^2).intDegree := by omega
    obtain ⟨nz,deg⟩ := dominant rightNZ (pow_ne_zero 2 hr) other
    rw [add_comm] at nz deg
    have p := h nz
    rw [deg,dr] at p
    constructor <;> intro _ <;> omega

/-- Upper bound for the pole at infinity, with the zero function allowed.
The two rational coefficients are unique. -/
def OrderLE (z : F A B) (n : ℤ) : Prop :=
  ∃ r s : RatFunc K,pair A B r s=z ∧ Weight 0 r n ∧ Weight 3 s n

theorem order_pair {r s : RatFunc K} {n : ℤ} :
    OrderLE A B (pair A B r s) n ↔ Weight 0 r n ∧ Weight 3 s n := by
  constructor
  · rintro ⟨t,u,e,ht,hu⟩
    obtain ⟨rfl,rfl⟩ := pair_injective A B e
    exact ⟨ht,hu⟩
  · rintro ⟨hr,hs⟩
    exact ⟨r,s,rfl,hr,hs⟩

theorem order_rational {r : RatFunc K} {n : ℤ} : OrderLE A B (embed A B r) n ↔ Weight 0 r n := by
  rw [←pair_rational,order_pair]
  exact and_iff_left (weight_zero 3 n)

theorem order_mono {z : F A B} {n m : ℤ} (h : OrderLE A B z n) (ord : n≤m) : OrderLE A B z m := by
  obtain ⟨r,s,e,hr,hs⟩ := h
  exact ⟨r,s,e,weight_mono hr ord,weight_mono hs ord⟩

theorem order_add {z t : F A B} {n : ℤ} (hz : OrderLE A B z n) (ht : OrderLE A B t n) :
    OrderLE A B (z+t) n := by
  obtain ⟨r,s,hr,wr,ws⟩ := hz
  obtain ⟨u,v,hu,wu,wv⟩ := ht
  exact ⟨r+u,s+v,by rw [pair_add,hr,hu],weight_add wr wu,weight_add ws wv⟩

theorem order_sub {z t : F A B} {n : ℤ} (hz : OrderLE A B z n) (ht : OrderLE A B t n) :
    OrderLE A B (z-t) n := by
  obtain ⟨r,s,hr,wr,ws⟩ := hz
  obtain ⟨u,v,hu,wu,wv⟩ := ht
  exact ⟨r-u,s-v,by rw [pair_sub,hr,hu],by rw [sub_eq_add_neg]; exact weight_add wr (weight_neg wu),
    by rw [sub_eq_add_neg]; exact weight_add ws (weight_neg wv)⟩

theorem order_mul {z t : F A B} {n m : ℤ} (hz : OrderLE A B z n) (ht : OrderLE A B t m) :
    OrderLE A B (z*t) (n+m) := by
  obtain ⟨r,s,hr,wr,ws⟩ := hz
  obtain ⟨u,v,hu,wu,wv⟩ := ht
  refine ⟨r*u+cubicFunc A B*(s*v),r*v+s*u,by rw [pair_mul,hr,hu],?_,?_⟩
  · exact weight_add (weight_mul wr wu) (by
      simpa only [show (-6:ℤ)+(3+3)=0 by decide,zero_add] using
        weight_mul (cubic_weight A B) (weight_mul ws wv))
  · exact weight_add (by simpa only [zero_add] using weight_mul wr wv)
      (by simpa only [add_zero] using weight_mul ws wu)

theorem order_square_reflects {z : F A B} {n : ℤ} (h : OrderLE A B (z^2) (2*n)) : OrderLE A B z n := by
  obtain ⟨r,s,e⟩ := rational_pair A B z
  have eq : z^2=pair A B (r^2+cubicFunc A B*s^2) (r*s+s*r) := by
    rw [show z=pair A B r s from e]
    simpa only [pow_two] using (pair_mul A B r s r s).symm
  rw [eq,order_pair] at h
  exact ⟨r,s,e.symm,(separated A B h.1).1,(separated A B h.1).2⟩

theorem order_const (c : K) : OrderLE A B (embed A B (RatFunc.C c)) 0 := by
  apply (order_rational A B).mpr
  apply weight_exact
  simp only [RatFunc.intDegree_C,mul_zero,add_zero,le_refl]

theorem order_x : OrderLE A B (embed A B (RatFunc.X : RatFunc K)) 2 := by
  apply (order_rational A B).mpr
  apply weight_exact
  norm_num [RatFunc.intDegree_X]

theorem order_y : OrderLE A B (yField (W A B)) 3 := by
  rw [←pair_ordinate,order_pair]
  exact ⟨weight_zero _ _,weight_exact (by norm_num [RatFunc.intDegree_one])⟩

end BitVeluInfinityOrder

set_option linter.hashCommand false in
#print axioms BitVeluInfinityOrder.order_square_reflects
