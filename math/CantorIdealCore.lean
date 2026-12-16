module

public import CantorComposition
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-! Astra 6.2. Explicit generators of a Cantor product ideal. -/
noncomputable section
namespace CantorIdealCore
open Ideal

theorem four {R : Type*} [EuclideanDomain R] (a b c d : R)
    (primitive : ∀h,h∣a → h∣b → h∣c → h∣d → IsUnit h) :
    ∃i j k l : R,i*a+j*b+k*c+l*d=1 := by
  classical
  let x := EuclideanDomain.gcd a b
  let y := EuclideanDomain.gcd c d
  let h := EuclideanDomain.gcd x y
  have hx := EuclideanDomain.gcd_dvd_left x y
  have hy := EuclideanDomain.gcd_dvd_right x y
  obtain ⟨v,e⟩ := (primitive h (hx.trans (EuclideanDomain.gcd_dvd_left a b)) (hx.trans (EuclideanDomain.gcd_dvd_right a b))
    (hy.trans (EuclideanDomain.gcd_dvd_left c d)) (hy.trans (EuclideanDomain.gcd_dvd_right c d))).exists_left_inv
  let A := v*EuclideanDomain.gcdA x y;let B := v*EuclideanDomain.gcdB x y
  refine ⟨A*EuclideanDomain.gcdA a b,A*EuclideanDomain.gcdB a b,B*EuclideanDomain.gcdA c d,B*EuclideanDomain.gcdB c d,?_⟩
  calc
    _ = A*(a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b)+B*(c*EuclideanDomain.gcdA c d+d*EuclideanDomain.gcdB c d) := by ring
    _ = v*h := by rw [←EuclideanDomain.gcd_eq_gcd_ab,←EuclideanDomain.gcd_eq_gcd_ab]
                  change v*EuclideanDomain.gcdA x y*x+v*EuclideanDomain.gcdB x y*y=v*EuclideanDomain.gcd x y
                  rw [EuclideanDomain.gcd_eq_gcd_ab];ring
    _ = 1 := e

variable {S : Type*} [CommRing S]
def pair (a b : S) := Ideal.span ({a,b}:Set S)

theorem first (a b : S) : a∈pair a b := Ideal.subset_span (Set.mem_insert a _)
theorem second (a b : S) : b∈pair a b := Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))

theorem pairLE (a b : S) (I : Ideal S) (ha : a∈I) (hb : b∈I) : pair a b≤I := by
  intro x hx
  obtain ⟨u,v,e⟩ := Ideal.mem_span_pair.mp hx
  exact e ▸ I.add_mem (I.mul_mem_left u ha) (I.mul_mem_left v hb)

theorem productLE (a b c d : S) (I : Ideal S) (ac : a*c∈I) (ad : a*d∈I) (bc : b*c∈I) (bd : b*d∈I) :
    pair a b*pair c d≤I := by
  apply Ideal.mul_le.mpr
  intro x hx y hy
  obtain ⟨i,j,eqx⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨k,l,eqy⟩ := Ideal.mem_span_pair.mp hy
  rw [←eqx,←eqy,show (i*a+j*b)*(k*c+l*d)=((i*k)*(a*c)+(i*l)*(a*d))+((j*k)*(b*c)+(j*l)*(b*d)) by ring]
  exact I.add_mem (I.add_mem (I.mul_mem_left _ ac) (I.mul_mem_left _ ad)) (I.add_mem (I.mul_mem_left _ bc) (I.mul_mem_left _ bd))

theorem composition (d a b c v₁ v₂ y w P Q s i j k : S)
    (firstRoot : w-v₁=a*P) (secondRoot : w-v₂=b*Q) (common : (y-v₁)*(y-v₂)=d*(-c*(y-w)+a*b*s))
    (bez : i*a+j*b+k*c=1) (zero : i*Q+j*P-k*s=0)
    (primitive : ∃e f g h : S,e*d+f*P+g*Q+h*s=1) :
    pair (d*a) (y-v₁)*pair (d*b) (y-v₂)=pair (d*a*b) (d*(y-w)) := by
  let m := d*a*b;let t := d*(y-w)
  let L := pair (d*a) (y-v₁)*pair (d*b) (y-v₂)
  let I := pair m t
  have g₀ : (d*a)*(d*b)=d*m := by dsimp [m];ring
  have g₁ : d*a*(y-v₂)=a*t+Q*m := by dsimp only [m,t];linear_combination d*a*secondRoot
  have g₂ : (y-v₁)*(d*b)=b*t+P*m := by dsimp only [m,t];linear_combination d*b*firstRoot
  have g₃ : (y-v₁)*(y-v₂)=(-c)*t+s*m := by dsimp only [m,t];linear_combination common
  have mi : m∈I := first _ _
  have ti : t∈I := second _ _
  apply le_antisymm
  · apply productLE
    · rw [g₀];exact I.mul_mem_left _ mi
    · rw [g₁];exact I.add_mem (I.mul_mem_left _ ti) (I.mul_mem_left _ mi)
    · rw [g₂];exact I.add_mem (I.mul_mem_left _ ti) (I.mul_mem_left _ mi)
    · rw [g₃];exact I.add_mem (I.mul_mem_left _ ti) (I.mul_mem_left _ mi)
  have q₀ : d*m∈L := g₀ ▸ Ideal.mul_mem_mul (first _ _) (first _ _)
  have q₁ : a*t+Q*m∈L := g₁ ▸ Ideal.mul_mem_mul (first _ _) (second _ _)
  have q₂ : b*t+P*m∈L := g₂ ▸ Ideal.mul_mem_mul (second _ _) (first _ _)
  have q₃ : (-c)*t+s*m∈L := g₃ ▸ Ideal.mul_mem_mul (second _ _) (second _ _)
  have tl : t∈L := by
    have e : i*(a*t+Q*m)+j*(b*t+P*m)-k*((-c)*t+s*m)=t := by linear_combination t*bez+m*zero
    exact e ▸ L.sub_mem (L.add_mem (L.mul_mem_left i q₁) (L.mul_mem_left j q₂)) (L.mul_mem_left k q₃)
  have peel (v z : S) (h : v*t+z*m∈L) : z*m∈L := by
    simpa only [add_sub_cancel_left] using L.sub_mem h (L.mul_mem_left v tl)
  obtain ⟨e,f,g,h,bz⟩ := primitive
  have eq : e*(d*m)+f*(P*m)+g*(Q*m)+h*(s*m)=m := by linear_combination m*bz
  have ml := L.add_mem (L.add_mem (L.add_mem (L.mul_mem_left e q₀) (L.mul_mem_left f (peel b P q₂)))
    (L.mul_mem_left g (peel a Q q₁))) (L.mul_mem_left h (peel (-c) s q₃))
  exact pairLE m t L (eq ▸ ml) tl
end CantorIdealCore
#print axioms CantorIdealCore.four
#print axioms CantorIdealCore.composition
