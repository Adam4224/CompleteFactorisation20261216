module

public import LPPIntegralClass

@[expose] public section

/-! Astra 6.2. Stabilizers for the integral class relation are the
norm-one units of the actual nonmaximal order. -/
noncomputable section
namespace LPPIntegralNormUnits
open Polynomial LPPWeilBox LPPWeilFieldModel LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedInvolution LPPIntegralClass
open scoped Polynomial
set_option maxHeartbeats 5000000
set_option maxRecDepth 11000
variable {p : ℕ} {a b : ℤ}

theorem coefficientInOrder (I : Lattice p a b) (c : CM p a b)
    (stable : ∀ x∈I.ideal,c*x∈I.ideal) :
    ∃r : Order p a b, includeInt (p:ℤ) a b r=c := by
  let M := I.ideal * conjugateLattice (p:ℤ) a b I.ideal
  have preserve {x : CM p a b} (h : x∈M) : c*x∈M := by
    apply Submodule.mul_induction_on (C:=fun y=>c*y∈M) h
    · intro x hx y hy
      rw [←mul_assoc]
      exact Submodule.mul_mem_mul (stable x hx) hy
    · intro x y hx hy
      rw [mul_add]
      exact Submodule.add_mem M hx hy
  have bm : (I.beta:CM p a b)∈M := by
    change (I.beta:CM p a b)∈I.ideal * conjugateLattice (p:ℤ) a b I.ideal
    rw [I.product]
    exact Submodule.subset_span (Set.mem_singleton _)
  have prod := preserve bm
  change c*(I.beta:CM p a b)∈I.ideal * conjugateLattice (p:ℤ) a b I.ideal at prod
  rw [I.product, Submodule.mem_span_singleton] at prod
  obtain ⟨r,h⟩ := prod
  change r • (I.beta:CM p a b)=c*I.beta at h
  rw [Algebra.smul_def] at h
  have div := congrArg (fun s : CM p a b=>s*(↑I.beta⁻¹:CM p a b)) h
  exact ⟨r,by simpa only [mul_assoc,I.beta.mul_inv,mul_one] using div⟩

def Stabilizes (I : Lattice p a b) (c : (CM p a b)ˣ) : Prop :=
    (∀ y : CM p a b,y∈I.ideal ↔ ∃ x∈I.ideal,(c:CM p a b)*x=y) ∧
    (c:CM p a b)*conjugation (p:ℤ) a b (c:CM p a b)*(I.beta:CM p a b)=I.beta

def normOne (u : (Order p a b)ˣ) : Prop :=
  (u:Order p a b)*integralConj (p:ℤ) a b (u:Order p a b)=1

def liftUnit (u : (Order p a b)ˣ) : (CM p a b)ˣ :=
  Units.map (includeInt (p:ℤ) a b) u

theorem stable_iff_norm_one (I : Lattice p a b) (c : (CM p a b)ˣ) :
    Stabilizes I c ↔ ∃ u : (Order p a b)ˣ, liftUnit u=c ∧ normOne u := by
  constructor
  · rintro ⟨h,form⟩
    have forward (x : CM p a b) (hx : x∈I.ideal) : (c:CM p a b)*x∈I.ideal :=
      (h _).mpr ⟨x,hx,rfl⟩
    have backward (y : CM p a b) (hy : y∈I.ideal) : (↑c⁻¹:CM p a b)*y∈I.ideal := by
      obtain ⟨x,hx,ex⟩ := (h y).mp hy
      rw [←ex,←mul_assoc,c.inv_mul,one_mul]
      exact hx
    obtain ⟨r,hr⟩ := coefficientInOrder I c forward
    obtain ⟨s,hs⟩ := coefficientInOrder I (↑c⁻¹:CM p a b) backward
    have mul : r*s=1 := by
      apply includeInjective (p:ℤ) a b
      rw [map_mul,hr,hs,c.mul_inv,map_one]
    let u : (Order p a b)ˣ := Units.mkOfMulEqOne r s mul
    have hu : liftUnit u=c := Units.ext hr
    refine ⟨u,hu,?_⟩
    unfold normOne
    apply includeInjective (p:ℤ) a b
    change includeInt (p:ℤ) a b (r*integralConj (p:ℤ) a b r)=_
    rw [map_mul,←conjugationInt,hr,map_one]
    have hnorm := congrArg (fun s : CM p a b=>s*(↑I.beta⁻¹:CM p a b)) form
    simpa only [mul_assoc,I.beta.mul_inv,mul_one] using hnorm
  · rintro ⟨u,rfl,norm⟩
    have val : (liftUnit u:CM p a b)=includeInt (p:ℤ) a b (u:Order p a b) := rfl
    have valInv : (↑(liftUnit u)⁻¹:CM p a b)=includeInt (p:ℤ) a b (↑u⁻¹:Order p a b) := rfl
    constructor
    · intro y
      constructor
      · intro hy
        refine ⟨(↑(liftUnit u)⁻¹:CM p a b)*y,?_,?_⟩
        · rw [valInv,←Algebra.smul_def]
          exact I.ideal.smul_mem (↑u⁻¹:Order p a b) hy
        · rw [←mul_assoc,(liftUnit u).mul_inv,one_mul]
      · rintro ⟨x,hx,rfl⟩
        rw [val,←Algebra.smul_def]
        exact I.ideal.smul_mem (u:Order p a b) hx
    · have hn := congrArg (includeInt (p:ℤ) a b) norm
      change includeInt (p:ℤ) a b ((u:Order p a b)*integralConj (p:ℤ) a b u)=
        includeInt (p:ℤ) a b 1 at hn
      rw [map_mul, ←conjugationInt,map_one,←val] at hn
      rw [hn,one_mul]

theorem liftUnit_injective : Function.Injective (liftUnit (p:=p) (a:=a) (b:=b)) := by
  intro u v e
  apply Units.ext
  exact includeInjective (p:ℤ) a b (congrArg Units.val e)

#print axioms coefficientInOrder
#print axioms stable_iff_norm_one
#print axioms liftUnit_injective
end LPPIntegralNormUnits
