module

public import BitGenusCMLayoutDisplay

@[expose] public section

/-! Compare equal coefficient functions without changing either space. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]
open BitGenusThetaSections

namespace Display
variable {j : k →+* K} {P : k → K} (D : Display X j P)
variable {Z : Type} {Q : k → K} (E : Display Z j Q)

theorem compare_eq (e : P = Q) :
    ∃ m : X ≃ Z, (∀ x, E.q (m x) = D.q x) ∧ (∀ x, m (D.i x) = E.i (m x)) ∧
      ∀ f ∈ D.W, ∃ g ∈ E.W, ∀ x, g (m x) = f x := by
  subst Q
  exact D.compare E

end Display
end BitGenusTheta

namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
open BitGenusThetaSections BitGenusCurveDescent

open Polynomial
open scoped Polynomial

variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
variable {s t u v w l : Closure p} (L : Layout P s u v) (M : Layout Q t w l)

def Weighted (D : Common R) (I J : Pairs p a b)
    (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
    (e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S) :=
  ∃ w : (thetaSet D I ord reg).S → κ D.place.V, (∀ x, w x ≠ 0) ∧
    ∀ f ∈ spaceFour D I ord reg, ∃ g ∈ spaceFour D J ord reg, ∀ x, g (e x) = w x * f x

theorem Weighted.transfers {e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S}
    (h : Weighted D I J ord reg e) :
    (thetaSet D I ord reg).Transfers (thetaSet D J ord reg) e
        (spaceFour D I ord reg) (spaceFour D J ord reg) := by
  obtain ⟨w,nw,h⟩ := h
  intro f hf
  obtain ⟨g,hg,eq⟩ := h f hf
  exact ⟨g,hg,fun x => by rw [eq,mul_eq_zero,or_iff_right (nw x)]⟩

theorem match_sections (h : Set.range L.roots = Set.range M.roots) :
    ∃ e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S,
      (∀ x, M.q (e x) = L.q x) ∧
      (∀ x, e ((thetaSet D I ord reg).flip x) = (thetaSet D J ord reg).flip (e x)) ∧
      Weighted D I J ord reg e := by
  have eq : L.poly = M.poly := by
    funext z
    rw [Layout.poly,Layout.poly,root_order L.injective M.injective h]
  obtain ⟨e,f,i,tr⟩ := L.display.compare_eq M.display eq
  refine ⟨e,f,i,fun x => M.frame.w (e x) ^ 2 / L.frame.w x ^ 2,
    fun x => div_ne_zero (pow_ne_zero _ (M.frame.weight _)) (pow_ne_zero _ (L.frame.weight _)),
    fun g gm => ?_⟩
  let u := fun x => g x / L.frame.w x ^ 2
  have m : u ∈ L.display.W := by
    have a : L.weightMap u = g := by
      funext x
      exact mul_div_cancel₀ _ (pow_ne_zero _ (L.frame.weight x))
    change u ∈ L.W
    apply Submodule.mem_comap.mpr
    rw [a]
    exact gm
  obtain ⟨r,mr,hr⟩ := tr u m
  refine ⟨M.weightMap r,mr,fun x => ?_⟩
  change M.frame.w (e x) ^ 2 * r (e x) = _
  rw [hr]
  change M.frame.w (e x) ^ 2 * (g x / L.frame.w x ^ 2) = _
  ring

def Corresponds (P : Chart D I ord reg) (Q : Chart D J ord reg)
    (e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S) :=
  ∃ (s t u v : Closure p), u ≠ 0 ∧
    ∀ z h, P.line.q z = moveLine s u v h → Q.line.q (e z) = moveLine t 1 0 h

theorem related_sections (h : Related P.line.branches Q.line.branches) :
    ∃ e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S,
      Corresponds P Q e ∧
      (∀ x, e ((thetaSet D I ord reg).flip x) = (thetaSet D J ord reg).flip (e x)) ∧
      Weighted D I J ord reg e := by
  obtain ⟨b,hb,d,hd,a,v,na,eq⟩ := h
  obtain ⟨s,rfl,⟨L⟩⟩ := layout_exists P hb v na
  obtain ⟨t,rfl,⟨M⟩⟩ := layout_exists Q hd 0 one_ne_zero
  have hr : Set.range L.roots = Set.range M.roots := by
    ext x
    rw [L.branch,M.branch,one_mul,add_zero,eq]
  obtain ⟨e,f,g,tr⟩ := match_sections L M hr
  refine ⟨e,⟨s,t,a,v,na,fun z x h => ?_⟩,g,tr⟩
  have p : L.q z = x := L.frame.e.symm_apply_eq.mpr h
  have q := (f z).trans p
  exact M.frame.e.symm_apply_eq.mp q

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.related_sections
