module

public import BitGenusCMChartPoles
public import BitGenusCMRich
public import BitGenusThetaZeroTransport

@[expose] public section

/-! The restricted quartets of the periodic divisor satisfy the
residual pair criterion. -/
noncomputable section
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
variable (B : Line p (Closure p) (curve D J ord reg))

include B in
theorem section_system :
    (thetaSet D J ord reg).System (spaceFour D J ord reg) := by
  let T := thetaSet D J ord reg
  refine ⟨?_,?_,?_⟩
  · have six : Nat.card T.Branch = 6 := ramification D J ord reg
    exact Set.finite_coe_iff.mp (Nat.card_ne_zero.mp (show Nat.card T.Branch ≠ 0 by rw [six];decide)).2
  · intro a b ha hb hc z m
    obtain ⟨f,hf,h⟩ := T.residual ha hb hc m _ (quartets D J ord reg)
    exact ⟨_,⟨⟨f,hf⟩,rfl⟩,h⟩
  intro a b ha hb ab ab' z ma mb nz f g fm fn gm hf hg
  have sub : (net D J ord reg B).E ≤ spaceFour D J ord reg := fun _ h => h.1
  refine T.rigid_base (net D J ord reg B) B.fibers (seven D J ord reg) sub ha hb ab ab'
    ma mb ?_ ?_ fm fn gm hf hg
  · intro f m e
    exact (m.2 z).trans (by rw [e,mul_zero])
  obtain ⟨y,ny,hy⟩ := off_branch D J ord reg {T.flip z,T.flip (T.flip z)} (by simp)
  obtain ⟨s,sm,h,k,_⟩ := split_sheets D J ord reg (T.flip z) y
    (by rw [T.flip_flip];exact nz) hy (fun e => ny e)
  change s (T.flip (T.flip z)) = 0 at k
  rw [T.flip_flip] at k
  exact ⟨s,sm,k,h⟩

variable (I : Pairs p a b)

def group_of_sections (e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S)
    (flip : ∀ z, e ((thetaSet D I ord reg).flip z) = (thetaSet D J ord reg).flip (e z))
    (tr : (thetaSet D I ord reg).Transfers (thetaSet D J ord reg) e
      (spaceFour D I ord reg) (spaceFour D J ord reg)) : A I ≃+ A J :=
  let T := thetaSet D I ord reg
  let h : Finite (Two (A I)) := (Nat.card_ne_zero.mp (by
    rw [two_size I R ((Fact.out : p.Prime).odd_of_ne_two (by have := R.large; omega))];decide)).2
  T.groupMap _ e flip (T.respects_of_transfer _ e flip
    (section_system D I ord reg (chosenChart D I ord reg).line)
    (section_system D J ord reg (chosenChart D J ord reg).line) tr) (rich D I ord reg)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.group_of_sections
