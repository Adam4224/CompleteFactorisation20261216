module

public import BitGenusCMFrobeniusWords

@[expose] public section

/-! A square root of the real discriminant up to a positive integral factor acts by an integral Frobenius expression. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


include R in
theorem real_word (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
    {n : ℕ} (hn : 0 < n) :
    ∃ (m : ℕ) (u : A J →+ A J), 0 < m ∧ Word (powerAct J n) u ∧
      ∀ x, u (u x) = ((m:ℤ)^2*deltaOne a b) • x := by
  obtain ⟨z,hz⟩ := radical (p := p) (a := a) (b := b)
  have one : 1 ∈ generated J n :=
    ⟨_,Word.id,fun x y h => by rw [one_mul];exact h⟩
  obtain ⟨m,hm,w⟩ := span_multiple (R := R) ord reg hn _ one (step_generated J n) z
  obtain ⟨u,t,h⟩ := w
  refine ⟨m,u,hm,t,fun x => Subtype.ext ?_⟩
  obtain ⟨y,hy⟩ := (J.1.ideal.restrictScalars ℤ).mkQ_surjective x.val
  change residue J y = _ at hy
  let c := (m:ℤ)^2*deltaOne a b
  rw [h _ _ (h _ _ hy.symm),← mul_assoc,nsmul_eq_mul,← pow_two,mul_pow,hz]
  change _ = c • x.val
  rw [← hy]
  have e : (c : LPPIntegralClass.CM p a b) = (m:LPPIntegralClass.CM p a b)^2 * (deltaOne a b : ℤ) := by
    simp [c]
  rw [← e,← zsmul_eq_mul]
  exact map_zsmul (J.1.ideal.restrictScalars ℤ).mkQ.toAddMonoidHom c y
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.real_word
