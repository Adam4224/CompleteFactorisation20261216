module

public import AuxiliaryOuterBand

@[expose] public section

/-! Astra 6.2. Transfer of single-parent reference comparison through
an entire public request, including both forbidden-prime masks. -/
noncomputable section
namespace PhysicalModeComparison
open Finset Filter Real OriginalMainCalibration
open scoped Classical BigOperators
set_option maxHeartbeats 1200000

theorem lift {e e' x x' h h' : ℕ} {C ω : ℝ} (ω0 : 0<ω) (C0 : 0≤C) (o : Mode e e' ω ω0)
    (guard : ∀P : ℕ,2^e'≤P → 0<(CompleteBandMoment.allowed P h).card ∧
      ((CompleteBandMoment.band P).card:ℝ)≤3*((CompleteBandMoment.allowed P h).card:ℝ))
    (pair : ∀p p' : ℕ,0<p → p≤2^e → 0<p' → p'≤2^e → p≤2*p' → p'≤2*p →
      FixedContentBand.dens e' x' p'≤C*FixedContentBand.dens e' x p) :
    PhysicalPointTest.ref o.ask x' h'≤max C (3*(2*C/ω))*PhysicalPointTest.ref o.ask x h := by
  have nonneg (X p : ℕ) : 0≤FixedContentBand.dens e' X p :=
    div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  cases o with
  | ordinary =>
    have one : (1:ℕ)≤2^e := Nat.pow_pos (by decide : (0:ℕ)<2)
    exact (pair 1 1 (by decide) one (by decide) one (by decide) (by decide)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (nonneg _ _))
  | octave P W lo hi weights =>
    have pop := guard P lo
    have inBand {h p : ℕ} (mem : p∈CompleteBandMoment.allowed P h) :
        P<p ∧ p≤2*P := mem_Ioc.mp (mem_filter.mp (mem_filter.mp mem).1).1
    have budget := PhysicalAllowedComparison.price (h:=h') (k:=h)
      (f:=fun p=>W p*FixedContentBand.dens e' x' p/p)
      (g:=fun p=>W p*FixedContentBand.dens e' x p/p)
      (C:=2*C/ω) (by positivity) (P:=P) ?_ ?_ pop.1 pop.2
    · exact budget.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (PhysicalPointTest.refNonneg (.band P ω W lo ω0 weights) _ _))
    · intro p pm t tm
      obtain ⟨pL,pU⟩ := inBand pm
      obtain ⟨tL,tU⟩ := inBand tm
      have pr : 0<p := Nat.zero_le P |>.trans_lt pL
      have tr : 0<t := Nat.zero_le P |>.trans_lt tL
      have pq : p≤2*t := by omega
      have tq : t≤2*p := by omega
      have H := pair t p tr (tU.trans hi) pr (pU.trans hi) tq pq
      apply AuxiliaryOuterBand.weightPrice ω0 C0 (nonneg _ _) (nonneg _ _) (Nat.cast_pos.mpr pr) (Nat.cast_pos.mpr tr)
        (by exact_mod_cast tq) (weights p (mem_filter.mp pm).1).2 (weights t (mem_filter.mp tm).1).1 H rfl rfl
    · intro t tm
      exact div_nonneg (mul_nonneg (ω0.le.trans (weights t (mem_filter.mp tm).1).1) (nonneg _ _)) (Nat.cast_nonneg t)

end PhysicalModeComparison
#print axioms PhysicalModeComparison.lift
