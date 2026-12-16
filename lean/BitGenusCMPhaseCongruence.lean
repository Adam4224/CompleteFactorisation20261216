module

public import BitGenusCMFaithful
public import BitGenusCMCoordinates

@[expose] public section

/-! Equal reduced phase squares detect congruence of the integral
alternating forms at every prime-to-characteristic division level. -/
noncomputable section
namespace BitGenusCM.Periods
open Module Normalized
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
variable {M P : Type} [AddCommGroup M] [AddCommGroup P]
variable {L : Periods M} {S : Periods P} {O : ValuationSubring ℂ} {m n d : ℕ}
variable (L S O) (n : ℕ) [NeZero n]

def divided (y : M) : Q L := ⟨_,L.rational_divide (k := n) y⟩

theorem divided_mul (y : M) : n • L.divided n y = L.period y :=
  Subtype.ext (L.divide_mul (NeZero.ne n) y)

theorem eval_div (x y : M) :
    (n:ℝ) * E (L.ι x) (L.divide n y) = (L.dual x y : ℝ) := by
  rw [← L.integral x y,← functional_apply,← functional_apply,← nsmul_eq_mul,← map_nsmul,
    L.divide_mul (NeZero.ne n)]

def phasePair (x y : M) := rho O (L.period x) (L.divided n y) ^ 2

theorem phasePair_congr (x y : M) (v w : P) (e : L.dual x y = S.dual v w) :
    L.phasePair O n x y = S.phasePair O n v w := by
  have q := mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)
    ((L.eval_div n x y).trans ((congrArg Int.cast e).trans (S.eval_div n v w).symm))
  change red O (phase (L.ι x) (L.divide n y)) ^ 2 = red O (phase (S.ι v) (S.divide n w)) ^ 2
  rw [phase,phase,q]

theorem phasePair_trivial (unit : O.valuation n = 1) (x y : M)
    (e : L.phasePair O n x y = 1) : (n:ℤ) ∣ L.dual x y := by
  have a : phase (L.ι x) (L.divide n y) ^ 2 = 1 := by
    have v := val_phase O (L.rational_period x) (L.rational_divide (k := n) y)
    apply unramified_root unit (by rw [map_pow,v,one_pow])
    · rw [← pow_mul,mul_comm,pow_mul,← phase_nsmul',L.divide_mul (NeZero.ne n),sq,
        ← phase_add',phase_even]
    rw [red_pow v.le];exact e
  obtain ⟨k,hk⟩ := (L.phase_full _ _).mp a
  have b := L.eval_div n x y
  rw [hk] at b
  exact ⟨k,by exact_mod_cast b.symm⟩

theorem phasePair_dvd (unit : O.valuation n = 1) (x z y : M)
    (e : L.phasePair O n x y = L.phasePair O n z y) :
    (n:ℤ) ∣ L.dual x y - L.dual z y := by
  rw [← LinearMap.sub_apply,← map_sub]
  apply L.phasePair_trivial O n unit
  unfold phasePair at e ⊢
  rw [L.per_sub,rho_sub,← div_eq_mul_inv,div_pow,e,div_self (pow_ne_zero _ (rho_ne _ _ _))]

end BitGenusCM.Periods
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.phasePair_dvd
