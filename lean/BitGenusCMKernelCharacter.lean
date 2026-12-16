module

public import BitGenusCMPeriodLaw

@[expose] public section

/-! The multiplier of a projective kernel element is forced by divisibility and quasiperiodicity. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

namespace Normalized
variable (N : L.Normalized O)


theorem times_rat (x : Q L) : ∃ (n : ℕ) (m : M), 0 < n ∧ n • x = L.period m := by
  obtain ⟨n,hn,e⟩ := (L.rational_iff _).mp x.property
  rw [← map_nsmul,L.proj_zero] at e
  obtain ⟨m,hm⟩ := e
  exact ⟨n,m,hn,Subtype.ext hm.symm⟩

theorem divisible (x : Q L) {n : ℕ} (hn : 0 < n) : ∃ y : Q L, n • y = x := by
  let := NeZero.mk hn.ne'
  exact ⟨⟨divV n x.val,divV_rat x.property⟩,Subtype.ext (mul_divV _)⟩

theorem rho_smul (O : ValuationSubring ℂ) (x y : Q L) (n : ℕ) :
    rho O (n • x) y = rho O x y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,rho_add,ih,pow_succ]

variable {N}
namespace Frame
variable (T : N.Frame)

theorem kernel_character {z : Q L} (hz : T.uniformize z = 0) :
    ∃ a : κ O, a ≠ 0 ∧ ∀ x, N.coord (x+z) = (a*rho O z x ^ 4) • N.coord x := by
  obtain ⟨a,ha₀,h₁,h₂,h₃,h₄⟩ := T.multiplier hz
  let c := ha₀
  have add (x y) : c (x+y) = c x * c y := h₃ _ _
  have u (x) : c x ≠ 0 := h₂ x
  change ∀ x, N.coord (x+z) = (a*c x) • N.coord x at h₄
  have g : c 0 = 1 := mul_left_cancel₀ (u 0) ((add 0 0).symm.trans (by rw [zero_add,mul_one]))
  have step (n : ℕ) : ∃ b : κ O, ∀ x,
      N.coord (x+n • z) = (b * c x ^ n) • N.coord x := by
    induction n with
    | zero => exact ⟨1,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨a*c (n • z)*b,fun x => ?_⟩
      rw [succ_nsmul,← add_assoc,h₄,hb,smul_smul,add,pow_succ]
      congr 1
      ring
  obtain ⟨n,m,hn,e⟩ := times_rat z
  obtain ⟨b,hb⟩ := step n
  have h (x : Q L) : b * c x ^ n = rho O (L.period m) x ^ 4 := by
    have eq := hb x
    rw [e,N.coord_period T] at eq
    exact smul_left_injective _ (N.coord_ne T x) eq.symm
  have b₁ := h 0
  rw [g,rho_zero',one_pow,one_pow,mul_one] at b₁
  refine ⟨a,h₁,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := divisible x hn
  have sm (k : ℕ) : c (k • y) = c y ^ k := by
    induction k with
    | zero => simp [g]
    | succ k ih => rw [succ_nsmul,add,ih,pow_succ]
  have d := h y
  rw [b₁,one_mul,← e,rho_smul] at d
  rw [h₄,sm,d,rho_swap O (n • y) z,rho_smul,← inv_pow,← rho_swap]
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.kernel_character
