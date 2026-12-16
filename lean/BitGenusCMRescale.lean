module

public import BitGenusCMLevel

@[expose] public section

/-! Rescaling, balanced translation and the relation between pure square
levels and principal sections on the enlarged period lattice. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

theorem weight_nsmul (z : V) (k : ℕ) : weight (k • z) = weight z ^ (k^2) := by
  rw [weight,weight,← Complex.exp_nat_mul,← Nat.cast_smul_eq_nsmul ℂ,
    inner_smul_left,inner_smul_right,map_natCast,Nat.cast_pow]
  congr 1
  ring

theorem weight_divV (z : V) (k : ℕ) [NeZero k] : weight (divV k z) ^ (k^2) = weight z := by
  rw [← weight_nsmul,mul_divV]

theorem diff_ns (k : ℕ) : Differentiable ℂ (fun z : V => k • z) := by
  simp_rw [← Nat.cast_smul_eq_nsmul ℂ]
  exact (differentiable_id (𝕜 := ℂ) (E := V)).const_smul (k:ℂ)

theorem diff_div (k : ℕ) : Differentiable ℂ (divV k) :=
  (differentiable_id (𝕜 := ℂ) (E := V)).const_smul ((k:ℂ)⁻¹)

theorem Degree.rescale (h : Degree n F) (k : ℕ) : Degree (k^2*n) (fun z => F (k • z)) := by
  rw [Degree,show weighted (k^2*n) (fun z => F (k • z)) = fun z => weighted n F (k • z) by
    funext z; rw [weighted,weighted,weight_nsmul,pow_mul]]
  exact Entire.comp h (diff_ns k)

theorem Degree.divide [NeZero k] (h : Degree (k^2) F) : Hol (fun z => F (divV k z)) := by
  have e := Entire.comp h (diff_div k)
  simp only [weighted,weight_divV] at e
  exact ⟨e.continuous,e.line⟩

theorem Law.enlarged [NeZero k] (h : L.Law (k^2) F) :
    L.Fixed k (fun z => F (divV k z)) := by
  intro a
  funext z
  have eq : phase (L.ι a) (divV k z) ^ (k^2) = phase (k • L.ι a) z := by
    rw [sq,pow_mul,← phase_nsmul',mul_divV,phase_nsmul]
  rw [τ,divV_add,divV_mul,h,eq,phase_neg',inv_mul_cancel_left₀ (phase_ne _ _)]

theorem Level.balance (h : L.Level O n F) (g : L.Level O n G)
    {a : V} (ha : a ∈ L.rational) :
    L.Level O (n+n) (fun z => shift n a F z * shift n (-a) G z) := by
  refine ⟨(h.hol.shifted _).mul (g.hol.shifted _),fun m z => ?_,fun z hz => ?_⟩
  · rw [h.law.shifted,g.law.shifted,phase_neg',inv_pow,pow_add]
    field_simp [phase_ne]
  · rw [map_mul]
    refine (mul_le_mul_of_nonneg_right (h.bound.shifted ha n z hz) zero_le).trans ?_
    rw [one_mul]
    exact g.bound.shifted (L.rational.neg_mem ha) n z hz

def IsDivisionPoint (L : Periods M) (n : ℕ) (a : V) := ∃ m, n • a = L.ι m

theorem Level.translate (h : L.Level O n F) {a : V} (ha : a ∈ L.rational)
    (hd : L.IsDivisionPoint n a) : L.Level O n (shift n a F) := by
  obtain ⟨m,hm⟩ := hd
  refine ⟨h.hol.shifted a,fun b z => ?_,h.bound.shifted ha _⟩
  rw [h.law.shifted,pow_mul',← phase_nsmul',hm,sq,← phase_add',phase_even,one_mul]

theorem degree_one (f : L.Section ε) : Degree 1 f.unitary := by
  rw [Degree,show weighted 1 f.unitary = f.val by
    funext z; rw [weighted,pow_one,mul_comm,f.unweight]]
  exact ⟨f.continuous,f.lines⟩

theorem square_basis_level (N : L.Normalized O) (h₂ : O.valuation 2 = 1) [NeZero k]
    (hk : Even k) (a : M) :
    L.Level O (k^2) (fun z => τ (L.divide k a) N.f.unitary (k • z)) := by
  let y := L.divide k a
  have hy : y ∈ L.rational := L.rational_divide a
  have h : Degree 1 (τ y N.f.unitary) := by
    rw [show τ y N.f.unitary = shift 1 y N.f.unitary by funext z; rw [τ,shift,pow_one]]
    exact (degree_one N.f).shifted y
  have bd : L.Bounded O N.f.unitary := fun _ r => N.integral h₂ r
  refine ⟨by simpa only [mul_one] using h.rescale k,fun m z => ?_,
    fun _ hz => bd.translate hy _ (L.rational.nsmul_mem hz k)⟩
  have e := Similitude.τ_shift N.f (k • m) y (k • z)
  rw [map_nsmul,phase_nsmul,← phase_nsmul',show k • y = L.ι a from L.divide_mul (NeZero.ne k) a,
    sq,← phase_add',phase_even,one_mul] at e
  have sign : L.χ N.char (k • m) = 1 := by
    simpa only [zero_add,L.χ_zero] using L.χ_even hk N.char 0 m
  rw [sign,one_mul,τ,phase_neg'] at e
  replace e := congrArg (phase (k • L.ι m) (k • z) * ·) e
  rw [mul_inv_cancel_left₀ (phase_ne _ _),phase_nsmul,phase_nsmul',← pow_mul,← sq] at e
  rw [smul_add]
  exact e

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.square_basis_level
