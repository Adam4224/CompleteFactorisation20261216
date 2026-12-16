module

public import BitGenusCMSizeDetection

@[expose] public section

/-! A uniform size estimate under any fixed integral similitude.
The exponent need not be sharp. Its independence of the point is essential. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {p k n : ℕ} {O : ValuationSubring ℂ}

namespace Similitude
variable (S : L.Similitude p)

variable (N : L.Normalized O) (h₂ : O.valuation 2 = 1)
include h₂

theorem center_bound {u w : V} (hu : u ∈ L.rational) (hw : w ∈ L.rational)
    (vw : N.mag w = 1) [NeZero k] (hk : Even k)
    (vk : O.valuation k = 1) (e : 2*p+2*n = k^2) :
    N.mag u ^ (2 * 4^k) ≤ N.size ((2:ℕ) • S.B u + (2*n) • w) := by
  let x := (2:ℕ) • S.B u + (2*n) • w
  let F := S.combine k (2*n) (τ u N.f.unitary) (τ w N.f.unitary)
  have rx : x ∈ L.rational := L.rational.add_mem
    (L.rational.nsmul_mem (linear_rat _ S.adjoint_period hu) _) (L.rational.nsmul_mem hw _)
  have hf : L.Bounded O N.f.unitary := fun _ h => N.integral h₂ h
  have hF : L.Bounded O F := S.combine_bounded (hf.translate hu) (hf.translate hw)
  have hol : Hol F := S.hol_combine e ((section_Hol _).translate _) ((section_Hol _).translate _)
  have v : O.valuation (τ (-divV k x) F (divV k x)) = N.mag u ^ 2 := by
    rw [translate_val (L.rational.neg_mem (divV_rat (k := k) rx)) (divV_rat (k := k) rx),add_neg_cancel]
    unfold Normalized.mag at vw ⊢
    simp [F,combine,divV,τ,vw]
  have g := N.size_fixed h₂ hk vk (hol.translate _) (S.center_fixed e N.f u w)
    (hF.translate (L.rational.neg_mem (divV_rat (k := k) rx))) (divV_rat (k := k) rx) k (Nat.lt_two_pow_self.le)
  rwa [mul_divV,v,← pow_mul] at g


theorem growth : ∃ C : ℕ, 0 < C ∧ ∀ x ∈ L.rational, N.size x ^ C ≤ N.size (S.B x) := by
  obtain ⟨k,n,hk,ev,vk,e⟩ := padding p h₂
  let : NeZero k := ⟨hk⟩
  refine ⟨2 * 4^k,by positivity,fun x hx => ?_⟩
  obtain ⟨a,ha⟩ := N.mag_unit
  obtain ⟨y,b,hy,eq,le⟩ := N.halve h₂ hx
  obtain ⟨m,hm⟩ := N.attain y
  have h := S.center_bound N h₂ (L.rational.add_mem hy (L.rational_half (L.rational_period m)))
    (L.rational_half (L.rational_period a)) ha ev vk e
  have small : N.size x ≤ N.mag (y + half (L.ι m)) := le.trans
    ((pow_le_of_le_one zero_le (N.size_le h₂ hy) (by decide : (4:ℕ) ≠ 0)).trans hm.le)
  refine (pow_le_pow_left₀ zero_le small _).trans (h.trans ?_)
  obtain ⟨d,hd⟩ := S.adjoint_period b
  obtain ⟨c,hc⟩ := S.adjoint_period m
  have s : (2:ℕ) • S.B (y+half (L.ι m)) + (2*n) • half (L.ι a) =
      S.B x + half (L.ι d) + L.ι (c+n • a) := by
    rw [← map_nsmul,smul_add,two_smul ℕ y,eq,two_smul ℕ (half _),twice_half,
      map_add,map_add,hc,half,map_smul,hd,mul_comm 2 n,mul_smul,two_smul,twice_half,
      map_add,map_nsmul,add_assoc (S.B x + _)]
    rfl
  have r := linear_rat _ S.adjoint_period hx
  rw [s,N.size_eq (L.rational.add_mem (L.rational.add_mem r (L.rational_half (L.rational_period d)))
      (L.rational_period (c+n • a)))
    (show L.proj (S.B x + half (L.ι d) + L.ι (c+n • a)) = L.proj (S.B x + half (L.ι d))
      by rw [map_add,proj_period,add_zero]),N.size_shift r]

end Similitude
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.growth
