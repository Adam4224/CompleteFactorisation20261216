module

public import BitGenusCMPacket

@[expose] public section

/-! Deck characters stay distinct in characteristic p, by injectivity of Frobenius and prime-to-p reduction of roots of unity. -/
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


theorem unramified_root (uk : O.valuation k = 1) {a : ℂ} (u : O.valuation a = 1)
    (e : a^k = 1) (r : red O a = 1) : a = 1 := by
  have h := geom_sum_mul a k
  rw [e,sub_self] at h
  refine sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ?_)
  intro z
  have l := red_sum (O := O) (f := fun i => a^i) (Finset.range k) (fun i => by rw [map_pow,u,one_pow])
  rw [z,red_zero] at l
  simp only [red_pow u.le,r,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at l
  exact red_ne uk ((red_nat O k).trans l.symm)

variable {p : ℕ} [Fact p.Prime] [CharP (κ O) p] [NeZero k]

theorem angle_injective (uk : O.valuation k = 1) {i j : Digits k}
    (e : ∀ m, red O (L.angle p k m i) = red O (L.angle p k m j)) : i = j := by
  let y := L.divide k (L.nth k i) - L.divide k (L.nth k j)
  have ky : k • y = L.ι (L.nth k i - L.nth k j) := by
    unfold y
    rw [smul_sub,L.divide_mul (NeZero.ne k),L.divide_mul (NeZero.ne k),map_sub]
  have hy := L.rational.sub_mem (L.rational_divide (k := k) (L.nth k i))
    (L.rational_divide (k := k) (L.nth k j))
  have h (m : M) : phase (L.ι m) y ^ 2 = 1 := by
    have v := val_phase O (L.rational_period m) hy
    have u : O.valuation (phase (L.ι m) y ^ 2) = 1 := by rw [map_pow]; exact (congrArg (· ^ 2) v).trans (one_pow _)
    apply unramified_root uk u
    · rw [← pow_mul,mul_comm,pow_mul,← phase_nsmul',ky,sq,← phase_add',phase_even]
    apply frobenius_inj (κ O) p
    rw [map_one,frobenius_def,← red_pow u.le,← pow_mul]
    have b := e m
    have a (t : Digits k) : O.valuation (L.angle p k m t) = 1 := by
      rw [angle,map_pow,val_phase O (L.rational_period m) (L.rational_divide _),one_pow]
    apply mul_right_cancel₀ (red_ne (a j))
    rw [one_mul]
    have g : O.valuation (phase (L.ι m) y ^ (2*p)) ≤ 1 := by rw [pow_mul,map_pow,u,one_pow]
    rw [← red_mul g (a j).le,← b]
    congr 1
    unfold angle y
    rw [sub_eq_add_neg,phase_add',phase_neg',← mul_pow,inv_mul_cancel_right₀ (phase_ne _ _)]
  obtain ⟨b,hb⟩ := (L.self_dual y).mpr fun m => (L.phase_full y m).mp (h m)
  have u : L.nth k i - L.nth k j = k • b := L.injective (by rw [map_nsmul,hb,ky])
  rw [← sub_eq_zero,← L.digit_nth i,← L.digit_nth j,← map_sub,u,map_nsmul]
  funext a
  simp [Pi.smul_apply,nsmul_eq_mul]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.angle_injective
