module

public import BitGenusCMEvaluation
public import BitGenusThetaExchange

@[expose] public section

/-! The period multiplier of a first difference is the alternating phase.
Symmetry of mixed differences recovers its square on the division groups. -/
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
open Theta
variable {H : Type} [AddCommGroup H]
variable {J} (v : H →+ Q (surface D J)) (t : Q (surface D J))

theorem variation_period (h k x : H) {i} (p : v k = (surface D J).period i) :
    variation (sampleTheta D J v t) h (x+k) =
      rho D.place.V (v k) (v h) * variation (sampleTheta D J v t) h x := by
  let N := sectionData D J
  let L := surface D J
  let c := red D.place.V (L.χ N.char i)
  have nc : c ≠ 0 := red_ne (val_root _ ⟨2,by decide,by rw [sq,L.χ_sq]⟩)
  let a := v x+t
  let u := v h
  have e (z) : N.valQ (z+v k) = c*rho D.place.V (v k) z*N.valQ z := by
    rw [p];exact N.valQ_period (frame D J) z i
  simp only [variation,sampleTheta,map_add]
  rw [show v x+v k+v h+t = a+u+v k by unfold a u;abel,
      show v x+v k+t = a+v k by unfold a;abel,
      show v x+v h+t = a+u by unfold a u;abel]
  change N.valQ (a+u+v k) / N.valQ (a+v k) = rho D.place.V (v k) u * (N.valQ (a+u)/N.valQ a)
  rw [e,e,rho_add',← mul_assoc, mul_assoc (c*_),mul_div_mul_left _ _
    (mul_ne_zero nc (rho_ne _ _ _)),mul_div_assoc]

variable {D} {I : Pairs p a b} {G : Type} [AddCommGroup G] {T : Theta G} {q : H →+ G}
variable {W : Submodule (κ D.place.V) (T.S → κ D.place.V)}
variable {v : H →+ Q (surface D J)} {t : Q (surface D J)}
variable {u : H →+ Q (surface D I)} {s : Q (surface D I)}

theorem mixed_period (h k x : H) {i j} (a : v k = (surface D J).period j)
    (b : u k = (surface D I).period i)
    (ne : variation (variation (sampleTheta D I u s / sampleTheta D J v t) h) k x ≠ 0) :
    variation (variation (sampleTheta D I u s / sampleTheta D J v t) h) k x =
      rho D.place.V (u k) (u h) / rho D.place.V (v k) (v h) := by
  let f := sampleTheta D J v t
  let g := sampleTheta D I u s
  have e (x : H) : variation (g/f) h x = variation g h x / variation f h x := by
    simp only [variation,Pi.div_apply];rw [div_div_div_comm]
  change variation (variation (g/f) h) k x ≠ 0 at ne
  have nz : variation (g/f) h x ≠ 0 := by
    intro z
    rw [variation,z,div_zero] at ne
    contradiction
  rw [e] at nz
  change variation (variation (g/f) h) k x = _
  rw [variation,e,e]
  unfold g f at *
  rw [variation_period D u s h k x b,variation_period D v t h k x a,
    mul_div_mul_comm,mul_div_cancel_right₀ _ nz]

theorem phase_exchange (sys : T.System W) (sur : Function.Surjective q) (rich : T.Rich)
    (j : T.Evaluation q W (sampleTheta D J v t))
    (i : T.Evaluation q W (sampleTheta D I u s))
    (h k : H) {n : ℕ} (hn : 0 < n)
    (ph : ∃ a, v (n • h) = (surface D J).period a)
    (pk : ∃ a, v (n • k) = (surface D J).period a)
    (rh : ∃ a, u (n • h) = (surface D I).period a)
    (rk : ∃ a, u (n • k) = (surface D I).period a) :
    rho D.place.V (u (n • h)) (u k) ^ 2 = rho D.place.V (v (n • h)) (v k) ^ 2 := by
  obtain ⟨x,eq,ne⟩ := j.exchange i sys sur rich h k hn
  have z := (mixed_period h _ x pk.choose_spec rk.choose_spec ne).symm.trans
    (eq.trans (mixed_period k _ x ph.choose_spec rh.choose_spec (eq.symm.trans_ne ne)))
  simp only [map_nsmul,rho_smul] at z ⊢
  rw [rho_swap _ (u h) (u k),rho_swap _ (v h) (v k),inv_pow,inv_pow,inv_div_inv,
    div_eq_div_iff (pow_ne_zero _ (rho_ne _ _ _)) (pow_ne_zero _ (rho_ne _ _ _))] at z
  rw [sq,sq];exact z.symm

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.phase_exchange
