module

public import BitGenusCMRadius

@[expose] public section

/-! Lifting a quarter-period through a similitude of odd norm. -/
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

open Precision
variable {μ : O.ValueGroup} {z : Q L} {P : V → ℂ}


namespace Similitude
variable {p : ℕ} (S : L.Similitude p)

theorem lifts {y : V} (odd : Odd p) (dual : ∀ x, S.A (S.B x) = (p:ℂ) • x)
    (m : M) (e : (4:ℕ) • y = L.ι m) :
    ∃ (x : V) (b c : M), (4:ℕ) • x = L.ι b ∧ S.A x = y + L.ι c := by
  obtain ⟨b,hb⟩ := S.adjoint_period m
  have sqp : ∃ d : ℕ, p*p = 1 + d*4 := by
    obtain ⟨a,ha⟩ := odd
    exact ⟨a*a+a,by rw [ha]; ring⟩
  obtain ⟨d,hd⟩ := sqp
  refine ⟨p • S.B y,p • b,d • m,?_,?_⟩
  · rw [smul_comm,← map_nsmul,e,hb,map_nsmul]
  · rw [map_nsmul,dual,Nat.cast_smul_eq_nsmul,← mul_smul,hd,add_smul,one_smul,
      mul_smul,e,map_nsmul]

theorem offset_scalar {a : V} (ha : a ∈ L.rational) (c : M) :
    ∃ d : ℂ, O.valuation d = 1 ∧ ∀ x,
      τ a N.f.unitary x = d * τ (a+L.ι c) N.f.unitary x := by
  have u : O.valuation (L.χ N.char c) = 1 :=
    val_root O ⟨2,by decide,by rw [sq,L.χ_sq]⟩
  refine ⟨L.χ N.char c * phase a (L.ι c),by rw [map_mul,u,val_phase O ha (L.rational_period c),
    one_mul],fun x => ?_⟩
  rw [mul_assoc,← τ_mul]
  conv_rhs => arg 2; rw [τ,τ_unitary]
  rw [show phase a (-x) * (L.χ N.char c * N.f.unitary (x+a)) =
    L.χ N.char c * τ a N.f.unitary x by rw [τ]; ring,← mul_assoc,L.χ_sq,one_mul]

theorem grade_wave (T : N.Frame) {a : V} {m : M} (e : (4:ℕ) • a = L.ι m) :
    L.Level O 16 (fun z => τ a N.f.unitary (4 • z)) := by
  have eq : a = L.divide 4 m := by
    rw [divide,← e,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (by norm_num : ((4:ℕ):ℂ) ≠ 0)]
  rw [eq]
  exact square_basis_level N T.two (by decide : Even 4) m
end Similitude

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.grade_wave
