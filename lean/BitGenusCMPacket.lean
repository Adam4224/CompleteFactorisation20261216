module

public import BitGenusCMDeck

@[expose] public section

/-! Rescaling the translated sections gives ordinary even levels. The intermediate translations act by characters. -/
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


def packet (L : Periods M) (p k : ℕ) [NeZero k] (t : Digits k) (F : V → ℂ) (z : V) :=
  shift p (L.divide k (L.nth k t)) F (k • z)

variable {p : ℕ} {c : M → ℂ} [NeZero k]
namespace Sector
variable (h : Sector N p c F)
include h

theorem packet_flat (T : N.Frame) (hp : O.valuation p < 1) (hk : Even k)
    (uk : O.valuation k = 1) (t : Digits k) :
    N.Flat (k^2*p) (L.image O (L.packet p k t F)) := by
  let b := L.nth k t
  let a := L.divide k b
  have ha : a ∈ L.rational := L.rational_divide _
  have e : k • a = L.ι b := L.divide_mul (NeZero.ne k) _
  have tor : k • L.proj a = 0 := by rw [← map_nsmul,e,proj_period]
  have hol := h.hol.shifted a
  have bd := h.bound.shifted ha p
  have flat := flat_scale hol bd (h.flat_translate T hp ha tor uk) T hp k
  have en : Even (k^2*p) := by rw [sq]; exact (hk.mul_right _).mul_right _
  have lev : L.Level O (k^2*p) (L.packet p k t F) := by
    refine ⟨hol.rescale k,fun m z => ?_,fun _ hx => bd _ (L.rational.nsmul_mem hx k)⟩
    have u : c (k • m) = 1 := by
      obtain ⟨r,hr⟩ := hk
      rw [hr,add_smul,h.even]
    have r := h.translated a (k • m) (k • z)
    rw [u,one_mul,map_nsmul,phase_nsmul,← phase_nsmul',e,pow_mul,sq,← phase_add',phase_even,
      one_pow,one_mul,phase_nsmul,phase_nsmul',← pow_mul,← pow_mul,← mul_assoc,← sq] at r
    unfold packet
    rw [smul_add]
    exact r
  exact ⟨⟨en,_,lev,rfl⟩,fun U => U.horizontal en lev flat⟩

theorem deck_eq (t : Digits k) (m : M) (z : V) :
    L.packet p k t F (z+L.divide k m) =
      phase (L.ι m) (L.divide k (L.nth k t)) ^ (2*p) *
        (c m * phase (L.ι m) (k • z) ^ p * L.packet p k t F z) := by
  rw [packet,smul_add,L.divide_mul (NeZero.ne k),h.translated]; rfl
end Sector

def deck (L : Periods M) (O : ValuationSubring ℂ) (p k : ℕ) [NeZero k] (c : M → ℂ)
    (m : M) : Module.End (κ O) (Fn L O) where
  toFun f x := (red O (c m * phase (L.ι m) (k • x.val)^p))⁻¹ *
    f ⟨x.val + L.divide k m,L.rational.add_mem x.property (L.rational_divide _)⟩
  map_add' f g := by funext x; simp only [Pi.add_apply,mul_add]
  map_smul' a f := by funext x; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

def angle (L : Periods M) (p k : ℕ) [NeZero k] (m : M) (t : Digits k) :=
  phase (L.ι m) (L.divide k (L.nth k t)) ^ (2*p)

theorem Sector.eigen (h : Sector N p c F) (t : Digits k) (m : M) :
    L.deck O p k c m (L.image O (L.packet p k t F)) =
      red O (L.angle p k m t) • L.image O (L.packet p k t F) := by
  funext x
  have hx := L.rational.nsmul_mem x.property k
  have hy : L.divide k (L.nth k t) ∈ L.rational := L.rational_divide _
  have a : O.valuation (L.angle p k m t) ≤ 1 := by
    rw [angle,map_pow,val_phase O (L.rational_period _) hy,one_pow]
  have u : O.valuation (c m * phase (L.ι m) (k • x.val)^p) = 1 := by
    rw [map_mul,h.unit,map_pow,val_phase O (L.rational_period _) hx,one_pow,one_mul]
  have b : O.valuation (L.packet p k t F x.val) ≤ 1 := h.bound.shifted hy p _ hx
  simp only [deck,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,image]
  unfold angle at a ⊢
  rw [h.deck_eq,red_mul a (val_mul u.le b),red_mul u.le b,mul_left_comm,
    inv_mul_cancel_left₀ (red_ne u)]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Sector.eigen
