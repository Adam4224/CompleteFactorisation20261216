module

public import BitGenusCMLipschitz

@[expose] public section

/-! Zero displacement in the level-sixteen metric forces an actual period, including at wild torsion. -/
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


namespace Vicinity

theorem exact_shift (h : Vicinity N P z 0) (y : Q L) {i : M} (ey : (2*k) • y = L.period i) :
    shift 1 y.val N.f.unitary ((2*k) • z.val) =
      P z.val ^ (2*k*k) * N.f.unitary y.val := by
  obtain ⟨g,a,add,per,s,r⟩ := h.iterated
  have sm (n : ℕ) : g (n • y) = g y ^ n := by
    induction n with
    | zero => simpa using per 0
    | succ n ih => rw [succ_nsmul,add,ih,pow_succ]
  have u := r (2*k) y
  rw [← sm,ey,per,mul_one,show (2*k)^2 = 2*(2*k*k) by ring,pow_mul,s,
    ← power 0 h.unit.le,← Precision.mul 0 (pow_bound h.unit.le _) (N.integral h.frame.two y.property)] at u
  have b : L.Bounded O N.f.unitary := fun _ hx => N.integral h.frame.two hx
  have v := (Precision.eq 0 (b.shifted y.property 1 _ (L.rational.nsmul_mem z.property (2*k)))
    (val_mul (pow_bound h.unit.le _) (b _ y.property))).mp u
  exact sub_eq_zero.mp ((O.valuation.zero_iff).mp (le_antisymm v zero_le))

theorem exact_phase (h : Vicinity N P z 0) (y : Q L) {i m : M}
    (ey : (2*k) • y = L.period i) (ez : (2*k) • z = L.period m)
    (u : N.f.unitary y.val ≠ 0) :
    L.χ N.char m * phase (L.ι m) y.val ^ 2 = P z.val ^ (2*k*k) := by
  have a := h.exact_shift y ey
  rw [shift,show (2*k) • z.val = L.ι m from congrArg Subtype.val ez,
    pow_one,phase_neg',phase_swap (L.ι m),inv_inv,add_comm,N.f.unitary_period] at a
  apply mul_right_cancel₀ u
  linear_combination a

theorem zero_radius (h : Vicinity N P z 0) : L.proj z.val = 0 := by
  obtain ⟨r,b,pos,eq⟩ := times_rat z
  let m := b+b
  have e : (2*r) • z = L.period m := by rw [mul_smul,eq,two_smul,← per_add]
  have ev (a : M) : (2*r) • L.hpoint a = L.period (r • a) := by
    rw [mul_comm,mul_smul,two_smul,hp_twice]
    exact Subtype.ext (map_nsmul _ _ _).symm
  have angle (a : M) : phase (L.ι m) (L.hpoint a).val ^ 2 = 1 := by
    rw [sq,← phase_add',show (L.hpoint a).val + (L.hpoint a).val = L.ι a from twice_half _]
    unfold m
    rw [map_add,phase_add,← phase_add',phase_even]
  obtain ⟨t,ht⟩ := N.mag_unit
  have v := h.exact_phase (L.hpoint t) (ev t) e (N.u_ne ht)
  rw [angle,mul_one] at v
  rw [L.proj_zero]
  apply (L.self_dual _).mpr
  intro i
  obtain ⟨x,hx⟩ := divisible (L.period i) (show 0 < 2*r by omega)
  obtain ⟨a,ha⟩ := N.attain x.val
  have u := ha.symm.trans ((N.size_one h.frame.two x.property).mpr (h.frame.good _ x.property))
  have d := h.exact_phase (x + L.hpoint a)
    (show (2*r) • (x+L.hpoint a) = L.period (i + r • a) by rw [smul_add,hx,ev,per_add])
    e (N.u_ne u)
  rw [show (x + L.hpoint a).val = x.val + (L.hpoint a).val from rfl,
    phase_add',mul_pow,angle,mul_one,← v] at d
  have p := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (L.χ_sq N.char m))
    (d.trans (mul_one _).symm)
  apply (L.phase_full _ _).mp
  rw [← show (2*r) • z.val = L.ι m from congrArg Subtype.val e,phase_nsmul,
    ← phase_nsmul',show (2*r) • x.val = L.ι i from congrArg Subtype.val hx] at p
  rw [phase_swap,inv_pow,p,inv_one]
end Vicinity

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Vicinity.zero_radius
