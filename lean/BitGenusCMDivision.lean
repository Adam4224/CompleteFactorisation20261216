module

public import BitGenusCMRiemann

@[expose] public section

/-! Rational lifts, finite division groups and the unit norm of phases. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)

open Riemann

def rational : AddSubgroup V := (AddCommGroup.torsion L.Torus).comap L.proj

theorem rational_iff (z : V) : z ∈ L.rational ↔ ∃ n : ℕ, 0 < n ∧ n • L.proj z = 0 :=
  (AddCommGroup.mem_torsion _).trans isOfFinAddOrder_iff_nsmul_eq_zero

theorem rational_period (m : M) : L.ι m ∈ L.rational :=
  (L.rational_iff _).mpr ⟨1,by decide,by rw [L.proj_period,smul_zero]⟩

theorem rational_half {z : V} (hz : z ∈ L.rational) : half z ∈ L.rational := by
  obtain ⟨n,hn,e⟩ := (L.rational_iff _).mp hz
  refine (L.rational_iff _).mpr ⟨n*2,by omega,?_⟩
  rw [mul_smul,← map_nsmul,two_smul,twice_half,e]

def divide (n : ℕ) (m : M) := (n:ℂ)⁻¹ • L.ι m

theorem divide_mul {n : ℕ} (hn : n ≠ 0) (m : M) :
    n • L.divide n m = L.ι m := by
  rw [divide,← Nat.cast_smul_eq_nsmul ℂ,smul_inv_smul₀ (by exact_mod_cast hn : (n:ℂ) ≠ 0)]

def nth (n : ℕ) (t : Fin 4 → ZMod n) : M := ∑ i, ((t i).val:ℤ) • L.basis i

theorem mod_n {n : ℕ} [NeZero n] (m : M) :
    ∃ (t : Fin 4 → ZMod n) (b : M), m = L.nth n t + n • b := by
  let t (i : Fin 4) : ZMod n := L.basis.coord i m
  have d (i) : (n:ℤ) ∣ L.basis.coord i (m-L.nth n t) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    simp [nth,map_sum,Basis.coord_apply,Finsupp.single_apply,t]
  choose k hk using d
  refine ⟨t,∑ i, k i • L.basis i,sub_eq_iff_eq_add'.mp ?_⟩
  conv_lhs => rw [← L.basis.sum_repr (m-L.nth n t)]
  simp_rw [← Basis.coord_apply,hk,mul_smul,natCast_zsmul,Finset.smul_sum]

theorem division_finite {n : ℕ} (hn : 0 < n) :
    {x : L.Torus | n • x = 0}.Finite := by
  let : NeZero n := ⟨hn.ne'⟩
  refine (Set.finite_range (fun t => L.proj (L.divide n (L.nth n t)))).subset ?_
  intro x hx
  obtain ⟨z,rfl⟩ := L.proj_onto x
  change n • L.proj z = 0 at hx
  rw [← map_nsmul,L.proj_zero] at hx
  obtain ⟨m,hm⟩ := hx
  obtain ⟨t,b,rfl⟩ := L.mod_n (n := n) m
  have e : z = L.divide n (L.nth n t) + L.ι b := by
    apply (smul_right_injective V (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne'))
    simp only [Nat.cast_smul_eq_nsmul]
    rw [smul_add,L.divide_mul hn.ne',← hm,map_add,map_nsmul]
  exact ⟨t,by rw [e,map_add,L.proj_period,add_zero]⟩

theorem phase_nsmul (x y : V) (n : ℕ) : phase (n • x) y = phase x y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,phase_add,ih,pow_succ]

variable {L}
theorem phase_root {x y : V} (hx : x ∈ L.rational) (hy : y ∈ L.rational) :
    ∃ n : ℕ, n ≠ 0 ∧ phase x y ^ n = 1 := by
  obtain ⟨m,hm,hx⟩ := (L.rational_iff _).mp hx
  obtain ⟨n,hn,hy⟩ := (L.rational_iff _).mp hy
  rw [← map_nsmul,L.proj_zero] at hx hy
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨m*(2*n),by positivity,?_⟩
  rw [pow_mul,← phase_nsmul,← ha,phase_swap,inv_pow,← phase_nsmul,mul_smul,two_smul,
    ← hb,phase_swap,inv_inv,phase_even]

theorem val_root (O : ValuationSubring ℂ) {x : ℂ} (h : ∃ n : ℕ, n ≠ 0 ∧ x^n = 1) :
    O.valuation x = 1 := by
  obtain ⟨n,hn,e⟩ := h
  apply (pow_left_inj₀ zero_le zero_le hn).mp
  rw [← map_pow,e,map_one,one_pow]

theorem val_phase (O : ValuationSubring ℂ) {x y : V}
    (hx : x ∈ L.rational) (hy : y ∈ L.rational) : O.valuation (phase x y) = 1 :=
  val_root O (phase_root hx hy)

theorem val_period {ε : Characteristic} (f : L.Section ε) (O : ValuationSubring ℂ)
    {z : V} (hz : z ∈ L.rational) (b : M) :
    O.valuation (f.unitary (z+L.ι b)) = O.valuation (f.unitary z) := by
  rw [f.unitary_period,map_mul,map_mul,val_phase O (L.rational_period b) hz,
    val_root O (show ∃ n : ℕ, n ≠ 0 ∧ L.χ ε b ^ n = 1 from
      ⟨2,by decide,by rw [sq,L.χ_sq]⟩),one_mul,one_mul]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.val_period
