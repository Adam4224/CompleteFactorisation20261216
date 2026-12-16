module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

@[expose] public section

/-! The Weierstrass cubic has no repeated root. A repeated root would make
the reciprocal of the translated ℘ entire and periodic, but the reciprocal
has a zero of order two at every lattice point. -/
noncomputable section
namespace BitCMSmooth
open PeriodPair Filter
open scoped Topology Classical
set_option maxHeartbeats 1000000

private theorem locally_zero (L : PeriodPair) (r : ℂ)
    (hr : 4*r^3 - L.g₂*r - L.g₃ = 0) (rep : 12*r^2 - L.g₂ = 0)
    (z : ℂ) (hz : z ∉ L.lattice) (eq : ℘[L] z = r) :
    ∀ᶠ w in 𝓝 z, ℘[L] w - r = 0 := by
  let f := fun w => ℘[L] w - r
  let h := fun w => 4 * (℘[L] w + 2*r)
  have a := L.analyticOnNhd_weierstrassP _ hz
  have af : AnalyticAt ℂ f z := by unfold f; fun_prop
  have ah : AnalyticAt ℂ h z := by unfold h; fun_prop
  have d := a.analyticOrderAt_deriv_add_one
  rw [L.deriv_weierstrassP, eq] at d
  have factor : ℘'[L] ^ 2 =ᶠ[𝓝 z] f ^ 2 * h := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    simp only [Pi.pow_apply, Pi.mul_apply, f, h, L.derivWeierstrassP_sq w hw]
    linear_combination hr + (℘[L] w - r) * rep
  have q := analyticOrderAt_congr factor
  rw [analyticOrderAt_pow (L.analyticOnNhd_derivWeierstrassP _ hz),
    analyticOrderAt_mul (af.pow 2) ah, analyticOrderAt_pow af] at q
  have le : 2 • analyticOrderAt f z ≤ 2 • analyticOrderAt ℘'[L] z :=
    q.symm ▸ le_self_add
  change analyticOrderAt ℘'[L] z + 1 = analyticOrderAt f z at d
  apply analyticOrderAt_eq_top.mp
  change analyticOrderAt f z = ⊤
  rw [← d] at le ⊢
  generalize analyticOrderAt ℘'[L] z = n at le ⊢
  by_cases hn : n = ⊤
  · simp [hn]
  lift n to ℕ using hn
  simp only [two_nsmul] at le
  have bad : n + 1 + (n + 1) ≤ n + n := by exact_mod_cast le
  omega

private def recip (L : PeriodPair) (r z : ℂ) : ℂ :=
  if z ∈ L.lattice then 0 else (℘[L] z - r)⁻¹

private theorem recip_order (L : PeriodPair) (r z : ℂ) (hz : z ∈ L.lattice) :
    meromorphicOrderAt (recip L r) z = 2 := by
  have eq : recip L r =ᶠ[𝓝[≠] z] (℘[L] + (fun _ => -r))⁻¹ := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
      self_mem_nhdsWithin] with w hw ne
    have hm : w ∉ L.lattice := fun h => hw ⟨h, ne⟩
    simp [recip, hm, sub_eq_add_neg]
  have lt : meromorphicOrderAt ℘[L] z < meromorphicOrderAt (fun _ : ℂ => -r) z := by
    rw [L.order_weierstrassP z hz, meromorphicOrderAt_const]
    have neg : -(2 : WithTop ℤ) < 0 := by
      simpa using (WithTop.coe_lt_coe.mpr (show (-2 : ℤ) < 0 by decide))
    split
    · exact neg.trans_le le_top
    · exact neg
  rw [meromorphicOrderAt_congr eq, meromorphicOrderAt_inv,
    meromorphicOrderAt_add_eq_left_of_lt (by fun_prop) lt, L.order_weierstrassP z hz, neg_neg]

private theorem nonconstant_fiber (L : PeriodPair) (r : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = r ∧ ¬ (∀ᶠ w in 𝓝 z, ℘[L] w - r = 0) := by
  by_contra no
  have locally (z : ℂ) (hz : z ∉ L.lattice) (root : ℘[L] z = r) :
      ∀ᶠ w in 𝓝 z, ℘[L] w - r = 0 := by
    by_contra bad
    exact no ⟨z,hz,root,bad⟩
  have hol : Differentiable ℂ (recip L r) := by
    intro z
    by_cases hz : z ∈ L.lattice
    · exact (AnalyticAt.of_meromorphicOrderAt_pos
        (by rw [recip_order L r z hz]; norm_num : 0 < meromorphicOrderAt (recip L r) z)
        (by simp [recip, hz])).differentiableAt
    have eq : recip L r =ᶠ[𝓝 z] (fun w => (℘[L] w - r)⁻¹) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      simp [recip, show w ∉ L.lattice from hw]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ eq
    by_cases root : ℘[L] z = r
    · apply (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [locally z hz root] with w hw
      simp [hw]
    exact ((L.analyticOnNhd_weierstrassP _ hz).differentiableAt.sub_const r).inv
      (sub_ne_zero.mpr root)
  have periodic (z w : ℂ) (hw : w ∈ L.lattice) : recip L r (z+w) = recip L r z := by
    lift w to L.lattice using hw
    simp only [recip, L.weierstrassP_add_coe]
    have mem : z + w.val ∈ L.lattice ↔ z ∈ L.lattice :=
      L.lattice.toAddSubgroup.add_mem_cancel_right w.property
    rw [mem]
  have b := (IsZLattice.isCompact_range_of_periodic L.lattice _ hol.continuous periodic).isBounded
  have zero : recip L r = fun _ => 0 := by
    funext z
    exact (hol.apply_eq_apply_of_bounded b z 0).trans (by simp [recip])
  have bad := recip_order L r 0 (zero_mem _)
  rw [zero, meromorphicOrderAt_const] at bad
  norm_num at bad

theorem onto (L : PeriodPair) (r : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = r := by
  obtain ⟨z,hz,eq,_⟩ := nonconstant_fiber L r
  exact ⟨z,hz,eq⟩

theorem simple (L : PeriodPair) (r : ℂ) (hr : 4*r^3 - L.g₂*r - L.g₃ = 0) :
    12*r^2 - L.g₂ ≠ 0 := by
  intro rep
  obtain ⟨z,hz,eq,notlocal⟩ := nonconstant_fiber L r
  exact notlocal (locally_zero L r hr rep z hz eq)

end BitCMSmooth

set_option linter.hashCommand false in
#print axioms BitCMSmooth.onto

set_option linter.hashCommand false in
#print axioms BitCMSmooth.simple
