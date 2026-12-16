module

public import BitCMSecant
public import BitCMSmooth

@[expose] public section

/-! Translation by a half-period and the three nontrivial half-period classes. -/
noncomputable section
namespace BitCMHalf
open PeriodPair BitCMWeierstrass Filter
open scoped Topology
set_option maxHeartbeats 2000000

theorem shift (L : PeriodPair) (u z w : ℂ) (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) (hs : z+w ∉ L.lattice) (hy : ℘'[L] w = 0)
    (ne : u * ℘[L] z ≠ u * ℘[L] w) :
    (u * ℘[L] (z+w) - u * ℘[L] w) * (u * ℘[L] z - u * ℘[L] w) =
      3*(u * ℘[L] w)^2 + (-L.g₂/4)*u^2 := by
  have hn : ℘[L] z - ℘[L] w ≠ 0 := sub_ne_zero.mpr (fun h => ne (by rw [h]))
  have add := addition L z w hz hw hs
  have sq := L.derivWeierstrassP_sq w hw
  rw [hy] at add sq
  apply mul_left_cancel₀ hn
  linear_combination (u^2/4) * add - (u^2/2) * sq

private theorem distinct (L : PeriodPair) (u : ℂ) (un : u ≠ 0)
    {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hs : z+w ∉ L.lattice) (hy : ℘'[L] w = 0) :
    u * ℘[L] z ≠ u * ℘[L] w := by
  intro eq
  have same := mul_left_cancel₀ un eq
  have root := L.derivWeierstrassP_sq w hw
  rw [hy, zero_pow (by decide : 2 ≠ 0)] at root
  have ns := BitCMSmooth.simple L _ root.symm
  let f := fun v : ℂ => (℘[L] (v+w) - ℘[L] w) * (℘[L] v - ℘[L] w)
  have addc : ContinuousAt (fun y : ℂ => y+w) z := by fun_prop
  have aw : ContinuousAt (fun y : ℂ => ℘[L] (y+w)) z :=
    (L.analyticOnNhd_weierstrassP _ hs).continuousAt.comp (f := fun y => y+w) addc
  have ct : ContinuousAt f z :=
    (aw.sub_const (℘[L] w)).mul
      ((L.analyticOnNhd_weierstrassP _ hz).continuousAt.sub_const (℘[L] w))
  have ne : f z ≠ 3 * ℘[L] w ^ 2 + (-L.g₂/4) := by
    simp only [f, same, sub_self, mul_zero]
    intro bad
    apply ns
    linear_combination -4 * bad
  have loc : ℘[L] =ᶠ[𝓝 z] (fun _ => ℘[L] w) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.eventually_mem hz,
      addc.eventually (L.isClosed_lattice.isOpen_compl.eventually_mem hs),
      ct.eventually_ne ne] with v hv hvw hn
    by_contra h
    apply hn
    simpa only [one_mul, one_pow, mul_one] using
      shift L 1 v w hv hw hvw hy (by simpa using h)
  have dy : ℘'[L] =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [eventually_eventually_nhds.mpr loc] with v hv
    have eqd := Filter.EventuallyEq.deriv_eq (show ℘[L] =ᶠ[𝓝 v] (fun _ => ℘[L] w) from hv)
    rw [L.deriv_weierstrassP, deriv_const] at eqd
    exact eqd
  have bad := (Yder L hz).deriv.symm.trans dy.deriv_eq
  rw [deriv_const, same] at bad
  apply ns
  linear_combination 2 * bad

private theorem half (L : PeriodPair) (one : L.ω₁ = 1) (α : ℂ) (two : L.ω₂ = α)
    (z : ℂ) (m n : ℤ) (par : m%2 = 1 ∨ n%2 = 1)
    (rep : 2*z = (m:ℂ) + n*α) :
    z ∉ L.lattice ∧ ℘'[L] z = 0 := by
  constructor
  · intro hz
    obtain ⟨a,b,h⟩ := PeriodPair.mem_lattice.mp hz
    rw [one, two, mul_one] at h
    have e : L.latticeEquivProd.symm (m,n) = L.latticeEquivProd.symm (2*a,2*b) := by
      apply Subtype.ext
      rw [L.latticeEquiv_symm_apply, L.latticeEquiv_symm_apply, one, two]
      simp only [Int.cast_mul, Int.cast_ofNat, mul_one]
      linear_combination -rep - 2*h
    have he := L.latticeEquivProd.symm.injective e
    simp only [Prod.mk.injEq] at he
    omega
  · have mem : z+z ∈ L.lattice := by
      exact PeriodPair.mem_lattice.mpr ⟨m,n,by rw [one,two,mul_one,← rep,two_mul]⟩
    have h := L.derivWeierstrassP_add_coe (-z) ⟨z+z, mem⟩
    change ℘'[L] (-z+(z+z)) = ℘'[L] (-z) at h
    rw [neg_add_cancel_left, L.derivWeierstrassP_neg] at h
    exact CharZero.eq_neg_self_iff.mp h

theorem halves (L : PeriodPair) (one : L.ω₁ = 1) (α : ℂ) (two : L.ω₂ = α)
    {p t : ℕ} (odd : Odd p) (quad : α^2 = (t:ℂ)*α - p) (u : ℂ) (un : u ≠ 0) :
    let r := fun z => u * ℘[L] z
    ∃ w : Fin 3 → ℂ, Function.Injective (fun i => r (w i)) ∧
      (∀ i, w i ∉ L.lattice ∧ α*w i ∉ L.lattice ∧ ℘'[L] (w i) = 0 ∧ ℘'[L] (α*w i) = 0) ∧
      (t = 1 → ∀ i, r (α*w i) ≠ r (w i)) := by
  let w : Fin 3 → ℂ := ![1/2, α/2, (1+α)/2]
  have hp : (p:ℤ)%2 = 1 := by obtain ⟨k,h⟩ := odd; omega
  have base (i : Fin 3) : w i ∉ L.lattice ∧ ℘'[L] (w i) = 0 := by
    fin_cases i
    · exact half L one α two _ 1 0 (by decide) (by norm_num [w])
    · exact half L one α two _ 0 1 (by decide) (by norm_num [w]; ring)
    · exact half L one α two _ 1 1 (by decide) (by norm_num [w]; ring)
  have scaled (i : Fin 3) : α*w i ∉ L.lattice ∧ ℘'[L] (α*w i) = 0 := by
    fin_cases i
    · exact half L one α two _ 0 1 (by decide) (by norm_num [w]; ring)
    · exact half L one α two _ (-p) t (by omega) (by norm_num [w]; linear_combination quad)
    · exact half L one α two _ (-p) (1+t) (by omega) (by norm_num [w]; linear_combination quad)
  have sums (i j : Fin 3) (h : i < j) : w i + w j ∉ L.lattice := by
    fin_cases i <;> fin_cases j <;> try exact False.elim (by revert h; decide)
    · exact (half L one α two _ 1 1 (by decide) (by norm_num [w]; ring)).1
    · exact (half L one α two _ 2 1 (by decide) (by norm_num [w]; ring)).1
    · exact (half L one α two _ 1 2 (by decide) (by norm_num [w]; ring)).1
  have neq (i j : Fin 3) (h : i < j) : u * ℘[L] (w i) ≠ u * ℘[L] (w j) :=
    distinct L u un (base i).1 (base j).1 (sums i j h) (base j).2
  refine ⟨w, ?_, fun i => ⟨(base i).1, (scaled i).1, (base i).2, (scaled i).2⟩, ?_⟩
  · intro i j eq
    exact le_antisymm (le_of_not_gt fun h => neq j i h eq.symm)
      (le_of_not_gt fun h => neq i j h eq)
  · intro ht i
    apply distinct L u un (scaled i).1 (base i).1 _ (base i).2
    subst t
    fin_cases i
    · exact (half L one α two _ 1 1 (by decide) (by norm_num [w]; ring)).1
    · exact (half L one α two _ (-p) 2 (by omega)
        (by norm_num [w]; linear_combination quad)).1
    · exact (half L one α two _ (1-p) 3 (by omega)
        (by norm_num [w]; linear_combination quad)).1

end BitCMHalf

set_option linter.hashCommand false in
#print axioms BitCMHalf.halves
set_option linter.hashCommand false in
#print axioms BitCMHalf.shift
