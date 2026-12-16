module

public import InputDegreeScale

@[expose] public section

/-! Astra 6.2. The least odd field degree computed by the integer
cubic threshold and its limiting scale for every fixed reserve. -/
noncomputable section
namespace ActualFieldDegree
open Real Filter IntegerInputScales InputDegreeScale
open scoped Topology

def rounded (x : ℝ) : ℕ := 2*(max 1 ⌈(x-1)/2⌉₊)+1
def target (δ : ℝ) (N : ℕ) := δ*(bitQuot N)^(1/3:ℝ)
def degree (δ : ℝ) (N : ℕ) := rounded (target δ N)

theorem rounding (x : ℝ) : Odd (rounded x) ∧ 3≤rounded x ∧ x≤(rounded x:ℝ) ∧
    ((rounded x:ℝ)≤max 3 x+2) := by
  let k:=⌈(x-1)/2⌉₊
  have lo : (x-1)/2≤(k:ℝ) := Nat.le_ceil _
  have nm : k≤max 1 k := le_max_right _ _
  have min₁ : 1≤max 1 k := le_max_left _ _
  have eq : (rounded x:ℝ)=2*(max 1 k:ℕ)+1 := by simp [rounded,k]
  refine ⟨⟨max 1 k,rfl⟩,by change 3≤2*max 1 k+1;omega,?_,?_⟩
  · rw [eq];linarith only [lo,(Nat.cast_le.mpr nm : (k:ℝ)≤(max 1 k:ℕ))]
  · rw [eq]
    by_cases h : k≤1
    · rw [max_eq_left h];push_cast;linarith only [le_max_left (3:ℝ) x]
    · rw [max_eq_right (by omega : 1≤k)]
      have pos : 0≤(x-1)/2 := by
        by_contra! n
        have kz : k≤0 := Nat.ceil_le.mpr (by simpa using n.le)
        omega
      have hi : (k:ℝ)<(x-1)/2+1 := Nat.ceil_lt_add_one pos
      linarith only [hi,le_max_right (3:ℝ) x]

theorem least {x : ℝ} {d : ℕ} (odd : Odd d) (d3 : 3≤d) (xle : x≤d) : rounded x≤d := by
  obtain ⟨k,h⟩ := odd
  have v : (x-1)/2≤(k:ℝ) := by rw [h] at xle;push_cast at xle;linarith only [xle]
  have cut : ⌈(x-1)/2⌉₊≤k := Nat.ceil_le.mpr v
  dsimp only [rounded];omega

theorem cubic {δ : ℝ} (dz : 0≤δ) {N : ℕ} (np : 0<N) (d : ℕ) :
    target δ N≤d ↔ δ^3*(N.size:ℝ)≤(d:ℝ)^3*N.size.size := by
  have bp : 0<(N.size.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr (Nat.size_pos.mpr np))
  have bz : 0≤bitQuot N := by unfold bitQuot;positivity
  have cube : ((bitQuot N)^(1/3:ℝ))^3=bitQuot N := by
    rw [←Real.rpow_natCast,←Real.rpow_mul bz]
    norm_num
  have tz : 0≤target δ N := mul_nonneg dz (rpow_nonneg bz _)
  have eq : (target δ N)^3*N.size.size=δ^3*N.size := by
    rw [target,mul_pow,cube,bitQuot];field_simp
  constructor
  · intro h
    rw [←eq];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ tz h 3) bp.le
  · intro h
    rw [←eq] at h
    have both := (mul_le_mul_iff_left₀ bp).mp h
    apply le_of_not_gt
    intro con
    have strict : (d:ℝ)^3 < (target δ N)^3 :=
      pow_lt_pow_left₀ con (Nat.cast_nonneg d) (by decide : (3:ℕ)≠0)
    exact not_lt_of_ge both strict

theorem specification {δ : ℝ} (dz : 0≤δ) {N : ℕ} (np : 0<N) :
    Odd (degree δ N) ∧ 3≤degree δ N ∧ δ^3*(N.size:ℝ)≤(degree δ N:ℝ)^3*N.size.size ∧
    ∀d : ℕ,Odd d → 3≤d → δ^3*(N.size:ℝ)≤(d:ℝ)^3*N.size.size → degree δ N≤d := by
  have f:=rounding (target δ N)
  exact ⟨f.1,f.2.1,(cubic dz np _).mp f.2.2.1,fun d o h c => least o h ((cubic dz np d).mpr c)⟩

theorem targetLimit (δ : ℝ) : Tendsto (fun N => target δ N/(D N)^(1/3:ℝ)) atTop (𝓝 δ) := by
  have h:=InputDegreeScale.bitDegree.const_mul δ
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [geometry] with N g
  have bp : 0≤bitQuot N := by unfold bitQuot;positivity
  change δ*(bitQuot N/D N)^(1/3:ℝ)=_
  rw [Real.div_rpow bp (zero_le_one.trans g.1)]
  dsimp only [target];ring

theorem scale {δ : ℝ} (dp : 0<δ) :
    Tendsto (fun N => (degree δ N:ℝ)/(D N)^(1/3:ℝ)) atTop (𝓝 δ) ∧
    Tendsto (fun N => (degree δ N:ℝ)*N.size.size*log 2/H N) atTop (𝓝 δ) := by
  let base (N : ℕ) := (D N)^(1/3:ℝ)
  have bt : Tendsto base atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have price : Tendsto (fun N => 5*(base N)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Pi.inv_apply] using bt.inv_tendsto_atTop.const_mul 5
  have up := (targetLimit δ).add price
  rw [add_zero] at up
  have main : Tendsto (fun N => (degree δ N:ℝ)/base N) atTop (𝓝 δ) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (targetLimit δ) up
    · filter_upwards [bt.eventually_gt_atTop 0] with N p
      exact div_le_div_of_nonneg_right (rounding _).2.2.1 p.le
    · filter_upwards [bt.eventually_gt_atTop 0] with N p
      have tz : 0≤target δ N := by dsimp only [target,bitQuot];positivity
      have b := (rounding (target δ N)).2.2.2
      have mass : (degree δ N:ℝ)≤target δ N+5 := b.trans (by rcases le_total 3 (target δ N) with h|h <;> simp [max_eq_right,max_eq_left,h] <;> linarith)
      change (degree δ N:ℝ)/base N≤target δ N/base N+5*(base N)⁻¹
      simpa only [add_div,div_eq_mul_inv,add_mul] using div_le_div_of_nonneg_right mass p.le
  refine ⟨main,?_⟩
  have out:=main.mul InputDegreeScale.secondBits
  rw [mul_one] at out
  exact out.congr (fun N => by change ((degree δ N:ℝ)/base N)*((N.size.size:ℝ)*log 2/lam N)=_;dsimp only [base,H];ring)

end ActualFieldDegree
#print axioms ActualFieldDegree.specification
#print axioms ActualFieldDegree.scale
