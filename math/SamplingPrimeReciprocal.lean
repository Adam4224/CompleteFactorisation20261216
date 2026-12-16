module

public import SamplingPrimeThetaMoment

@[expose] public section

/-! Astra 6.2. Reciprocal field-prime moments at the printed moving
lower endpoint, including the exact denominator p−1. -/
noncomputable section
namespace SamplingPrimeReciprocal
open Filter Finset Real SamplingPrimeThetaMoment
open scoped Topology BigOperators Classical

theorem telescoping (a b : ℕ) (ab : a≤b) (f : ℕ→ℝ) :
    (∑ p∈Ioc a b,(f p-f (p-1)))=f b-f a := by
  have eq : a+(b-a)=b := Nat.add_sub_of_le ab
  have ix := sumOffset a (b-a) (fun p=>f p-f (p-1))
  rw [eq] at ix
  rw [←ix]
  calc
    _ = (∑ i∈range (b-a),(f (a+(i+1))-f (a+i))) := by
      apply sum_congr rfl
      intro i _
      rw [show a+1+i=a+(i+1) by omega,show a+(i+1)-1=a+i by omega]
    _ = f b-f a := by
      rw [Finset.sum_range_sub (fun i=>f (a+i)),eq,add_zero]

theorem logBounds {p : ℝ} (p1 : 1<p) :
    1/p≤log p-log (p-1) ∧ log p-log (p-1)≤1/(p-1) := by
  have ps : 0<p-1 := sub_pos.mpr p1
  have pp : 0<p := (by norm_num : (0:ℝ)<1).trans p1
  have a := log_le_sub_one_of_pos (div_pos ps pp)
  have b := log_le_sub_one_of_pos (div_pos pp ps)
  rw [log_div ps.ne' pp.ne',show (p-1)/p-1=-(1/p) by field_simp <;> ring] at a
  rw [log_div pp.ne' ps.ne',show p/(p-1)-1=1/(p-1) by field_simp <;> ring] at b
  exact ⟨by linarith only [a],b⟩

theorem referenceOne (M : ℕ) (big : 8≤M) :
    let a := (low M:ℝ)
    log (M:ℝ)-log a≤reference M 1 ∧
      reference M 1≤log (M:ℝ)-log a+(1/a-1/M) := by
  intro a
  have M0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have ref : reference M 1=∑ p∈Ioc (low M) M,1/((p:ℝ)-1) := by
    unfold reference
    rw [sum_div]
    apply sum_congr rfl
    intro p hp
    simp only [pow_one,value]
    have hp1 : (1:ℝ)<p := by
      have lo := (mem_Ioc.mp hp).1
      have aa : 4≤low M := by unfold low; omega
      exact_mod_cast (show 1<p by omega)
    field_simp [M0.ne',(sub_pos.mpr hp1).ne']
  have ht := telescoping (low M) M (under M) (fun p=>log (p:ℝ))
  have hh := telescoping (low M) M (under M) (fun p=>-(1/(p:ℝ)))
  have hp1 : ∀ p∈Ioc (low M) M,(1:ℝ)<p := by
    intro p hp
    have lo := (mem_Ioc.mp hp).1
    have aa : 4≤low M := by unfold low; omega
    exact_mod_cast (show 1<p by omega)
  have logN : ∀ p∈Ioc (low M) M,((p-1:ℕ):ℝ)=(p:ℝ)-1 := by
    intro p hp
    rw [Nat.cast_sub (by exact_mod_cast (hp1 p hp).le),Nat.cast_one]
  constructor
  · rw [ref,←ht]
    apply sum_le_sum
    intro p hp
    rw [logN p hp]
    exact (logBounds (hp1 p hp)).2
  · rw [ref,←ht,show (1/a-1/(M:ℝ))=-(1/(M:ℝ))-(-(1/a)) by ring,←hh,←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    rw [logN p hp]
    have lb := (logBounds (hp1 p hp)).1
    linarith only [lb]

theorem referenceTwo (M : ℕ) (big : 8≤M) :
    let a := (low M:ℝ)
    (M:ℝ)/a-1≤reference M 2 ∧
      reference M 2≤(M:ℝ)/(a-1)-(M:ℝ)/((M:ℝ)-1) := by
  intro a
  have M0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have ref : reference M 2=∑ p∈Ioc (low M) M,(M:ℝ)/((p:ℝ)-1)^2 := by
    unfold reference
    rw [sum_div]
    apply sum_congr rfl
    intro p hp
    unfold value
    have hp1 : (1:ℝ)<p := by
      have lo := (mem_Ioc.mp hp).1
      have aa : 4≤low M := by unfold low; omega
      exact_mod_cast (show 1<p by omega)
    field_simp [M0.ne',(sub_pos.mpr hp1).ne']
  have lt : ∀ p∈Ioc (low M) M,(2:ℝ)<p := by
    intro p hp
    have lo := (mem_Ioc.mp hp).1
    have aa : 4≤low M := by unfold low; omega
    exact_mod_cast (show 2<p by omega)
  have cast : ∀ p∈Ioc (low M) M,((p-1:ℕ):ℝ)=(p:ℝ)-1 := by
    intro p hp
    rw [Nat.cast_sub (by have := lt p hp; exact_mod_cast (show (1:ℝ)≤p by linarith)),Nat.cast_one]
  have h1 := telescoping (low M) M (under M) (fun p=>-(M:ℝ)/(p:ℝ))
  have h2 := telescoping (low M) M (under M) (fun p=>-(M:ℝ)/((p:ℝ)-1))
  constructor
  · rw [ref,show (M:ℝ)/a-1=-(M:ℝ)/(M:ℝ)-(-(M:ℝ)/a) by field_simp ; ring,←h1]
    apply sum_le_sum
    intro p hp
    rw [cast p hp]
    have h := lt p hp
    have t : 0<(p:ℝ)-1 := by linarith
    rw [show -(M:ℝ)/p-(-(M:ℝ)/((p:ℝ)-1))=(M:ℝ)/(((p:ℝ)-1)*p) by field_simp ; ring]
    exact div_le_div_of_nonneg_left M0.le (sq_pos_of_pos t) (by nlinarith)
  · rw [ref,show (M:ℝ)/(a-1)-(M:ℝ)/((M:ℝ)-1)=
      -(M:ℝ)/((M:ℝ)-1)-(-(M:ℝ)/(a-1)) by ring,←h2]
    apply sum_le_sum
    intro p hp
    rw [cast p hp]
    have h := lt p hp
    have t : 0<(p:ℝ)-1 := by linarith
    have u : 0<(p:ℝ)-1-1 := by linarith
    rw [show -(M:ℝ)/((p:ℝ)-1)-(-(M:ℝ)/((p:ℝ)-1-1))=(M:ℝ)/(((p:ℝ)-1)*((p:ℝ)-1-1))
      by field_simp ; ring]
    exact div_le_div_of_nonneg_left M0.le (mul_pos t u) (by nlinarith)

def limit (j : ℕ) : ℝ := if j=0 then 1/4 else if j=1 then log (4/3) else 1/3

theorem invM : Tendsto (fun M : ℕ=>(1:ℝ)/M) atTop (𝓝 0) := by
  simpa only [one_div,Function.comp_def] using
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem refLimit (j : ℕ) (j2 : j≤2) : Tendsto (fun M=>reference M j) atTop (𝓝 (limit j)) := by
  have lowInv : Tendsto (fun M : ℕ=>((low M:ℝ)/M)⁻¹) atTop (𝓝 ((3/4:ℝ)⁻¹)) :=
    limitLow.inv₀ (by norm_num)
  have lowOne : Tendsto (fun M : ℕ=>((low M:ℝ)/M-(1:ℝ)/M)⁻¹) atTop (𝓝 ((3/4:ℝ)⁻¹)) := by
    convert (limitLow.sub invM).inv₀ (by norm_num : (3/4:ℝ)-0≠0) using 1
    norm_num
  have MOne : Tendsto (fun M : ℕ=>((1:ℝ)-(1:ℝ)/M)⁻¹) atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x:=1).sub invM).inv₀ (by norm_num : (1:ℝ)-0≠0) using 1
    norm_num
  have lowInv' : Tendsto (fun M : ℕ=>(M:ℝ)/(low M:ℝ)) atTop (𝓝 ((3/4:ℝ)⁻¹)) := by
    simpa only [inv_div] using lowInv
  have lowerLog : Tendsto (fun M : ℕ=>log (M:ℝ)-log (low M:ℝ)) atTop (𝓝 (log (4/3))) := by
    have t := (continuousAt_log (by norm_num : ((3/4:ℝ)⁻¹)≠0)).tendsto.comp lowInv'
    have u : Tendsto (fun M : ℕ=>log ((M:ℝ)/(low M:ℝ))) atTop (𝓝 (log (4/3))) := by
      rw [show ((3/4:ℝ)⁻¹)=(4/3:ℝ) by norm_num] at t
      simpa only [Function.comp_def] using t
    apply u.congr'
    filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM
    rw [log_div (by exact_mod_cast (show M≠0 by omega))
      (by exact_mod_cast (show low M≠0 by unfold low; omega))]
  have extra : Tendsto (fun M : ℕ=>(1:ℝ)/(low M:ℝ)-(1:ℝ)/M) atTop (𝓝 0) := by
    have t : Tendsto (fun M : ℕ=>(1/(M:ℝ))*((M:ℝ)/(low M:ℝ))-1/M) atTop (𝓝 0) := by
      simpa only [zero_mul,sub_zero] using (invM.mul lowInv').sub invM
    apply t.congr'
    filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM
    have mn : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
    field_simp
  interval_cases j
  · change Tendsto (fun M=>reference M 0) atTop (𝓝 (1/4))
    have t : Tendsto (fun M : ℕ=>(1:ℝ)-(low M:ℝ)/M) atTop (𝓝 (1/4)) := by
      convert ((tendsto_const_nhds (x:=1)).sub limitLow) using 1
      norm_num
    apply t.congr'
    filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM
    have mn : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
    simp only [reference,pow_zero,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.cast_sub (under M)]
    field_simp
  · change Tendsto (fun M=>reference M 1) atTop (𝓝 (log (4/3)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lowerLog
      (by simpa using lowerLog.add extra)
    · filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM using (referenceOne M hM).1
    · filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM using (by simpa only [one_div] using (referenceOne M hM).2)
  · change Tendsto (fun M=>reference M 2) atTop (𝓝 (1/3))
    have a1 : Tendsto (fun M : ℕ=>(M:ℝ)/(low M:ℝ)-1) atTop (𝓝 (1/3)) := by
      convert lowInv'.sub (tendsto_const_nhds (x:=1)) using 1
      norm_num
    have a2 : Tendsto (fun M : ℕ=>(M:ℝ)/((low M:ℝ)-1)-(M:ℝ)/((M:ℝ)-1)) atTop (𝓝 (1/3)) := by
      have h := lowOne.sub MOne
      have q := h.congr' (show ∀ᶠ M : ℕ in atTop,
          ((low M:ℝ)/M-1/M)⁻¹-(1-1/(M:ℝ))⁻¹=(M:ℝ)/((low M:ℝ)-1)-(M:ℝ)/((M:ℝ)-1) by
        filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM
        have mn : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
        rw [←sub_div,inv_div,←div_self mn,←sub_div,inv_div])
      norm_num at q
      exact q
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a1 a2
    · filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM using (referenceTwo M hM).1
    · filter_upwards [eventually_ge_atTop (8:ℕ)] with M hM using (referenceTwo M hM).2

end SamplingPrimeReciprocal
#print axioms SamplingPrimeReciprocal.refLimit
