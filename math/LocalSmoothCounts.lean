module

public import SmoothRatios

@[expose] public section

/-! Astra 6.2. The divided ordinary short-interval count, with the two
Hildebrand--Tenenbaum estimates stated at their actual arguments. The
logarithmic shift, the reference saddle, the local Dickman cancellation
and the passage back to a relative error are proved here. -/
namespace LocalSmoothCounts
open Finset Real DyadicSaddle SmoothRatios
open scoped BigOperators Classical

theorem logRelative {v ε : ℝ} (vp : 0<v) (small : ε≤1/2) (h : |v-1|≤ε) :
    |Real.log v|≤2*ε := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have posε := (abs_nonneg _).trans h
  have vlo : 1/2≤v := by linarith
  have inv := Real.log_le_sub_one_of_pos (inv_pos.mpr vp)
  rw [Real.log_inv] at inv
  have frac : v⁻¹-1=(1-v)/v := by field_simp
  rw [frac] at inv
  have bound : (1-v)/v≤2*ε := (div_le_iff₀ vp).mpr (by nlinarith only [lo,mul_le_mul_of_nonneg_right vlo posε])
  exact abs_le.mpr ⟨by linarith,(Real.log_le_sub_one_of_pos vp).trans (by linarith)⟩

theorem expRelative {v E : ℝ} (vp : 0<v) (h : |Real.log v|≤E) :
    |v-1|≤Real.exp E-1 := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have top := Real.exp_le_exp.mpr hi
  have bot := Real.exp_le_exp.mpr lo
  rw [Real.exp_log vp] at top bot
  rw [Real.exp_neg] at bot
  have ee := Real.exp_pos E
  have am : 2≤Real.exp E+(Real.exp E)⁻¹ := by
    apply le_of_mul_le_mul_left (a:=Real.exp E) _ ee
    rw [mul_add,mul_inv_cancel₀ ee.ne']
    nlinarith only [sq_nonneg (Real.exp E-1)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem localCancellation {A P factor ρ δ : ℝ} (fp : 0≤factor) (rz : 0≤ρ)
    (ez : 0≤δ) (small : δ≤1/2) (global : |P-ρ|≤δ*ρ)
    (localCount : |A-factor*ρ|≤δ*factor*ρ) :
    |A-factor*P|≤4*δ*factor*P := by
  obtain ⟨lo,_⟩ := abs_le.mp global
  have half : ρ≤2*P := by nlinarith only [lo,mul_le_mul_of_nonneg_right small rz]
  have mix := mul_le_mul_of_nonneg_left global fp
  have err : |factor*ρ-factor*P|≤factor*(δ*ρ) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg fp,abs_sub_comm]
    exact mix
  have add := (abs_add_le (A-factor*ρ) (factor*ρ-factor*P)).trans (add_le_add localCount err)
  rw [sub_add_sub_cancel] at add
  exact add.trans (by nlinarith only [mul_le_mul_of_nonneg_left half (mul_nonneg ez fp)])

noncomputable def ratioError (e : ℕ) (a J ε : ℝ) :=
  (1+J/Real.log ((2^e:ℕ):ℝ))*(2*ε)+128*J^2/(a*Real.log ((2^e:ℕ):ℝ))

theorem prefixShift (e : ℕ) (wide : 64≤e) (a J ε : ℝ) (jz : 0≤J) (ez : 0≤ε) (small : ε≤1/2)
    (low : 2048*Real.log ((2^e:ℕ):ℝ)≤a)
    (hi : 8*((a+J)/Real.log ((2^e:ℕ):ℝ))≤tilt (band e) (3/4)) :
    let y : ℕ := 2^e
    let L := Real.log y
    let M := Ψ y (Real.exp (a+J))*Real.exp (-J*saddle e (a+J))
    (∀ t∈Set.Icc a (a+J), ∀v∈Set.Icc (0:ℝ) L, t+v≤a+J →
      |Ψ y (Real.exp (t+v))/(Ψ y (Real.exp t)*Real.exp (v*saddle e t))-1|≤ε) →
    |Ψ y (Real.exp a)/M-1|≤Real.exp (ratioError e a J ε)-1 := by
  intro y L M step
  have yp : 1<y := one_lt_pow₀ (by decide) (by omega : e≠0)
  have ly : 0<L := Real.log_pos (show 1<(y:ℝ) by exact_mod_cast yp)
  have ap : 0<a := (mul_pos (by norm_num : (0:ℝ)<2048) ly).trans_le low
  have pp {t : ℝ} (tz : 0≤t) : 0<Ψ y (Real.exp t) := positive (Real.one_le_exp_iff.mpr tz)
  have point (t) (ht : t∈Set.Icc a (a+J)) (v) (hv : v∈Set.Icc (0:ℝ) L) (cap : t+v≤a+J) :
      |logΨ y (t+v)-logΨ y t-v*saddle e t|≤2*ε := by
    have tz := ap.le.trans ht.1
    have p := pp tz
    have q := pp (add_nonneg tz hv.1)
    have s := Real.exp_pos (v*saddle e t)
    have take := logRelative (div_pos q (mul_pos p s)) small (step t ht v hv cap)
    rw [Real.log_div q.ne' (mul_pos p s).ne',Real.log_mul p.ne' s.ne',Real.log_exp] at take
    simpa only [logΨ,sub_add_eq_sub_sub] using take
  have endp := pp (add_nonneg ap.le jz)
  have fac := Real.exp_pos (-J*saddle e (a+J))
  have p0 := pp ap.le
  have shifted := telescope e wide a J (2*ε) jz (by linarith) low hi point
  apply expRelative (div_pos p0 (mul_pos endp fac))
  dsimp only [M,ratioError]
  rw [Real.log_div p0.ne' (mul_pos endp fac).ne',Real.log_mul endp.ne' fac.ne',Real.log_exp]
  have eq : Real.log (Ψ y (Real.exp a))-(Real.log (Ψ y (Real.exp (a+J)))+-J*saddle e (a+J)) =
      -(logΨ y (a+J)-logΨ y a-J*saddle e (a+J)) := by dsimp [logΨ];ring
  rwa [eq,abs_neg]

/-- When the global and local estimates are stated with the same
Dickman main term, that main term cancels at the divided endpoint. -/
theorem divideInterval (e : ℕ) (wide : 64≤e) (a J ε δ r : ℝ)
    (jz : 0≤J) (ez : 0≤ε) (small : ε≤1/2) (dz : 0≤δ) (ds : δ≤1/2) (rz : 0≤r)
    (low : 2048*Real.log ((2^e:ℕ):ℝ)≤a)
    (hi : 8*((a+J)/Real.log ((2^e:ℕ):ℝ))≤tilt (band e) (3/4)) :
    let y : ℕ := 2^e
    let X := Real.exp a
    let P := Ψ y X
    let A := Ψ y ((1+r)*X)-P
    let M := Ψ y (Real.exp (a+J))*Real.exp (-J*saddle e (a+J))
    (∀ t∈Set.Icc a (a+J), ∀v∈Set.Icc (0:ℝ) (Real.log y), t+v≤a+J →
      |Ψ y (Real.exp (t+v))/(Ψ y (Real.exp t)*Real.exp (v*saddle e t))-1|≤ε) →
    (∃ρ, 0≤ρ ∧ |P-ρ|≤δ*ρ ∧ |A-r*ρ|≤δ*r*ρ) →
    |A-r*M|≤r*M*((1+4*δ)*Real.exp (ratioError e a J ε)-1) := by
  intro y X P A M steps matchρ
  obtain ⟨ρ,rhop,g,l⟩ := matchρ
  have loc := localCancellation rz rhop dz ds g l
  have ratio := prefixShift e wide a J ε jz ez small low hi steps
  have yp : 1<y := one_lt_pow₀ (by decide) (by omega : e≠0)
  have ly := Real.log_pos (show 1<(y:ℝ) by exact_mod_cast yp)
  have ap : 0<a := (mul_pos (by norm_num : (0:ℝ)<2048) ly).trans_le low
  have mp : 0<M := mul_pos (positive (Real.one_le_exp_iff.mpr (add_nonneg ap.le jz))) (Real.exp_pos _)
  let E := Real.exp (ratioError e a J ε)
  change |P/M-1|≤E-1 at ratio
  have absErr : |P-M|≤M*(E-1) := by
    rw [show P/M-1=(P-M)/M by field_simp,abs_div,abs_of_pos mp,div_le_iff₀ mp] at ratio
    exact ratio.trans_eq (mul_comm _ _)
  have upper : P≤M*E := by linarith [(abs_le.mp absErr).2]
  have accu : |r*P-r*M|≤r*(M*(E-1)) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg rz]
    exact mul_le_mul_of_nonneg_left absErr rz
  have total := (abs_add_le (A-r*P) (r*P-r*M)).trans (add_le_add loc accu)
  rw [sub_add_sub_cancel] at total
  exact total.trans (by nlinarith only [mul_le_mul_of_nonneg_left upper (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) dz) rz)])

end LocalSmoothCounts
#print axioms LocalSmoothCounts.localCancellation
#print axioms LocalSmoothCounts.prefixShift
#print axioms LocalSmoothCounts.divideInterval
