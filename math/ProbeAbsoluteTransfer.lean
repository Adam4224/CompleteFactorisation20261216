module

public import ProbeAbsoluteWindow
import all ProbeAbsoluteWindow

@[expose] public section

/-! Astra 6.2. Combine the two absolute field estimates without a signed
relative estimate. A base exceptional zero outside the upstairs rectangle
is charged against the same factorial margin as the two endpoint errors. -/
noncomputable section
namespace ProbeAbsoluteTransfer
open NumberField Real ProbeAbsoluteWindow ProbeExceptionalMass
open private outsideZeroMass windowError_quarter error_base error_upper from ProbeAbsoluteWindow
open scoped NumberField Classical
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

private theorem budget {M e : ℝ} (ep : 0≤e) (margin : 64*e≤M) : e≤M/16 := by
  linarith only [ep,margin]

private theorem shared {M e u v : ℝ} (margin : 64*e≤M) (ep : 0≤e)
    (lo : -e≤u-M) (hi : v-M≤2*e) : M/2-M/16≤u-v/2 := by
  linarith only [margin,ep,lo,hi]

theorem window_counts {T : ℕ} {c : ℝ} (cp : 0<c) (hT : 10≤T)
    (wide : ProbeEffectiveWindow.threshold (c/2) 8≤T)
    (degree : Module.finrank ℚ L=2*Module.finrank ℚ K)
    (dT : Module.finrank ℚ K≤T)
    (β γ : Option Zero) (base : Endpoints K c T β) (above : Endpoints L c T γ)
    (compatible : CompatibleZeros T β γ)
    (stark : ∀ b : Zero, β=some b →
      1/(4*((Module.finrank ℚ K).factorial:ℝ)*(T:ℝ))≤1-(b:ℝ)) :
    let d:=Module.finrank ℚ K
    let X:=ProbeEffectiveWindow.window T
    let M:=X/2-mass β X
    X/(4*(d.factorial:ℝ))≤M ∧ |WindowMass K T-M|≤M/16 ∧
      M/2-M/16≤WindowMass K T-WindowMass L T/2 := by
  let d:=Module.finrank ℚ K
  let X:=ProbeEffectiveWindow.window T
  let M:=X/2-mass β X
  let e:=X/(256*(d.factorial:ℝ))
  have dp : 0<d:=Module.finrank_pos
  have ep : 0≤e:=div_nonneg (ProbeEffectiveWindow.window_pos T).le (by positivity)
  have lo : X/(4*(d.factorial:ℝ))≤M:=mass_lower_main β hT stark
  have frac : 64*e=X/(4*(d.factorial:ℝ)) := by dsimp [e];ring
  have margin : 64*e≤M:=frac.trans_le lo
  have h:=windowError_quarter dp dT cp wide
  have b:= (absolute cp hT β base).trans ((error_base (T:=T) (d:=d) cp).trans h)
  have a:= absolute cp hT γ above
  rw [degree] at a
  have u:=a.trans ((error_upper (d:=d) hT cp).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)))
  change |WindowMass K T-M|≤e at b
  change |WindowMass L T-(X/2-mass γ X)|≤2*e at u
  refine ⟨lo,b.trans (budget ep margin),?_⟩
  have lower:= (abs_le.mp b).1
  have upper:= (abs_le.mp u).2
  change M/2-M/16≤WindowMass K T-WindowMass L T/2
  rcases compatible with same|far
  · rw [←same] at upper
    change WindowMass L T-M≤2*e at upper
    exact shared margin ep lower upper
  · have out:=outsideZeroMass hT dp dT β far
    have cut : mass β X≤2*e:=out.trans_eq (by dsimp [e];ring)
    have nn:=mass_nonneg γ (ProbeEffectiveWindow.window_pos T).le
    change 0≤mass γ X at nn
    dsimp only [M] at lower margin ⊢
    linarith only [lower,upper,margin,nn,cut,ep]

end ProbeAbsoluteTransfer
set_option linter.hashCommand false in
#print axioms ProbeAbsoluteTransfer.window_counts
