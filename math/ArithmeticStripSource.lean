module

public import CharacterAbel
public import ZetaAbel
public import ArithmeticDiscCentre

@[expose] public section

/-! Astra 6.2. The fixed-strip bounds for the actual continued functions;
only the stated zero locations are assumed. -/
noncomputable section
namespace ArithmeticStripSource
open Complex Metric Set CharacterPhases DiscStripSource MangoldtStrip
open scoped Topology Classical LSeries.notation

theorem geom (t : ℝ) {s : ℂ} (hs : s∈ball (centre t) radius) :
    1/2<s.re ∧ ‖s‖≤2*(2+|t|) ∧ ‖s-1‖≤2*(2+|t|) := by
  have near : ‖s-centre t‖<3/2-d/2 := by simpa only [dist_eq_norm, radius] using mem_ball.mp hs
  have re := Complex.abs_re_le_norm (s-centre t)
  change |s.re-2|≤‖s-centre t‖ at re
  have c₀ := Complex.norm_le_abs_re_add_abs_im (centre t)
  change ‖centre t‖≤|(2:ℝ)|+|t| at c₀
  have c₁ := Complex.norm_le_abs_re_add_abs_im (centre t-1)
  change ‖centre t-1‖≤|(2:ℝ)-1|+|t-0| at c₁
  norm_num at c₀ c₁
  have s₀ := norm_add_le (s-centre t) (centre t)
  rw [sub_add_cancel] at s₀
  have s₁ := norm_add_le (s-centre t) (centre t-1)
  rw [sub_add_sub_cancel] at s₁
  have tt := _root_.abs_nonneg t
  exact ⟨by linarith only [near,(abs_le.mp re).1,dpos],by linarith only [near,s₀,c₀,tt,dpos],
    by linarith only [near,s₁,c₁,tt,dpos]⟩

theorem radiusPos : 0<radius := by norm_num [radius,d,SmoothPrefixTransfer.eta]

theorem assemble {m : ℕ} (mp : 0<m) (F : ℂ→ℂ) (reg : ∀s : ℂ,0<s.re → DifferentiableAt ℂ F s)
    (nz : ∀s : ℂ,1/2<s.re → F s≠0)
    (base : ∀t : ℝ,1/4≤‖F (centre t)‖)
    (growth : ∀t : ℝ,∀s∈ball (centre t) radius,‖F s‖≤9*(m:ℝ)*(2+|t|)^2) : Discs m F := by
  intro t
  have localReg : DifferentiableOn ℂ F (ball (centre t) radius) := fun z hz =>
    (reg _ ((by norm_num : (0:ℝ)<1/2).trans (geom t hz).1)).differentiableWithinAt
  have localNZ (z : ℂ) (hz : z∈ball (centre t) radius) := nz z (geom t hz).1
  obtain ⟨g,dg,ga,eq⟩ := HolomorphicDiscLog.logarithm radiusPos localReg localNZ
  refine ⟨g,dg,ga,localNZ _ (mem_ball_self radiusPos),eq,?_⟩
  intro z hz
  apply (growth t z hz).trans_lt
  let T := 2+|t|
  have tp : 0<T := by dsimp [T];linarith only [_root_.abs_nonneg t]
  have positive : 0<(m:ℝ)*T^2 := mul_pos (Nat.cast_pos.mpr mp) (sq_pos_of_pos tp)
  change 9*(m:ℝ)*T^2<160*(m:ℝ)*T^2*‖F (centre t)‖
  calc
    _ = 9*((m:ℝ)*T^2) := by ring
    _ < 40*((m:ℝ)*T^2) := mul_lt_mul_of_pos_right (by norm_num) positive
    _ = (160*((m:ℝ)*T^2))*(1/4) := by ring
    _ ≤ (160*((m:ℝ)*T^2))*‖F (centre t)‖ := mul_le_mul_of_nonneg_left (base t) (by positivity)
    _ = _ := by ring

theorem characters (rh : CharacterAbel.GRH) {m : ℕ} (mp : 0<m) (χ : Character m) (non : χ≠1)
    (prim : DirichletCharacter.IsPrimitive χ) : Discs m (CharacterAbel.continued χ) := by
  apply assemble mp _ (fun _ => CharacterAbel.regular mp χ non)
  · intro z hz zero
    have pos : 0<z.re := by linarith
    exact hz.ne' (rh m mp χ non prim z pos zero)
  · intro t
    have sr : (centre t).re=2 := rfl
    rw [CharacterAbel.agrees mp χ (by rw [sr];norm_num)]
    exact ArithmeticDiscCentre.centre mp χ sr
  · intro t s hs
    obtain ⟨sr,b,_⟩ := geom t hs
    have sp : 0<s.re := by linarith
    have T : 2≤2+|t| := by linarith only [_root_.abs_nonneg t]
    have u : (m:ℝ)/s.re≤2*m := by
      apply (div_le_iff₀ sp).mpr
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr sr.le)]
    apply (CharacterAbel.growth mp χ non sp).trans ((mul_le_mul b u (div_nonneg (Nat.cast_nonneg _) sp.le)
      (by linarith only [T])).trans ?_)
    have a : 1≤(2+|t|:ℝ) := by linarith
    have sq := mul_le_mul_of_nonneg_left a (by linarith : 0≤2+|t|)
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr sq),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (2+|t|))]

theorem principal (rh : RiemannHypothesis) : Discs 1 ZetaAbel.continued := by
  apply assemble Nat.zero_lt_one _ (fun _ => ZetaAbel.regular) (fun _ => ZetaAbel.nonzero rh)
  · intro t
    have sr : (centre t).re=2 := rfl
    have h2 : 1<(centre t).re := by rw [sr];norm_num
    have ch := ArithmeticDiscCentre.centre Nat.zero_lt_one (1:Character 1) sr
    rw [DirichletCharacter.LSeries_modOne_eq,LSeries_one_eq_riemannZeta h2] at ch
    have one := Complex.abs_re_le_norm (centre t-1)
    change |(2:ℝ)-1|≤‖centre t-1‖ at one
    norm_num at one
    rw [ZetaAbel.right h2,norm_mul]
    exact ch.trans (le_mul_of_one_le_left (norm_nonneg _) one)
  · intro t z hz
    obtain ⟨zr,x,y⟩ := geom t hz
    have pos : 0<z.re := by linarith
    let T := 2+|t|
    have tp : 2≤T := by dsimp [T];linarith only [_root_.abs_nonneg t]
    have norm : ‖AbelKernel.transform ZetaAbel.frac z‖≤2 := by
      apply (AbelKernel.bound ZetaAbel.fracMeas ZetaAbel.fracNorm pos).trans
      apply (div_le_iff₀ pos).mpr;linarith only [zr]
    have product := mul_le_mul x y (norm_nonneg _) (by linarith only [tp] : 0≤2*T)
    have three := mul_le_mul product norm (norm_nonneg _) (mul_nonneg (by linarith only [_root_.abs_nonneg t]) (by linarith only [_root_.abs_nonneg t]))
    have b := norm_sub_le z (z*(z-1)*AbelKernel.transform ZetaAbel.frac z)
    simp only [norm_mul] at b
    change ‖z-z*(z-1)*AbelKernel.transform ZetaAbel.frac z‖≤9*(1:ℕ)*T^2
    change ‖z‖≤2*T at x
    change _≤(2*T)*(2*T)*2 at three
    simp only [Nat.cast_one,mul_one]
    nlinarith only [b,x,three,mul_nonneg (by linarith only [tp] : 0≤T) (sub_nonneg.mpr tp)]

theorem sharp (rh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀y : ℕ,SmoothPhaseBounds.PrefixBound y (1/2+SmoothPrefixTransfer.loss) SmoothPrefixTransfer.loss C := by
  apply DiscStripSource.sharp
  intro m mp χ non prim
  exact ⟨_,characters rh mp χ non prim,fun s sr => CharacterAbel.logAtRight mp χ (by rw [sr];norm_num)⟩

theorem principalStrip (rh : RiemannHypothesis) : PrincipalStrip.Source scale :=
  DiscStripSource.principal (principal rh) (fun s sr => ZetaAbel.logAtRight (by rw [sr];norm_num))

abbrev allCentres (rh : RiemannHypothesis) := RecognitionFromStrip.allCentres scaleNonneg (principalStrip rh)
abbrev hasseCentres (rh : RiemannHypothesis) := RecognitionFromStrip.hasseCentres scaleNonneg (principalStrip rh)

end ArithmeticStripSource
#print axioms ArithmeticStripSource.sharp
#print axioms ArithmeticStripSource.principalStrip
#print axioms ArithmeticStripSource.allCentres
#print axioms ArithmeticStripSource.hasseCentres
