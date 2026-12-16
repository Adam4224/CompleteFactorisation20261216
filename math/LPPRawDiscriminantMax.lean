module

public import LPPWeilSupply
public import LPPIntegralDiscriminant

@[expose] public section

/-! Astra 6.2. The two exact discriminant maxima in LPP II Proposition
7.4, specialized to the actual printed central coefficient box. The
maxima follow from two one-variable polynomial identities. -/
noncomputable section
namespace LPPRawDiscriminantMax
open LPPWeilBox
set_option maxHeartbeats 3000000

theorem actual {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b) :
    let x : ℝ := deltaOne a b
    let y : ℝ := deltaTwo p a b
    0<x ∧ x<16*(p:ℝ) ∧ 0<y ∧
      x^2*y≤256*(p:ℝ)^4 ∧ x*y≤(1024/27:ℝ)*(p:ℝ)^3 := by
  let x : ℝ := deltaOne a b
  let y : ℝ := deltaTwo p a b
  let q : ℝ := p
  have Q : (8100:ℝ)≤q := by change (8100:ℝ)≤(p:ℝ); exact_mod_cast large
  have q0 : 0<q := by linarith
  have ar := (boxReal box).1
  have bl := (boxReal box).2.1
  have bu := (boxReal box).2.2
  have hr : (Real.sqrt q)^2=q := Real.sq_sqrt q0.le
  have a2 : (a:ℝ)^2≤(14/27:ℝ)^2*q := by
    have m := mul_nonneg (sub_nonneg.mpr ar)
      (show 0≤(14/27:ℝ)*Real.sqrt q+|(a:ℝ)| by positivity)
    nlinarith only [m,hr,sq_abs (a:ℝ)]
  have xx : x=(a:ℝ)^2-4*(b:ℝ) := by simp [x,deltaOne]
  have yy : y=((b:ℝ)+4*q)^2-4*q*(a:ℝ)^2 := by simp [y,deltaTwo,q]
  have x0 : 0<x := by rw [xx]; nlinarith only [Q,bu,sq_nonneg (a:ℝ)]
  have xu : x<16*q := by rw [xx]; nlinarith only [Q,bl,a2]
  have prod := LPPWeilBox.discriminantProduct large box
  change 16*q^3≤x*y at prod
  have xy : 0<x*y := (mul_pos (by norm_num) (pow_pos q0 _)).trans_le prod
  have y0 : 0<y := pos_of_mul_pos_right xy x0.le
  let w := 4*q-x/4
  have w0 : 0<w := by dsimp [w]; linarith only [xu]
  have yMax : y≤w^2 := by
    have fact : w^2-y=(a:ℝ)^2*(2*q-(b:ℝ)/2+(a:ℝ)^2/16) := by
      rw [yy]
      dsimp only [w]
      rw [xx]
      ring
    have non := mul_nonneg (sq_nonneg (a:ℝ))
      (show 0≤2*q-(b:ℝ)/2+(a:ℝ)^2/16 by nlinarith only [Q,bu,sq_nonneg (a:ℝ)])
    exact sub_nonneg.mp (fact.symm ▸ non)
  have top : x*w≤16*q^2 := by
    have e : 16*q^2-x*w=(x-8*q)^2/4 := by dsimp only [w];ring
    exact sub_nonneg.mp (e.symm ▸ div_nonneg (sq_nonneg _) (by norm_num))
  have m := mul_nonneg (sub_nonneg.mpr top)
    (show 0≤16*q^2+x*w by positivity)
  have quad : (x*w)^2≤256*q^4 := by nlinarith only [m]
  have quartic : x^2*y≤256*q^4 := by
    calc
      _ ≤ x^2*w^2 := mul_le_mul_of_nonneg_left yMax (sq_nonneg _)
      _ = (x*w)^2 := by ring
      _ ≤ _ := quad
  have upper : x*w^2≤(1024/27:ℝ)*q^3 := by
    have identity : (1024/27:ℝ)*q^3-x*w^2=(x-(16/3:ℝ)*q)^2*((64/3:ℝ)*q-x)/16 := by
      dsimp only [w]
      ring
    have non := div_nonneg (mul_nonneg (sq_nonneg (x-(16/3:ℝ)*q))
      (show 0≤(64/3:ℝ)*q-x by linarith only [q0,xu])) (by norm_num : (0:ℝ)≤16)
    exact sub_nonneg.mp (identity.symm ▸ non)
  exact ⟨x0,xu,y0,quartic,(mul_le_mul_of_nonneg_left yMax x0.le).trans upper⟩

end LPPRawDiscriminantMax

set_option linter.hashCommand false in
#print axioms LPPRawDiscriminantMax.actual
