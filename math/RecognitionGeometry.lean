module

public import RecognitionScale

@[expose] public section

/-! Astra 6.2. Period, radius, fine stride, and wraparound at both radii. -/
noncomputable section
namespace RecognitionGeometry
open Real RecognitionMesh RoundedPrimePhases
open scoped Classical

theorem expProduct (a b : ℝ) : Real.exp a*Real.exp b=Real.exp (a+b) := (Real.exp_add _ _).symm

theorem parameters {V r b w : ℝ} {k : ℕ} (large : 16≤V) (vp : 0<V) (kv : (k:ℝ)≤V)
    (kb : (k:ℝ)*b=V) (wb : w≤b/100) (big : 1048576*(8*V)≤Real.exp (V/20))
    (lo : Real.exp (-V/2)/16≤r) (hi : r≤1/10) :
    let L := 8*V
    let M₀ := M V vp
    let δ := stride M₀ L
    let m := radiusBins δ r
    16*Real.exp V*δ≤1 ∧ 0<m ∧ m≤(M₀:ℕ) ∧ r/(4*L)≤(m:ℝ)/(M₀:ℕ) ∧
    ((m:ℝ)+k)*δ≤r ∧ (k:ℝ)*(w+δ)+1+(m:ℝ)*δ≤(M₀:ℕ)*δ := by
  intro L M₀ δ m
  have lp : 0<L := by dsimp only [L];positivity
  have stride := strideBound vp
  have dz : 0<δ := stride.1
  have dd : δ≤Real.exp (-4*V) := stride.2
  have rp : 0<r := (div_pos (Real.exp_pos _) (by norm_num)).trans_le lo
  have e16 : (16:ℝ)≤Real.exp (3*V) := le_trans (by linarith only [big,large] : (16:ℝ)≤Real.exp (V/20)) (Real.exp_le_exp.mpr (by linarith))
  have mesh1 := mul_le_mul_of_nonneg_left dd (show 0≤16*Real.exp V by positivity)
  have mesh : 16*Real.exp V*δ≤1 := by
    apply mesh1.trans
    rw [mul_assoc,expProduct,show V+-4*V= -(3*V) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact e16
  have kcap : 32*((k:ℝ)+4)≤Real.exp (7*V/2) := le_trans
    (by linarith only [kv,big,large] : 32*((k:ℝ)+4)≤Real.exp (V/20)) (Real.exp_le_exp.mpr (by linarith))
  have scaled := mul_le_mul_of_nonneg_right kcap (Real.exp_pos (-4*V)).le
  rw [expProduct,show 7*V/2+-4*V= -V/2 by ring] at scaled
  have kdel := mul_le_mul_of_nonneg_left dd (by positivity : 0≤(k:ℝ)+4)
  have fit : ((k:ℝ)+4)*δ≤r/2 := by linarith only [scaled,kdel,lo]
  have rb := bins M₀ lp rp (by dsimp only [L];linarith only [hi,large])
    (show 4*δ≤r by nlinarith only [fit,rp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) dz.le])
  obtain ⟨mp,mM,hmin,md⟩ := rb
  have md' : (m:ℝ)*δ≤r/2 := md
  have kw := mul_le_mul_of_nonneg_left wb (Nat.cast_nonneg k)
  have mpos : 0<((M₀:ℕ):ℝ) := Nat.cast_pos.mpr M₀.pos
  have id : ((M₀:ℕ):ℝ)*δ=L := by change ((M₀:ℕ):ℝ)*(L/(M₀:ℕ))=L;field_simp [mpos.ne']
  have ka : (k:ℝ)*δ≤r/2 := by linarith only [fit,dz]
  refine ⟨mesh,mp,mM,hmin,?_,?_⟩
  · linarith only [ka,md']
  · rw [id];dsimp only [L]
    nlinarith only [ka,md',kw,kb,hi,large]

end RecognitionGeometry
#print axioms RecognitionGeometry.parameters
