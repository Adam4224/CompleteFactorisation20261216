module

public import LPPQuarticRealSubfield
public import LPPPolarizedInvolution

@[expose] public section

/-! Astra 6.2. The two signed complex embeddings of the actual Weil
quartic that give positivity of the LPP codifferent generator. -/
noncomputable section
namespace LPPPositiveCMType
open Polynomial LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceDualLattice LPPIntegralTrace LPPIntegralFrobenius LPPQuadraticOrder
open scoped Polynomial ComplexConjugate
set_option maxHeartbeats 3300000
set_option maxRecDepth 11000

private theorem rawRoot (p : ℕ) (a b : ℤ) (t : ℝ) (z : ℂ)
    (ht : t^2-(a:ℝ)*t+(b:ℝ)=0) (hz : z^2-(t:ℂ)*z+(p:ℂ)=0) :
    (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z=0 := by
  rw [LPPWeilIrreducible.directEval]
  have cs : (t:ℂ)^2-(a:ℂ)*(t:ℂ)+(b:ℂ)=0 := by exact_mod_cast ht
  have cross : z^2+(p:ℂ)=(t:ℂ)*z := by linear_combination hz
  rw [cross]
  linear_combination z^2*cs

private theorem complexLift {p : ℕ} {a b : ℤ} {t : ℝ} {z : ℂ}
    (large : 8100≤p) (box : InBox p a b)
    (ht : t^2-(a:ℝ)*t+(b:ℝ)=0) (hz : z^2-(t:ℂ)*z+(p:ℂ)=0) :
    ∃f : QuarticField p a b→ₐ[ℚ]ℂ, f (pi p a b)=z ∧ 2*z.re=t ∧ z.im≠0 := by
  have root := rawRoot p a b t z ht hz
  have A : aeval z (Quartic p a b)=0 := by
    rw [aeval_def,eval₂_map]
    exact root
  let f := AdjoinRoot.liftAlgHom (Quartic p a b) (Algebra.ofId ℚ ℂ) z A
  refine ⟨f,AdjoinRoot.liftAlgHom_root _ _ _ A,?_,LPPWeilIrreducible.nonreal large box root⟩
  have norm := LPPWeilOrderChoice.complexRootNorm large box root
  have z0 : z≠0 := fun e=>(LPPWeilIrreducible.nonreal large box root) (by rw [e]; rfl)
  have prod : z*conj z=(p:ℂ) := by rw [Complex.mul_conj,norm,Complex.ofReal_natCast]
  have cross : (z+conj z)*z = (t:ℂ)*z := by linear_combination hz+prod
  have tr := congrArg Complex.re (mul_right_cancel₀ z0 cross)
  simpa only [Complex.add_re,Complex.conj_re,Complex.ofReal_re,two_mul] using tr

private theorem bothAt {p : ℕ} {a b : ℤ} {t : ℝ}
    (large : 8100≤p) (box : InBox p a b)
    (ht : t^2-(a:ℝ)*t+(b:ℝ)=0) :
    (∃f : QuarticField p a b→ₐ[ℚ]ℂ, 2*(f (pi p a b)).re=t ∧ 0<(f (pi p a b)).im) ∧
    (∃f : QuarticField p a b→ₐ[ℚ]ℂ, 2*(f (pi p a b)).re=t ∧ (f (pi p a b)).im<0) := by
  have degree : (equation (t:ℂ) (p:ℂ)).degree≠0 := by
    rw [degree_eq_natDegree (equationMonic (t:ℂ) (p:ℂ)).ne_zero,equationDegree]
    decide
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ degree
  have H : z^2-(t:ℂ)*z+(p:ℂ)=0 := by
    simpa only [IsRoot,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,equation] using hz
  have Hc : (conj z)^2-(t:ℂ)*conj z+(p:ℂ)=0 := by
    have h := congrArg conj H
    simpa only [map_add,map_sub,map_pow,map_mul,map_zero,Complex.conj_ofReal,map_natCast] using h
  obtain ⟨f,hf,rf,Mf⟩ := complexLift large box ht H
  obtain ⟨g,hg,rg,Mg⟩ := complexLift large box ht Hc
  rw [Complex.conj_re] at rg
  rcases lt_or_gt_of_ne Mf with hzneg|hzpos
  · exact ⟨⟨g,by rw [hg,Complex.conj_re,rf],by rw [hg,Complex.conj_im]; linarith only [hzneg]⟩,
      ⟨f,by rw [hf,rf],by rw [hf]; exact hzneg⟩⟩
  · exact ⟨⟨f,by rw [hf,rf],by rw [hf]; exact hzpos⟩,
      ⟨g,by rw [hg,Complex.conj_re,rf],by rw [hg,Complex.conj_im]; linarith only [hzpos]⟩⟩

def eta {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) : QuarticField p a b :=
  (quarticEquiv large box regular).symm (includeInt (p:ℤ) a b (codifferentInverse (p:ℤ) a b))

theorem etaExact {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) :
    eta large box regular =
      (2*sigma large box regular-(a:QuarticField p a b))*
        (2*pi p a b-sigma large box regular) := by
  let e := quarticEquiv large box regular
  apply e.injective
  rw [eta,AlgEquiv.apply_symm_apply]
  simp only [map_sub,map_mul,map_ofNat,map_intCast,e,sigmaImage,pi,quarticEquivRoot,rationalRoot]
  rw [codifferentInverse, gap, gap]
  simp only [map_sub,map_mul,map_ofNat,map_intCast, rMap]
  rw [←IsScalarTower.algebraMap_apply ℤ (RealOrder a b) (FullOrder (p:ℤ) a b)]
  rw [show includeInt (p:ℤ) a b ((algebraMap ℤ (FullOrder (p:ℤ) a b)) a)=
    (a:RationalOrder (p:ℤ) a b) from map_intCast _ _]
  rfl

theorem etaImaginary {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) (f : QuarticField p a b→ₐ[ℚ]ℂ) :
    (f (eta large box regular)).im =
      (2*(2*(f (pi p a b)).re)-(a:ℝ))*(2*(f (pi p a b)).im) := by
  rw [etaExact]
  simp only [map_mul,map_sub,map_ofNat,map_intCast,sigma,map_add,
    complexConjugate large box regular,Complex.mul_im,Complex.mul_re,Complex.sub_im,
    Complex.sub_re,Complex.add_im,Complex.add_re,Complex.conj_im,Complex.conj_re]
  simp only [Complex.intCast_re,Complex.intCast_im,show (2:ℂ).re=(2:ℝ) from rfl,
    show (2:ℂ).im=(0:ℝ) from rfl]
  ring

theorem positiveTwo {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) :
    ∃f g : QuarticField p a b→ₐ[ℚ]ℂ,
      0<(f (eta large box regular)).im ∧ 0<(g (eta large box regular)).im ∧
      (g (pi p a b)).re<(f (pi p a b)).re := by
  let D := (a:ℝ)^2-4*(b:ℝ)
  have P : (8100:ℝ)≤p := by exact_mod_cast large
  have D0 : 0<D := by
    have ub := (boxReal box).2.2
    dsimp only [D]
    linarith only [sq_nonneg (a:ℝ),ub,P]
  let d := Real.sqrt D
  have d0 : 0<d := Real.sqrt_pos.mpr D0
  have dd : d^2=D := Real.sq_sqrt D0.le
  let high := ((a:ℝ)+d)/2
  let low := ((a:ℝ)-d)/2
  have tp : high^2-(a:ℝ)*high+(b:ℝ)=0 := by
    dsimp only [D] at dd
    dsimp only [high]
    nlinarith only [dd]
  have tm : low^2-(a:ℝ)*low+(b:ℝ)=0 := by
    dsimp only [D] at dd
    dsimp only [low]
    nlinarith only [dd]
  obtain ⟨f,fr,fp⟩ := (bothAt large box tp).1
  obtain ⟨g,gr,gn⟩ := (bothAt large box tm).2
  refine ⟨f,g,?_,?_,?_⟩
  · rw [etaImaginary,fr,show 2*high-(a:ℝ)=d by dsimp only [high]; ring]
    exact mul_pos d0 (by positivity)
  · rw [etaImaginary,gr,show 2*low-(a:ℝ)= -d by dsimp only [low]; ring]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos d0) (by linarith only [gn])
  · dsimp only [high,low] at fr gr
    linarith only [fr,gr,d0]

end LPPPositiveCMType
#print axioms LPPPositiveCMType.etaExact
#print axioms LPPPositiveCMType.positiveTwo
