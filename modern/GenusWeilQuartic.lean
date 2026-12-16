module
public import RiemannJensen.Dedekind.CompletedZetaAdapter
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
/-! Astra 6.2. The physical field of the literal LPP quartic. -/
namespace GenusWeilQuartic

open Polynomial NumberField NumberField.InfinitePlace
open scoped Polynomial ComplexConjugate

def traceEnd (p : ℕ) : ℤ := 2 * ⌊((14 / 27 : ℝ) * Real.sqrt p - 1) / 2⌋ + 1

def middleEnd (p : ℕ) : ℤ := ⌈-(p : ℝ) / 3⌉

def middleStart (p : ℕ) : ℤ := middleEnd p - 2 * p - 1

def InBox (p : ℕ) (a b : ℤ) : Prop :=
  -(traceEnd p) ≤ a ∧ a ≤ traceEnd p ∧ Odd a ∧ middleStart p ≤ b ∧ b ≤ middleEnd p

def weilPolynomial (p : ℕ) (a b : ℤ) : ℤ[X] :=
  (X^2 + C (p : ℤ))^2 - C a * X * (X^2 + C (p : ℤ)) + C b * X^2

theorem traceEndBounds (p : ℕ) :
    (14/27 : ℝ)*Real.sqrt p - 2 < (traceEnd p : ℝ) ∧
      (traceEnd p : ℝ) ≤ (14/27 : ℝ)*Real.sqrt p := by
  let x := ((14/27 : ℝ)*Real.sqrt p-1)/2
  have f := Int.floor_le x
  have g := Int.lt_floor_add_one x
  simp only [traceEnd, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  change _ < 2 * (⌊x⌋ : ℝ)+1 ∧ 2*(⌊x⌋ : ℝ)+1 ≤ _
  dsimp only [x] at f g
  constructor <;> linarith only [f,g]

theorem middleEndBounds (p : ℕ) :
    -(p : ℝ)/3 ≤ (middleEnd p : ℝ) ∧ (middleEnd p : ℝ) < -(p : ℝ)/3+1 :=
  ⟨Int.le_ceil _,Int.ceil_lt_add_one _⟩

theorem boxReal {p : ℕ} {a b : ℤ} (h : InBox p a b) :
    |(a : ℝ)| ≤ (14/27 : ℝ)*Real.sqrt p ∧
      -(7/3 : ℝ)*p-1 ≤ (b : ℝ) ∧ (b : ℝ) < -(p : ℝ)/3+1 := by
  rcases h with ⟨al,au,_odd,bl,bu⟩
  have al' : -(traceEnd p : ℝ) ≤ (a : ℝ) := by exact_mod_cast al
  have au' : (a : ℝ) ≤ traceEnd p := by exact_mod_cast au
  have bl' : (middleStart p : ℝ) ≤ b := by exact_mod_cast bl
  have bu' : (b : ℝ) ≤ middleEnd p := by exact_mod_cast bu
  simp only [middleStart, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at bl'
  have e := (traceEndBounds p).2
  have m := middleEndBounds p
  exact ⟨abs_le.mpr ⟨by linarith only [al',e],au'.trans e⟩,by linarith only [bl',m.1],
    bu'.trans_lt m.2⟩

theorem monicQuartic (p : ℕ) (a b : ℤ) :
    (weilPolynomial p a b).Monic ∧ (weilPolynomial p a b).natDegree=4 := by
  let lower : ℤ[X] :=
    C (-a)*X^3 + C (b+2*(p:ℤ))*X^2 + C (-a*(p:ℤ))*X + C ((p:ℤ)^2)
  have expn : weilPolynomial p a b = X^4+lower := by
    simp only [weilPolynomial,lower,map_neg,map_mul,map_add,map_pow,map_ofNat]
    ring
  have lowerDegree : lower.natDegree≤3 := by
    dsimp only [lower]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · exact natDegree_C_mul_X_pow_le _ _
        · exact (natDegree_C_mul_X_pow_le _ _).trans (by decide : 2≤3)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  have g : lower.natDegree<(X^4:ℤ[X]).natDegree := by
    simp only [natDegree_pow,natDegree_X]
    omega
  have deg : (weilPolynomial p a b).natDegree=4 := by
    rw [expn,natDegree_add_eq_left_of_natDegree_lt g]
    simp
  refine ⟨?_,deg⟩
  change (weilPolynomial p a b).leadingCoeff=1
  rw [leadingCoeff,deg,expn,coeff_add,coeff_X_pow,ite_eq_left rfl,
    coeff_eq_zero_of_natDegree_lt (show lower.natDegree<4 by omega),add_zero]

theorem noRealRoot {p : ℕ} {a b : ℤ} (large : 8100 ≤ p)
    (box : InBox p a b) (x : ℝ) :
    (x^2+(p:ℝ))^2-(a:ℝ)*x*(x^2+(p:ℝ))+(b:ℝ)*x^2 ≠ 0 := by
  intro realEq
  have pp : (8100:ℝ)≤p := by exact_mod_cast large
  have p0 : (0:ℝ)<p := by linarith only [pp]
  have x0 : x≠0 := by
    intro ex
    rw [ex] at realEq
    norm_num at realEq
    exact p0.ne' (by exact_mod_cast realEq)
  let t := x+(p:ℝ)/x
  have cross : ((p:ℝ)/x)*x=(p:ℝ) := div_mul_cancel₀ _ x0
  have tz : t*x=x^2+(p:ℝ) := by
    dsimp only [t]
    linear_combination cross
  have largeT : 4*(p:ℝ)≤t^2 := by
    dsimp only [t]
    have Sq := sq_nonneg (x-(p:ℝ)/x)
    nlinarith only [cross,Sq]
  have rt := Real.sq_sqrt p0.le
  have small : 2*Real.sqrt p≤|t| := by
    have squared : (2*Real.sqrt p)^2 ≤ |t|^2 := by
      rw [sq_abs,mul_pow,rt]
      linarith only [largeT]
    exact (sq_le_sq₀ (by positivity) (abs_nonneg t)).mp squared
  obtain ⟨ab,bb,_bh⟩ := boxReal box
  have absorb : |(a:ℝ)|≤(7/27:ℝ)*|t| :=
    ab.trans (by linarith only [small])
  have linearCap := mul_le_mul_of_nonneg_right absorb (abs_nonneg t)
  have signCap : (a:ℝ)*t ≤ |(a:ℝ)| * |t| := (le_abs_self _).trans_eq (abs_mul _ _)
  have ql : 0<t^2-(a:ℝ)*t+(b:ℝ) := by
    have squares : |t| * |t| = t^2 := by rw [←pow_two,sq_abs]
    nlinarith only [linearCap,signCap,bb,largeT,pp,squares]
  have z : (t^2-(a:ℝ)*t+(b:ℝ))*x^2=0 := by
    calc
      _ = (t*x)^2-(a:ℝ)*x*(t*x)+(b:ℝ)*x^2 := by ring
      _ = _ := by rw [tz,realEq]
  exact (mul_pos ql (sq_pos_of_ne_zero x0)).ne' z


abbrev Quartic (p : ℕ) (a b : ℤ) : ℚ[X] :=
  (weilPolynomial p a b).map (Int.castRingHom ℚ)

abbrev QuarticField (p : ℕ) (a b : ℤ) := AdjoinRoot (Quartic p a b)

variable {p : ℕ} {a b : ℤ}

instance [Fact (Irreducible (Quartic p a b))] : NumberField (QuarticField p a b) where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.of_basis
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (Quartic p a b)).ne_zero).basis

private theorem rank [Fact (Irreducible (Quartic p a b))] :
    Module.finrank ℚ (QuarticField p a b) = 4 := by
  have irr : Irreducible (Quartic p a b) := Fact.out
  exact (AdjoinRoot.powerBasis irr.ne_zero).finrank.trans
    ((natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (fun x : ℤ => (x : ℚ)))
      (weilPolynomial p a b)).trans (monicQuartic p a b).2)

theorem signature [Fact (Irreducible (Quartic p a b))] (large : 8100 ≤ p) (box : InBox p a b) :
    nrRealPlaces (QuarticField p a b) = 0 ∧ nrComplexPlaces (QuarticField p a b) = 2 := by
  classical
  let K := QuarticField p a b
  let r : K := AdjoinRoot.root (Quartic p a b)
  have noReal (w : InfinitePlace K) (hw : w.IsReal) : False := by
    have eq : ComplexEmbedding.conjugate w.embedding = w.embedding :=
      ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)
    have fixed : conj (w.embedding r) = w.embedding r :=
      RingHom.congr_fun eq r
    have hz : (w.embedding r).im = 0 := Complex.conj_eq_iff_im.mp fixed
    have cast : (((w.embedding r).re : ℝ) : ℂ) = w.embedding r := by
      apply Complex.ext <;> simp [hz]
    let f := w.embedding.toRatAlgHom
    have hr : aeval r (Quartic p a b) = 0 := by
      change aeval (AdjoinRoot.root (Quartic p a b)) (Quartic p a b) = 0
      exact (AdjoinRoot.aeval_eq (f := Quartic p a b) (Quartic p a b)).trans AdjoinRoot.mk_self
    have image : aeval (f r) (Quartic p a b) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hr, map_zero]
    change aeval (w.embedding r) (Quartic p a b) = 0 at image
    rw [← cast] at image
    have expanded :
        (((w.embedding r).re : ℂ)^2+(p:ℂ))^2-
          (a:ℂ)*((w.embedding r).re : ℂ)*(((w.embedding r).re : ℂ)^2+(p:ℂ))+
          (b:ℂ)*((w.embedding r).re : ℂ)^2=0 := by
      simpa [Quartic, weilPolynomial] using image
    exact noRealRoot large box (w.embedding r).re (by exact_mod_cast expanded)
  have nr : nrRealPlaces K = 0 := by
    let : IsEmpty {w : InfinitePlace K // w.IsReal} := ⟨fun w => noReal w.val w.property⟩
    exact Fintype.card_of_isEmpty
  have hs := card_add_two_mul_card_eq_rank K
  change nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ (QuarticField p a b) at hs
  rw [nr, rank (p := p) (a := a) (b := b)] at hs
  refine ⟨nr, ?_⟩
  change nrComplexPlaces K = 2
  omega

theorem log_discriminant [Fact (Irreducible (Quartic p a b))] :
    2 < Real.log (RiemannJensen.dedekindDiscriminantAbs (QuarticField p a b)) := by
  let K := QuarticField p a b
  have h := NumberField.abs_discr_ge (K := K)
    (by rw [show Module.finrank ℚ K = 4 from rank]; decide)
  rw [rank (p := p) (a := a) (b := b)] at h
  have piBound : (9/4 : ℝ) ≤ 3*Real.pi/4 := by linarith [Real.pi_gt_three]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/4) piBound 4
  have low : (9:ℝ) < RiemannJensen.dedekindDiscriminantAbs K := by
    change (9:ℝ) < |(NumberField.discr K : ℝ)|
    exact (by norm_num : (9:ℝ) < (4/9)*(9/4)^4).trans_le
      ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans (by simpa only [Int.cast_abs] using h))
  have e1 : Real.exp 1 < (3:ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have e2 : Real.exp 2 < (9:ℝ) := by
    rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    nlinarith only [e1, Real.exp_pos 1]
  exact (Real.lt_log_iff_exp_lt (by linarith only [low])).2 (e2.trans low)

/-- The actual completed Dedekind zeta function of the literal quartic
has the two complex gamma factors in the half-plane of convergence. -/
theorem completion_product [Fact (Irreducible (Quartic p a b))]
    (large : 8100 ≤ p) (box : InBox p a b) (s : ℂ) (hs : 1 < s.re) :
    RiemannJensen.entireDedekindXi (QuarticField p a b) s =
      s * (s - 1) / 2 *
        (RiemannJensen.dedekindDiscriminantAbs (QuarticField p a b) : ℂ) ^ (s / 2) *
        Complex.Gammaℂ s ^ 2 * NumberField.dedekindZeta (QuarticField p a b) s := by
  obtain ⟨nr, nc⟩ := signature (a := a) (b := b) large box
  simpa only [RiemannJensen.dedekindRealPlaces, RiemannJensen.dedekindComplexPlaces,
    RiemannJensen.dedekindGammaC, RiemannJensen.rawDedekindZeta,
    nr, nc, pow_zero, mul_one] using
    RiemannJensen.entireDedekindXi_eq_product_of_one_lt_re (QuarticField p a b) s hs
end GenusWeilQuartic

#print axioms GenusWeilQuartic.signature
#print axioms GenusWeilQuartic.log_discriminant
