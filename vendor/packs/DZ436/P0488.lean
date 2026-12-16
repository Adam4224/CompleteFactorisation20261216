-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0468
public import DZ436.P0380
public import DZ436.P0460
public import DZ436.P0481
public import DZ436.P0484
public import DZ436.P0407
public import DZ436.P0395
public import DZ436.P0461
public import DZ436.P0417
public import DZ436.P0284
public import DZ436.P0442
public import DZ436.P0372
public import DZ436.P0366
public import DZ436.P0362

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.CompactRadialIntegrability
section








section

noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPCompactGreenRadialIntegrability
open KPMeanZeroWeightedEnergy HyperbolicChart

private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]

private theorem smooth_arch (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff

private theorem smooth_real (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (real d) := by
  apply (contDiff_piLp 2).mpr
  intro j
  rcases j with ⟨i, k⟩
  fin_cases k
  · simpa [real, Function.comp_def] using Complex.reCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using Complex.imCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem smooth_mean (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem derivative_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coordinateDerivative d i k g) x := by
  exact (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem differential_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => differential d g q i k) x := by
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Space d => (Real.exp (q (i,2)) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.contDiffAt.exp)
  fin_cases k
  · simpa [differential] using derivative_smoothAt d g x hg i 2
  · simpa [differential] using he.mul (derivative_smoothAt d g x hg i 0)
  · simpa [differential] using he.mul (derivative_smoothAt d g x hg i 1)

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}

private theorem representative_smoothAt (v : Representative ζ hζ S ρ V T)
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (v.val ∘ arch (KPCuspLogShape.dimension F)) x := by
  have hopen : IsOpen {z : KPArch.Space (KPCuspLogShape.dimension F) |
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} :=
    isOpen_lt continuous_const (smooth_mean _).continuous
  exact (v.smooth.contDiffAt (hopen.mem_nhds hx)).comp x (smooth_arch _).contDiffAt

private theorem chart_smooth : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : KPCuspCharts.Coordinates F =>
      real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p)) :=
  (smooth_real _).comp ((KPCuspCharts.toArch_contDiff F).of_le (by simp))

private theorem chart_height (G : KPCuspCharts.ChartOutput F hF S D)
    (p : KPCuspCharts.Coordinates F) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))) = p.2 := by
  rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]

private theorem cutoff_smoothAt (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rawCutoffUpstairs v η) x := by
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (hη.contDiffAt.comp x ((smooth_mean _).comp (smooth_arch _)).contDiffAt)).mul
      (representative_smoothAt v x hx)

private theorem cutoff_eventually_zero (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ) (x : Space (KPCuspLogShape.dimension F))
    (hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x) ∉ tsupport η) :
    rawCutoffUpstairs v η =ᶠ[nhds x] 0 := by
  have hh := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
    (((smooth_mean _).comp (smooth_arch _)).continuous.continuousAt)
  filter_upwards [hh] with q hq
  change η (KPCuspLogShape.meanHeight _ (arch _ q)) = 0 at hq
  simp [rawCutoffUpstairs, hq]

private theorem differential_zero_of_eventually_zero (d : ℕ)
    (f : Space d → ℂ) (x : Space d) (hf : f =ᶠ[nhds x] 0) :
    differential d f x = 0 := by
  have hh := hf.fderiv_eq (𝕜 := ℝ)
  have hz : fderiv ℝ (0 : Space d → ℂ) x = 0 := congrFun fderiv_zero x
  rw [hz] at hh
  funext i k
  fin_cases k <;> simp [differential, coordinateDerivative, hh]

private theorem cutoffGradientSq_continuousOn (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ContinuousOn (rawCutoffGradientSq v η) {p | T < p.2} := by
  apply continuousOn_of_forall_continuousAt
  intro p hp
  have hv := cutoff_smoothAt v η hη _ (by rwa [chart_height G p])
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro k hk
  exact (((differential_smoothAt _ _ _ hv i k).continuousAt.comp
    (f := fun p : KPCuspCharts.Coordinates F =>
      real _ (KPCuspCharts.toArch F p)) chart_smooth.continuous.continuousAt).norm.pow 2)

private theorem cutoffGradientSq_support (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ) :
    Function.support (rawCutoffGradientSq v η) ⊆ {p | p.2 ∈ tsupport η} := by
  intro p hp
  by_contra hn
  have hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))) ∉ tsupport η := by
    rwa [chart_height G p]
  have hz := differential_zero_of_eventually_zero _ _ _ (cutoff_eventually_zero v η _ hx)
  exact hp (by simp [rawCutoffGradientSq, hz])

namespace CutoffAffine

 def linear (d : ℕ) (a : Fin d → ℂ) : Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun j =>
      ![(a j.1).re * x (j.1,0) - (a j.1).im * x (j.1,1),
        (a j.1).im * x (j.1,0) + (a j.1).re * x (j.1,1), x (j.1,2)] j.2)
    map_add' := by
      intro x y
      ext ⟨i,k⟩
      fin_cases k <;> simp <;> ring
    map_smul' := by
      intro r x
      ext ⟨i,k⟩
      fin_cases k <;> simp <;> ring }
 def translation (d : ℕ) (a b : Fin d → ℂ) : Space d :=
  WithLp.toLp 2 (fun j => ![(b j.1).re, (b j.1).im, Real.log ‖a j.1‖] j.2)
 def affine (d : ℕ) (a b : Fin d → ℂ) (x : Space d) : Space d :=
  linear d a x + translation d a b
private theorem affine_deriv (d : ℕ) (a b : Fin d → ℂ) (x : Space d) :
    HasFDerivAt (affine d a b) (linear d a) x := by
  change HasFDerivAt (fun x => linear d a x + translation d a b) (linear d a) x
  exact (linear d a).hasFDerivAt.add_const (translation d a b)
private theorem linear_basis (d : ℕ) (a : Fin d → ℂ) (i : Fin d) :
    linear d a (coordinateVector d i 0) =
      (a i).re • coordinateVector d i 0 + (a i).im • coordinateVector d i 1 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [linear, coordinateVector] <;> split_ifs <;> simp_all
private theorem linear_basis1 (d : ℕ) (a : Fin d → ℂ) (i : Fin d) :
    linear d a (coordinateVector d i 1) =
      -(a i).im • coordinateVector d i 0 + (a i).re • coordinateVector d i 1 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [linear, coordinateVector] <;> split_ifs <;> simp_all
private theorem linear_basis2 (d : ℕ) (a : Fin d → ℂ) (i : Fin d) :
    linear d a (coordinateVector d i 2) = coordinateVector d i 2 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [linear, coordinateVector]
private theorem norm_rotation (r s : ℝ) (u w : ℂ) :
    ‖(r : ℂ) * u + (s : ℂ) * w‖ ^ 2 +
      ‖-(s : ℂ) * u + (r : ℂ) * w‖ ^ 2 =
      (r ^ 2 + s ^ 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
  ring
private theorem gradient_affine (d : ℕ) (a b : Fin d → ℂ) (ha : ∀ i, a i ≠ 0)
    (f : Space d → ℂ) (x : Space d) (c : ℂ) (hc : ‖c‖ = 1)
    (hf : DifferentiableAt ℝ f x) (hfa : DifferentiableAt ℝ f (affine d a b x))
    (he : (fun y => f (affine d a b y)) =ᶠ[nhds x] (fun y => c * f y)) :
    (∑ i, ∑ k, ‖differential d f (affine d a b x) i k‖ ^ 2) =
      ∑ i, ∑ k, ‖differential d f x i k‖ ^ 2 := by
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hleft := (hfa.hasFDerivAt.comp x (affine_deriv d a b x)).fderiv
  have hright := (hf.hasFDerivAt.const_mul c).fderiv
  change fderiv ℝ (f ∘ affine d a b) x = _ at hd
  rw [hleft, hright] at hd
  apply Finset.sum_congr rfl
  intro i hi
  have h0 := congrArg (fun L : Space d →L[ℝ] ℂ => L (coordinateVector d i 0)) hd
  have h1 := congrArg (fun L : Space d →L[ℝ] ℂ => L (coordinateVector d i 1)) hd
  have h2 := congrArg (fun L : Space d →L[ℝ] ℂ => L (coordinateVector d i 2)) hd
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply, linear_basis, linear_basis1, linear_basis2,
    map_add, map_smul, smul_eq_mul] at h0 h1 h2
  have hz : (affine d a b x) (i,2) = x (i,2) + Real.log ‖a i‖ := rfl
  have hn : (a i).re ^ 2 + (a i).im ^ 2 = ‖a i‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hrot := norm_rotation (a i).re (a i).im
    (coordinateDerivative d i 0 f (affine d a b x))
    (coordinateDerivative d i 1 f (affine d a b x))
  simp only [coordinateDerivative] at hrot
  simp only [Complex.real_smul, Complex.ofReal_neg] at h0 h1
  rw [h0, h1, norm_mul, norm_mul, hc, one_mul, one_mul] at hrot
  simp only [Fin.sum_univ_three, differential, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Fin.reduceFinMk,
    Matrix.head_cons, Matrix.tail_cons, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hz,
    Real.exp_add, Real.exp_log (norm_pos_iff.mpr (ha i))]
  simp only [coordinateDerivative, abs_norm]
  rw [h2, norm_mul, hc, one_mul]
  rw [hn] at hrot
  nlinarith [congrArg (fun t : ℝ => Real.exp (x (i,2)) ^ 2 * t) hrot]
variable {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
private theorem affine_chart (u : D.E) (v : F) (p : KPCuspCharts.Coordinates F) :
    arch (KPCuspLogShape.dimension F)
      (affine (KPCuspLogShape.dimension F) (KPCuspCharts.embedding F (u : Fˣ))
        (KPCuspCharts.embedding F v)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))) =
      KPCuspCharts.toArch F (KPCuspCharts.affine F hF D.E D.integralUnits u v p) := by
  funext i
  apply Prod.ext
  · apply Complex.ext <;> simp [arch, affine, linear, translation, real, KPCuspCharts.toArch,
      KPCuspCharts.affine, Complex.mul_re, Complex.mul_im] <;> ring
  · change p.2 + (p.1.2 : Fin _ → ℝ) i + Real.log ‖KPCuspCharts.embedding F (u : Fˣ) i‖ = _
    rw [show ‖KPCuspCharts.embedding F (u : Fˣ) i‖ =
      (KPCusp.complexPlace F i) (u : Fˣ) from NumberField.InfinitePlace.norm_embedding_eq _ _]
    change p.2 + (p.1.2 : Fin _ → ℝ) i + Real.log ((KPCusp.complexPlace F i) (u : Fˣ)) =
      p.2 + ((p.1.2 : Fin _ → ℝ) i + Real.log ((KPCusp.complexPlace F i) (u : Fˣ)))
    ring
private theorem real_arch (d : ℕ) (x : Space d) : real d (arch d x) = x := by
  ext ⟨i,k⟩
  fin_cases k <;> simp [real, arch]
private theorem action_affine (G : KPCuspCharts.ChartOutput F hF S D) (g : S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F)) (hc : A 1 0 = 0)
    (x : Space (KPCuspLogShape.dimension F)) :
    KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F) (arch _ x) =
      arch _ (affine _ (KPCuspCharts.embedding F (D.ratio g : Fˣ))
        (KPCuspCharts.embedding F (A 0 1 / A 1 1)) x) := by
  obtain ⟨p,hp⟩ := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).surjective (arch _ x)
  change KPCuspCharts.toArch F p = arch _ x at hp
  have hr : real _ (KPCuspCharts.toArch F p) = x := by rw [hp, real_arch]
  rw [← hp, G.actual_action g A hA hc p, ← affine_chart (D.ratio g) (A 0 1 / A 1 1) p, hr]
private theorem height_affine (G : KPCuspCharts.ChartOutput F hF S D) (u : D.E)
    (v : F) (x : Space (KPCuspLogShape.dimension F)) :
    KPCuspLogShape.meanHeight _
      (arch _ (affine _ (KPCuspCharts.embedding F (u : Fˣ)) (KPCuspCharts.embedding F v) x)) =
      KPCuspLogShape.meanHeight _ (arch _ x) := by
  obtain ⟨p,hp⟩ := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).surjective (arch _ x)
  change KPCuspCharts.toArch F p = arch _ x at hp
  have hr : real _ (KPCuspCharts.toArch F p) = x := by rw [hp, real_arch]
  rw [← hr, affine_chart (hF := hF),
    show arch _ (real _ (KPCuspCharts.toArch F p)) = KPCuspCharts.toArch F p by rw [hp, real_arch],
    KPCuspCharts.toArch_meanHeight F G.positive_dimension,
    KPCuspCharts.toArch_meanHeight F G.positive_dimension]
  rfl
end CutoffAffine

theorem cutoffGradientSq_geometry
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ContinuousOn (rawCutoffGradientSq v η) {p | T < p.2} ∧
      Function.support (rawCutoffGradientSq v η) ⊆ {p | p.2 ∈ tsupport η} ∧
      ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
        KPCuspCharts.highRelation F S T p q →
          rawCutoffGradientSq v η p.val = rawCutoffGradientSq v η q.val := by
  refine ⟨cutoffGradientSq_continuousOn G v η hη, cutoffGradientSq_support G v η, ?_⟩
  intro p q hrel
  obtain ⟨s, hs⟩ := hrel
  obtain ⟨A, hA, hc⟩ := D.upper s s.property
  let d := KPCuspLogShape.dimension F
  let a := KPCuspCharts.embedding F (D.ratio s : Fˣ)
  let b := KPCuspCharts.embedding F (A 0 1 / A 1 1)
  let x := real d (KPCuspCharts.toArch F q.val)
  let c : ℂ := KPCuspGenuineMonodromy.chi F ζ hζ (ρ s)
  have hx : T < KPCuspLogShape.meanHeight d (arch d x) := by
    change T < KPCuspLogShape.meanHeight _ (arch _ (real _ (KPCuspCharts.toArch F q.val)))
    rw [chart_height G q.val]
    exact q.property
  have hp : CutoffAffine.affine d a b x = real d (KPCuspCharts.toArch F p.val) := by
    have he := CutoffAffine.action_affine G s A hA hc x
    have harch : arch d x = KPCuspCharts.toArch F q.val := arch_real _ _
    rw [harch] at he
    change KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F)
      (KPCuspCharts.toArch F q.val) = KPCuspCharts.toArch F p.val at hs
    have h := congrArg (real d) (he.symm.trans hs)
    change real d (arch d (CutoffAffine.affine d a b x)) = _ at h
    simpa only [CutoffAffine.real_arch] using h
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    exact (map_ne_zero (KPCusp.complexPlace F i).embedding).mpr (Units.ne_zero _)
  have hunit : ‖c‖ = 1 := by
    apply IsOfFinOrder.norm_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨3, by decide, ?_⟩
    have hr : (ρ s) ^ 3 = 1 := by
      apply Subtype.ext
      exact (mem_rootsOfUnity 3 _).mp (ρ s).property
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun e => (KPCuspGenuineMonodromy.chi F ζ hζ e : ℂ)) hr
  have hf := (cutoff_smoothAt v η hη x hx).differentiableAt (by simp)
  have hfa : DifferentiableAt ℝ (rawCutoffUpstairs v η) (CutoffAffine.affine d a b x) := by
    rw [hp]
    exact (cutoff_smoothAt v η hη _ (by rw [chart_height G p.val]; exact p.property)).differentiableAt (by simp)
  have he : (fun y => rawCutoffUpstairs v η (CutoffAffine.affine d a b y)) =ᶠ[nhds x]
      (fun y => c * rawCutoffUpstairs v η y) := by
    have hopen : IsOpen {y : Space d | T < KPCuspLogShape.meanHeight d (arch d y)} :=
      isOpen_lt continuous_const (((smooth_mean _).comp (smooth_arch _)).continuous)
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hheight := CutoffAffine.height_affine G (D.ratio s) (A 0 1 / A 1 1) y
    have haction := CutoffAffine.action_affine G s A hA hc y
    dsimp only [rawCutoffUpstairs]
    change (η (KPCuspLogShape.meanHeight d (arch d (CutoffAffine.affine d a b y))) : ℂ) *
      v.val (arch d (CutoffAffine.affine d a b y)) =
        c * ((η (KPCuspLogShape.meanHeight d (arch d y)) : ℂ) * v.val (arch d y))
    rw [hheight, ← haction, v.equivariant s (arch d y) hy]
    ring
  have hh := CutoffAffine.gradient_affine d a b ha (rawCutoffUpstairs v η) x c hunit hf hfa he
  rw [hp] at hh
  exact hh

end DedekindZetaZeroFree.KPCompactGreenRadialIntegrability

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPCompactGreen
open KPMeanZeroWeightedEnergy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}

def cutoffUpstairs (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (x : HyperbolicChart.Space (KPCuspLogShape.dimension F)) : ℂ :=
  (η (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
    (arch (KPCuspLogShape.dimension F) x)) : ℂ) *
      v.val (arch (KPCuspLogShape.dimension F) x)

def cutoffGradientSq (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (p : KPCuspCharts.Coordinates F) : ℝ :=
  let w := HyperbolicChart.differential (KPCuspLogShape.dimension F)
    (cutoffUpstairs v η)
    (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))
  ∑ i, ∑ k, ‖w i k‖ ^ 2

def weightedGreenDensity (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (p : KPCuspCharts.Coordinates F) : ℝ :=
  let x := real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p)
  (HyperbolicChart.pairing (KPCuspLogShape.dimension F)
    (HyperbolicChart.differential (KPCuspLogShape.dimension F)
      (cutoffUpstairs v (fun t => η t ^ 2)) x)
    (HyperbolicChart.differential (KPCuspLogShape.dimension F)
      (v.val ∘ arch (KPCuspLogShape.dimension F)) x)).re

theorem radialMeasure_locallyFinite (d : ℕ) : IsLocallyFiniteMeasure (KPCuspCharts.radialMeasure d) := by
  apply IsLocallyFiniteMeasure.withDensity_ofReal
  fun_prop

theorem fundamentalDomain_finiteMeasure (G : KPCuspCharts.ChartOutput F hF S D) :
    IsFiniteMeasure ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := by
  letI := G.finite_sectionMeasure
  constructor
  have h := measure_lt_top G.sectionMeasure Set.univ
  rw [G.sectionMeasure_formula,
    Measure.map_apply measurable_quotient_mk'' MeasurableSet.univ] at h
  simpa using h

theorem compact_radial_slab_finiteMeasure (G : KPCuspCharts.ChartOutput F hF S D)
    {K : Set ℝ} (hK : IsCompact K) :
    IsFiniteMeasure ((chartMeasure G).restrict {p | p.2 ∈ K}) := by
  letI := G.haar_shapeMeasure
  letI := radialMeasure_locallyFinite (KPCuspLogShape.dimension F)
  letI := fundamentalDomain_finiteMeasure G
  have hrad : IsFiniteMeasure ((KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)).restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))⟩
  letI := hrad
  have hm : ((chartMeasure G).restrict {p | p.2 ∈ K}) =
      ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain).prod
        ((KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)).restrict K) := by
    rw [chartMeasure, Measure.restrict_restrict
      (show MeasurableSet {p : KPCuspCharts.Coordinates F | p.2 ∈ K} from
        measurable_snd hK.measurableSet), Measure.prod_restrict]
    congr 1
    ext p
    simp [and_comm]
  rw [hm]
  infer_instance

theorem integrable_of_radial_bound (G : KPCuspCharts.ChartOutput F hF S D)
    {E : Type*} [NormedAddCommGroup E]
    {K : Set ℝ} (hK : IsCompact K) {f : KPCuspCharts.Coordinates F → E}
    (hf : AEStronglyMeasurable f (chartMeasure G))
    (hsupport : Function.support f ⊆ {p | p.2 ∈ K})
    (C : ℝ) (hbound : ∀ p : KPCuspCharts.Coordinates F, p.2 ∈ K → ‖f p‖ ≤ C) :
    Integrable f (chartMeasure G) := by
  apply (integrableOn_iff_integrable_of_support_subset hsupport).mp
  letI := compact_radial_slab_finiteMeasure G hK
  refine ⟨hf.restrict, HasFiniteIntegral.of_bounded (C := C) ?_⟩
  filter_upwards [ae_restrict_mem (measurable_snd hK.measurableSet)] with p hp
  exact hbound p hp

theorem integrable_of_radial_descent (G : KPCuspCharts.ChartOutput F hF S D)
    {E : Type*} [NormedAddCommGroup E]
    {K : Set ℝ} (hK : IsCompact K) {f : KPCuspCharts.Coordinates F → E}
    (hf : AEStronglyMeasurable f (chartMeasure G))
    (hsupport : Function.support f ⊆ {p | p.2 ∈ K})
    (d : KPCuspCharts.CrossQuotient F S × ℝ → E)
    (hd : ContinuousOn d (Set.univ ×ˢ K))
    (heq : ∀ p : KPCuspCharts.Coordinates F, p.2 ∈ K →
      f p = d (Quotient.mk _ p.1, p.2)) :
    Integrable f (chartMeasure G) := by
  letI := G.compact_cross
  obtain ⟨C, hC⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn hd
  apply integrable_of_radial_bound G hK hf hsupport C
  intro p hp
  rw [heq p hp]
  exact hC _ ⟨Set.mem_univ _, hp⟩

theorem integrable_of_continuous_radial_descent (G : KPCuspCharts.ChartOutput F hF S D)
    {K : Set ℝ} (hK : IsCompact K) {f : KPCuspCharts.Coordinates F → ℝ}
    (hf : Continuous f)
    (hsupport : Function.support f ⊆ {p | p.2 ∈ K})
    (d : KPCuspCharts.CrossQuotient F S × ℝ → ℝ)
    (hd : ContinuousOn d (Set.univ ×ˢ K))
    (heq : ∀ p : KPCuspCharts.Coordinates F, p.2 ∈ K →
      f p = d (Quotient.mk _ p.1, p.2)) :
    Integrable f (chartMeasure G) := by
  exact integrable_of_radial_descent G hK hf.aestronglyMeasurable hsupport d hd heq

theorem integrable_of_high_orbit_invariant
    (G : KPCuspCharts.ChartOutput F hF S D)
    {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {K : Set ℝ} (hK : IsCompact K) (hKT : K ⊆ Set.Ioi T)
    {f : KPCuspCharts.Coordinates F → E}
    (hf : AEStronglyMeasurable f (chartMeasure G))
    (hcont : ContinuousOn f {p | T < p.2})
    (hsupport : Function.support f ⊆ {p | p.2 ∈ K})
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q → f p.val = f q.val) :
    Integrable f (chartMeasure G) := by
  let d : KPCuspCharts.HighQuotient F S T → E :=
    Quotient.lift (fun p => f p.val) hinv
  have hd : Continuous d := by
    apply Continuous.quotient_lift
    exact hcont.restrict
  let j : K → Set.Ioi T := fun t => ⟨t.val, hKT t.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let g : KPCuspCharts.CrossQuotient F S × K → E :=
    fun p => d (G.highPresentation T (p.1, j p.2))
  have hg : Continuous g := hd.comp ((G.highPresentation T).continuous.comp
    (continuous_fst.prodMk (hj.comp continuous_snd)))
  letI := G.compact_cross
  letI := isCompact_iff_compactSpace.mp hK
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  apply integrable_of_radial_bound G hK hf hsupport C
  intro p hp
  have hx := hC (Quotient.mk _ p.1, ⟨p.2, hp⟩) (Set.mem_univ _)
  simpa [g, j, G.highPresentation_formula, d] using hx

theorem continuous_of_high_radial_support
    {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {K : Set ℝ} (hK : IsClosed K) (hKT : K ⊆ Set.Ioi T)
    {f : KPCuspCharts.Coordinates F → E}
    (hcont : ContinuousOn f {p | T < p.2})
    (hsupport : Function.support f ⊆ {p | p.2 ∈ K}) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : T < p.2
  · exact hcont.continuousAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hp)
  · have hpK : p ∉ {p : KPCuspCharts.Coordinates F | p.2 ∈ K} :=
      fun h => hp (hKT h)
    have hn : {p : KPCuspCharts.Coordinates F | p.2 ∉ K} ∈ nhds p :=
      ((hK.preimage continuous_snd).isOpen_compl).mem_nhds hpK
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    have hzero : f q = 0 := by
      by_contra hh
      exact hq (hsupport hh)
    exact hzero

theorem integrable_of_continuous_high_orbit_invariant
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} {K : Set ℝ} (hK : IsCompact K) (hKT : K ⊆ Set.Ioi T)
    {f : KPCuspCharts.Coordinates F → ℝ}
    (hcont : ContinuousOn f {p | T < p.2})
    (hsupport : Function.support f ⊆ {p | p.2 ∈ K})
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q → f p.val = f q.val) :
    Integrable f (chartMeasure G) := by
  apply integrable_of_high_orbit_invariant G hK hKT
    (continuous_of_high_radial_support hK.isClosed hKT hcont hsupport).aestronglyMeasurable
    hcont hsupport hinv

private theorem character_norm (ε : rootsOfUnity 3 F) :
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨3, by decide, ?_⟩
  have hp : ε ^ 3 = 1 := by
    apply Subtype.ext
    exact (mem_rootsOfUnity 3 _).mp ε.property
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun x => (KPCuspGenuineMonodromy.chi F ζ hζ x : ℂ)) hp

theorem scalar_continuousOn (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) :
    ContinuousOn v.scalar {p | T < p.2} := by
  apply v.smooth.continuousOn.comp (KPCuspCharts.toArch_contDiff F).continuous.continuousOn
  intro p hp
  change T < KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F p)
  rwa [KPCuspCharts.toArch_meanHeight F G.positive_dimension]

theorem highRelation_radial_eq (G : KPCuspCharts.ChartOutput F hF S D)
    {p q : {p : KPCuspCharts.Coordinates F // T < p.2}}
    (hrel : KPCuspCharts.highRelation F S T p q) : p.val.2 = q.val.2 := by
  have h : (G.highPresentation T) (Quotient.mk _ p.val.1, ⟨p.val.2, p.property⟩) =
      (G.highPresentation T) (Quotient.mk _ q.val.1, ⟨q.val.2, q.property⟩) := by
    rw [G.highPresentation_formula, G.highPresentation_formula]
    exact Quotient.sound hrel
  exact congrArg (fun x => (x.2 : ℝ)) ((G.highPresentation T).injective h)

theorem scalar_norm_high_orbit_invariant (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T)
    {p q : {p : KPCuspCharts.Coordinates F // T < p.2}}
    (hrel : KPCuspCharts.highRelation F S T p q) : ‖v.scalar p.val‖ = ‖v.scalar q.val‖ := by
  change MulAction.orbitRel S (KPArch.Space _) (KPCuspCharts.toArch F p.val)
    (KPCuspCharts.toArch F q.val) at hrel
  obtain ⟨s, hs⟩ := hrel
  change KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) (KPCuspCharts.toArch F q.val) =
    KPCuspCharts.toArch F p.val at hs
  have heq := v.equivariant s (KPCuspCharts.toArch F q.val) (by
    rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact q.property)
  rw [hs] at heq
  simpa only [Representative.scalar, norm_mul, character_norm, one_mul] using congrArg norm heq

theorem compact_scalar_density_integrable
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T)
    {K : Set ℝ} (hK : IsCompact K) (hKT : K ⊆ Set.Ioi T)
    (a : ℝ → ℝ) (ha : Continuous a) (hs : Function.support a ⊆ K) :
    Integrable (fun p => a p.2 * ‖v.scalar p‖ ^ 2) (chartMeasure G) := by
  apply integrable_of_continuous_high_orbit_invariant G hK hKT
  · exact (ha.comp continuous_snd).continuousOn.mul ((scalar_continuousOn G v).norm.pow 2)
  · intro p hp
    apply hs
    intro hzero
    exact hp (by simp [hzero])
  · intro p q hrel
    rw [highRelation_radial_eq G hrel, scalar_norm_high_orbit_invariant G v hrel]

theorem compact_radial_scalar_densities_integrable
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) :
    Integrable (fun p => deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) (chartMeasure G) ∧
    Integrable (fun p => Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2)
      (chartMeasure G) := by
  constructor
  · apply compact_scalar_density_integrable G v hη.2.1 hη.2.2
      (fun t => deriv η t ^ 2) ((hη.1.continuous_deriv (by simp)).pow 2)
    intro t ht
    apply support_deriv_subset
    intro hz
    exact ht (by simp [hz])
  · apply compact_scalar_density_integrable G v hη.2.1 hη.2.2
      (fun t => Real.exp (2 * t) * η t ^ 2)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hη.1.continuous.pow 2))
    intro t ht
    apply subset_tsupport η
    intro hz
    exact ht (by simp [hz])
namespace DensityContinuity
open HyperbolicChart

private theorem smooth_arch (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff
private theorem smooth_real (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (real d) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  rintro ⟨i,k⟩
  fin_cases k <;> simp only [real, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · exact Complex.reCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ _ i))
  · exact Complex.imCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ _ i))
  · exact contDiff_snd.comp (contDiff_apply ℝ _ i)
private theorem continuous_height (d : ℕ) : Continuous (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  exact (continuous_finsetSum _ (fun i _ => (continuous_apply i).snd)).div_const _
private theorem derivative_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coordinateDerivative d i k g) x :=
  (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
private theorem differential_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => differential d g q i k) x := by
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Space d => (Real.exp (q (i, 2)) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.contDiffAt.exp)
  fin_cases k
  · simpa [differential] using derivative_smoothAt d g x hg i 2
  · simpa [differential] using he.mul (derivative_smoothAt d g x hg i 0)
  · simpa [differential] using he.mul (derivative_smoothAt d g x hg i 1)
private theorem laplacian_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (laplacian d g) x := by
  unfold laplacian
  apply ContDiffAt.sum
  intro i hi
  have h (k : Fin 3) := derivative_smoothAt d g x hg i k
  have hh (k : Fin 3) := derivative_smoothAt d _ x (h k) i k
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Space d => (Real.exp (2 * q (i, 2)) : ℂ)) x := by
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    exact (contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.contDiffAt).exp
  exact ((hh 2).neg.add (contDiffAt_const.mul (h 2))).sub (he.mul ((hh 0).add (hh 1)))
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}
private theorem representative_smoothAt (v : Representative ζ hζ S ρ V T)
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (v.val ∘ arch (KPCuspLogShape.dimension F)) x := by
  have hopen : IsOpen {z : KPArch.Space (KPCuspLogShape.dimension F) |
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} :=
    isOpen_lt continuous_const (continuous_height _)
  exact (v.smooth.contDiffAt (hopen.mem_nhds hx)).comp x (smooth_arch _).contDiffAt
private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]
theorem gradientSq_continuousOn_high (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) :
    ContinuousOn v.gradientSq {p : KPCuspCharts.Coordinates F | T < p.2} := by
  intro p hp
  have hv := representative_smoothAt v (real _ (KPCuspCharts.toArch F p)) (by
    rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact hp)
  apply ContinuousAt.continuousWithinAt
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro k hk
  have hc := ((differential_smoothAt _ _ _ hv i k).continuousAt.comp
    (smooth_real _).continuous.continuousAt).comp (KPCuspCharts.toArch_contDiff F).continuous.continuousAt
  exact hc.norm.pow 2
theorem laplacian_continuousOn_high (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) :
    ContinuousOn v.laplacian {p : KPCuspCharts.Coordinates F | T < p.2} := by
  intro p hp
  have hv := representative_smoothAt v (real _ (KPCuspCharts.toArch F p)) (by
    rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact hp)
  have hc := ((laplacian_smoothAt _ _ _ hv).continuousAt.comp
    (smooth_real _).continuous.continuousAt).comp (KPCuspCharts.toArch_contDiff F).continuous.continuousAt
  exact hc.continuousWithinAt
private theorem smooth_height (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
    (fun x : Space d => KPCuspLogShape.meanHeight d (arch d x)) := by
  unfold KPCuspLogShape.meanHeight arch
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff
private theorem cutoff_smoothAt (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (cutoffUpstairs v η) x := by
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (hη.contDiffAt.comp x (smooth_height _).contDiffAt)).mul
    (representative_smoothAt v x hx)
theorem cutoffGradientSq_continuousOn_high (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ContinuousOn (cutoffGradientSq v η) {p : KPCuspCharts.Coordinates F | T < p.2} := by
  intro p hp
  have hv := cutoff_smoothAt v η hη (real _ (KPCuspCharts.toArch F p)) (by
    rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact hp)
  apply ContinuousAt.continuousWithinAt
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro k hk
  have hc := ((differential_smoothAt _ _ _ hv i k).continuousAt.comp
    (smooth_real _).continuous.continuousAt).comp (KPCuspCharts.toArch_contDiff F).continuous.continuousAt
  exact hc.norm.pow 2
theorem weightedGreenDensity_continuousOn_high (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ContinuousOn (weightedGreenDensity v η) {p : KPCuspCharts.Coordinates F | T < p.2} := by
  intro p hp
  have hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch _ (real _ (KPCuspCharts.toArch F p))) := by
    rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact hp
  have hv := representative_smoothAt v _ hx
  have hcut := cutoff_smoothAt v (fun t => η t ^ 2) (hη.pow 2) _ hx
  apply ContinuousAt.continuousWithinAt
  apply Complex.continuous_re.continuousAt.comp
  unfold pairing
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro k hk
  have hc := ((differential_smoothAt _ _ _ hcut i k).continuousAt.comp
    (smooth_real _).continuous.continuousAt).comp (KPCuspCharts.toArch_contDiff F).continuous.continuousAt
  have hv' := ((differential_smoothAt _ _ _ hv i k).continuousAt.comp
    (smooth_real _).continuous.continuousAt).comp (KPCuspCharts.toArch_contDiff F).continuous.continuousAt
  exact hc.star.mul hv'

private theorem cutoff_eventually_zero (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ) (x : Space (KPCuspLogShape.dimension F))
    (hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x) ∉ tsupport η) :
    cutoffUpstairs v η =ᶠ[nhds x] 0 := by
  have hh := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
    (smooth_height _).continuous.continuousAt
  filter_upwards [hh] with q hq
  change η (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
    (arch (KPCuspLogShape.dimension F) q)) = 0 at hq
  simp [cutoffUpstairs, hq]
private theorem cutoff_differential_zero (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ) (x : Space (KPCuspLogShape.dimension F))
    (hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x) ∉ tsupport η) :
    differential (KPCuspLogShape.dimension F) (cutoffUpstairs v η) x = 0 := by
  have hh := (cutoff_eventually_zero v η x hx).fderiv_eq (𝕜 := ℝ)
  have hz : fderiv ℝ (0 : Space (KPCuspLogShape.dimension F) → ℂ) x = 0 := congrFun fderiv_zero x
  rw [hz] at hh
  funext i k
  fin_cases k <;> simp [differential, coordinateDerivative, hh]
theorem cutoffGradientSq_support_radial (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ) :
    Function.support (cutoffGradientSq v η) ⊆ {p : KPCuspCharts.Coordinates F | p.2 ∈ tsupport η} := by
  intro p hp
  by_contra hh
  have hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch _ (real _ (KPCuspCharts.toArch F p))) ∉ tsupport η := by
    simpa only [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension, Set.mem_setOf_eq] using hh
  exact hp (by simp [cutoffGradientSq, cutoff_differential_zero v η _ hx])
theorem weightedGreenDensity_support_radial (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ) :
    Function.support (weightedGreenDensity v η) ⊆ {p : KPCuspCharts.Coordinates F | p.2 ∈ tsupport η} := by
  intro p hp
  by_contra hh
  have hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch _ (real _ (KPCuspCharts.toArch F p))) ∉ tsupport (fun t => η t ^ 2) := by
    intro hmem
    apply hh
    have hh' := tsupport_comp_subset (g := fun x : ℝ => x ^ 2) (by simp) η hmem
    simpa only [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension, Set.mem_setOf_eq] using hh'
  exact hp (by simp [weightedGreenDensity, cutoff_differential_zero v (fun t => η t ^ 2) _ hx, pairing])
theorem weighted_gradient_support_radial (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ) :
    Function.support (fun p : KPCuspCharts.Coordinates F => η p.2 ^ 2 * v.gradientSq p) ⊆
      {p : KPCuspCharts.Coordinates F | p.2 ∈ tsupport η} := by
  intro p hp
  apply subset_tsupport η
  intro hz
  exact hp (by simp [hz])
theorem weighted_laplacian_support_radial (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ) :
    Function.support (fun p : KPCuspCharts.Coordinates F => η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re) ⊆
      {p : KPCuspCharts.Coordinates F | p.2 ∈ tsupport η} := by
  intro p hp
  apply subset_tsupport η
  intro hz
  exact hp (by simp [hz])

end DensityContinuity

theorem compact_radial_densities_integrable
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) :
    Integrable (fun p => η p.2 ^ 2 * v.gradientSq p) (chartMeasure G) ∧
    Integrable (fun p => deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) (chartMeasure G) ∧
    Integrable (fun p => Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2)
      (chartMeasure G) ∧
    Integrable (fun p => η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re)
      (chartMeasure G) ∧
    Integrable (cutoffGradientSq v η) (chartMeasure G) ∧
    Integrable (weightedGreenDensity v η) (chartMeasure G) := by
  obtain ⟨hscalar, hpotential⟩ := compact_radial_scalar_densities_integrable G v η hη
  obtain ⟨hgradCont, hgradInv⟩ :=
    KPCompactGreenRadialIntegrability.gradientSq_continuousOn_and_invariant G v
  obtain ⟨hlapCont, hlapInv⟩ :=
    KPCompactGreenRadialIntegrability.scalar_laplacian_continuousOn_and_invariant G v
  obtain ⟨hcutCont, hcutSupport, hcutInv⟩ :=
    KPCompactGreenRadialIntegrability.cutoffGradientSq_geometry G v η hη.1
  obtain ⟨hgreenCont, hgreenSupport, hgreenInv⟩ :=
    KPCompactGreenRadialIntegrability.weightedGreenDensity_geometry G v η hη.1
  refine ⟨?_, hscalar, hpotential, ?_, ?_, ?_⟩
  · apply integrable_of_continuous_high_orbit_invariant G hη.2.1 hη.2.2
    · exact ((hη.1.continuous.comp continuous_snd).pow 2).continuousOn.mul hgradCont
    · intro p hp
      apply subset_tsupport η
      intro hz
      exact hp (by simp [hz])
    · intro p q hrel
      rw [highRelation_radial_eq G hrel, hgradInv p q hrel]
  · apply integrable_of_continuous_high_orbit_invariant G hη.2.1 hη.2.2
    · exact ((hη.1.continuous.comp continuous_snd).pow 2).continuousOn.mul hlapCont
    · intro p hp
      apply subset_tsupport η
      intro hz
      exact hp (by simp [hz])
    · intro p q hrel
      rw [highRelation_radial_eq G hrel, hlapInv p q hrel]
  · exact integrable_of_continuous_high_orbit_invariant G hη.2.1 hη.2.2
      hcutCont hcutSupport hcutInv
  · exact integrable_of_continuous_high_orbit_invariant G hη.2.1 hη.2.2
      hgreenCont hgreenSupport hgreenInv

end DedekindZetaZeroFree.KPCompactGreen

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Cubic.ArchimedeanDiagonalCovariance
section








noncomputable section
open scoped Classical NumberField BigOperators NNReal
open NumberField

namespace DedekindZetaZeroFree.KPContFlatArchDiagonalMultiplier

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def aInfinity (u : InfinitePlace F → ℝ) : KPGlobalTorusFunctionData.E F ζ hζ :=
  KPGlobalTorusFunctionData.torusArchChart F ζ hζ
    (fun v => (Real.exp (u v) : ℂ))

theorem aInfinity_finite_component (u : InfinitePlace F → ℝ)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ
      (fun v => (Real.exp (u v) : ℂ)) (Sum.inr q) = 1 := rfl

 def archUnit (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : w.Completionˣ :=
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)
  if h : z w = 0 then 1 else Units.mk0 (e.symm (z w))
    (by exact fun h0 => h (by simpa using congrArg e h0))

 def archIdele (z : InfinitePlace F → ℂ) : KPGlobalTorusFunctionData.Ideles F where
  val := (fun w => (archUnit F ζ hζ z w).val, 1)
  inv := (fun w => (archUnit F ζ hζ z w).inv, 1)
  val_inv := by
    apply Prod.ext
    · funext w; exact (archUnit F ζ hζ z w).val_inv
    · exact one_mul _
  inv_val := by
    apply Prod.ext
    · funext w; exact (archUnit F ζ hζ z w).inv_val
    · exact one_mul _

private theorem arch_eval (z : InfinitePlace F → ℂ) (v : KPHilbert.Place F) :
    KPGlobalCubicIdelePairing.ideleEval F v (archIdele F ζ hζ z) =
      (match v with | Sum.inl w => archUnit F ζ hζ z w | Sum.inr q => 1) := by
  cases v with
  | inl w => apply Units.ext; rfl
  | inr q => apply Units.ext; rfl

private theorem arch_cube (z : InfinitePlace F → ℂ) :
    archIdele F ζ hζ z ∈ CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) := by
  apply (QuotientGroup.eq_one_iff _).mp
  apply KPGlobalCubicIdelePairing.classComparison_injective F
  rw [map_one]
  apply RestrictedProduct.ext
  intro v
  change KPGlobalCubicIdelePairing.localClass F v
    (KPGlobalCubicIdelePairing.ideleEval F v (archIdele F ζ hζ z)) = 1
  cases v with
  | inl w =>
    letI := KPGlobalCubicIdelePairing.local_complex_trivial F w
    exact Subsingleton.elim _ _
  | inr q => rw [arch_eval]; exact map_one _

private theorem arch_tuple (z : InfinitePlace F → ℂ) :
    KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ (archIdele F ζ hζ z) =
      KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ z := by
  apply RestrictedProduct.ext
  intro v
  change KPStandardLocalRootLifts.A F ζ hζ v
    (KPGlobalCubicIdelePairing.ideleEval F v (archIdele F ζ hζ z)) = _
  rw [arch_eval]
  cases v with
  | inl w => rfl
  | inr q => exact KPStandardLocalRootLifts.A_one F ζ hζ (Sum.inr q)

private theorem arch_center (z : InfinitePlace F → ℂ) :
    ∃ c : KPGlobalCenterRationalCharacter.Z F ζ hζ,
      c.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z ∧
      KPGlobalCenterRationalCharacter.omegaA F ζ hζ c =
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ c.val) := by
  let y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) :=
    ⟨archIdele F ζ hζ z, arch_cube F ζ hζ z⟩
  let c := KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y
  have hc : c.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z := by
    apply Subtype.ext
    rw [KPGlobalCenterRationalCharacter.cubeLift_formula]
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
        (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ (archIdele F ζ hζ z))) = _
    rw [arch_tuple]
    rfl
  refine ⟨c, hc, ?_⟩
  have ho := KPGlobalCenterRationalCharacter.omegaA_cube F ζ hζ y
  have hn := KPGlobalCenterRationalCharacter.omegaA_norm F ζ hζ c
  have hp (u : (ℝ≥0)ˣ) :
      ‖((KPGlobalCenterRationalCharacter.positiveComplex u : ℂˣ) : ℂ)‖ = ((u : ℝ≥0) : ℝ) := by
    change ‖(((u : ℝ≥0) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [ho, hp] at hn
  have hu : KPGlobalCenterRationalCharacter.sixthPower
      (KPGlobalTorusFunctionData.ideleAbs F y.val) =
      KPGlobalCenterRationalCharacter.nu F ζ hζ c.val := by
    apply Units.ext
    exact NNReal.eq hn
  exact ho.trans (congrArg KPGlobalCenterRationalCharacter.positiveComplex hu)

theorem aInfinity_mem_center (u : InfinitePlace F → ℝ) :
    aInfinity F ζ hζ u ∈ KPGlobalCenterRationalCharacter.Z F ζ hζ := by
  obtain ⟨c, hc, -⟩ := arch_center F ζ hζ (fun v => (Real.exp (u v) : ℂ))
  have ha : aInfinity F ζ hζ u = (c : KPGlobalTorusFunctionData.E F ζ hζ) := by
    change KPGlobalTorusFunctionData.torusArchChart F ζ hζ
      (fun v => (Real.exp (u v) : ℂ)) = (c : KPGlobalTorusFunctionData.E F ζ hζ)
    exact hc.symm
  rw [ha]
  exact c.property

theorem aInfinity_mem_rational (u : InfinitePlace F → ℝ) :
    aInfinity F ζ hζ u ∈ KPGlobalCenterRationalCharacter.R F ζ hζ :=
  Subgroup.mem_sup_right (aInfinity_mem_center F ζ hζ u)

theorem aInfinity_mem_source (s : ℂ) (u : InfinitePlace F → ℝ) :
    aInfinity F ζ hζ u ∈
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H :=
  aInfinity_mem_rational F ζ hζ u

def sourceElement (s : ℂ) (u : InfinitePlace F → ℝ) :
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H :=
  ⟨aInfinity F ζ hζ u, aInfinity_mem_source F ζ hζ s u⟩

theorem aInfinity_delta (u : InfinitePlace F → ℝ) :
    ((KPGlobalTorusFunctionData.delta F ζ hζ (aInfinity F ζ hζ u) : ℝ≥0) : ℝ) =
      Real.exp (2 * ∑ v, u v) := by
  have hz : (fun v => (Real.exp (u v) : ℂ)) ∈ KPGlobalTorusFunctionData.torusArchDomain F := by
    intro w
    simp only [KPGlobalTorusFunctionData.torusArchDomain, Set.mem_setOf_eq]
    exact_mod_cast (Real.exp_ne_zero (u w))
  have h := KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula
    F ζ hζ (fun v => (Real.exp (u v) : ℂ)) hz
  have h1 : ∀ w : InfinitePlace F,
      ‖((Real.exp (u w) : ℝ) : ℂ)‖ ^ 2 = Real.exp (2 * u w) := by
    intro w
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    norm_num
  calc ((KPGlobalTorusFunctionData.delta F ζ hζ (aInfinity F ζ hζ u) : ℝ≥0) : ℝ)
      = ∏ w : InfinitePlace F, ‖((Real.exp (u w) : ℝ) : ℂ)‖ ^ 2 := h
    _ = ∏ w : InfinitePlace F, Real.exp (2 * u w) := Finset.prod_congr rfl (fun w _ => h1 w)
    _ = Real.exp (∑ w : InfinitePlace F, 2 * u w) :=
        (Real.exp_sum Finset.univ (fun w => 2 * u w)).symm
    _ = Real.exp (2 * ∑ w : InfinitePlace F, u w) := by rw [← Finset.mul_sum]

private theorem nu_arch (u : InfinitePlace F → ℝ) :
    ((KPGlobalCenterRationalCharacter.nu F ζ hζ (aInfinity F ζ hζ u) : ℝ≥0) : ℝ) =
      Real.exp ((1 / 6 : ℝ) * (2 * ∑ v, u v)) := by
  have hδ := aInfinity_delta F ζ hζ u
  have h6 : ((KPGlobalCenterRationalCharacter.nu F ζ hζ (aInfinity F ζ hζ u) : ℝ≥0) : ℝ) =
      (((KPGlobalTorusFunctionData.delta F ζ hζ (aInfinity F ζ hζ u) : ℝ≥0) : ℝ)) ^
        (1 / 6 : ℝ) := by
    simp only [KPGlobalCenterRationalCharacter.nu, MonoidHom.comp_apply,
      KPGlobalCenterRationalCharacter.sixthPower, Units.coe_map, NNReal.rpowMonoidHom_apply,
      NNReal.coe_rpow]
  rw [h6, hδ, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

theorem source_character (s : ℂ) (u : InfinitePlace F → ℝ) :
    ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character
      (sourceElement F ζ hζ s u) : ℂ) =
        Complex.exp (((1 : ℂ) / 6 + s) * ((2 * ∑ v, u v : ℝ) : ℂ)) := by
  obtain ⟨c, hc, hχc⟩ := arch_center F ζ hζ (fun v => (Real.exp (u v) : ℂ))
  have hcE : c.val = aInfinity F ζ hζ u := hc
  have hR : aInfinity F ζ hζ u ∈ KPGlobalCenterRationalCharacter.R F ζ hζ :=
    aInfinity_mem_rational F ζ hζ u
  have hsplit : ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character
      (sourceElement F ζ hζ s u) : ℂ) =
      ((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
        ⟨aInfinity F ζ hζ u, hR⟩ : ℂˣ) : ℂ) *
      ((KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
        (aInfinity F ζ hζ u) : ℂˣ) : ℂ) := rfl
  rw [hsplit]
  have hlam : KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
      ⟨aInfinity F ζ hζ u, hR⟩ = KPGlobalCenterRationalCharacter.omegaA F ζ hζ c :=
    KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ _ 1 c
      (by rw [map_one, one_mul]; exact hc)
  rw [hlam, hχc]
  have hpc : ((KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.nu F ζ hζ c.val) : ℂˣ) : ℂ) =
      (((KPGlobalCenterRationalCharacter.nu F ζ hζ c.val : ℝ≥0) : ℝ) : ℂ) := rfl
  have hnu : ((KPGlobalCenterRationalCharacter.nu F ζ hζ c.val : ℝ≥0) : ℝ) =
      Real.exp ((1 / 6 : ℝ) * (2 * ∑ v, u v)) := by
    rw [hcE]; exact nu_arch F ζ hζ u
  have hnuC : (((KPGlobalCenterRationalCharacter.nu F ζ hζ c.val : ℝ≥0) : ℝ) : ℂ) =
      Complex.exp (((1 : ℂ) / 6) * ((2 * ∑ v, u v : ℝ) : ℂ)) := by
    rw [hnu, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hnormc : ((KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
      (aInfinity F ζ hζ u) : ℂˣ) : ℂ) =
      Complex.exp (s * ((2 * ∑ v, u v : ℝ) : ℂ)) := by
    have hp : ((KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
        (aInfinity F ζ hζ u) : ℂˣ) : ℂ) =
        KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s (aInfinity F ζ hζ u) := rfl
    rw [hp, KPGlobalTorusBorelTwistCompatibility.normPower, aInfinity_delta, Real.log_exp]
  rw [hpc, hnuC, hnormc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem flatR_covariance (s : ℂ) (u : InfinitePlace F → ℝ)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (KPContFlatSourceRecipe.flatR F ζ hζ s f).val
      ((aInfinity F ζ hζ u).val * g) =
        Complex.exp (((4 : ℂ) / 3 + 2 * s) * ((∑ v, u v : ℝ) : ℂ)) *
          (KPContFlatSourceRecipe.flatR F ζ hζ s f).val g := by
  have hN0 : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPGlobalTorusFunctionData.Adeles F) = 1 :=
    map_one (KPGlobalTorusFunctionData.Nhom F ζ hζ)
  have halpha : KPContFlatSourceRecipe.alpha F ζ hζ
      ((aInfinity F ζ hζ u).val * g) =
      Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ (aInfinity F ζ hζ u) : ℝ≥0) : ℝ)) +
        KPContFlatSourceRecipe.alpha F ζ hζ g := by
    have h := KPContFlatFullProductIwasawa.alpha_borel_mul F ζ hζ (aInfinity F ζ hζ u) 0 g
    rwa [hN0, mul_one] at h
  have hlogδ : Real.log
      (((KPGlobalTorusFunctionData.delta F ζ hζ (aInfinity F ζ hζ u) : ℝ≥0) : ℝ)) =
      2 * ∑ v, u v := by
    rw [aInfinity_delta F ζ hζ u, Real.log_exp]
  have halpha' : KPContFlatSourceRecipe.alpha F ζ hζ
      ((aInfinity F ζ hζ u).val * g) = (2 * ∑ v, u v) +
        KPContFlatSourceRecipe.alpha F ζ hζ g := by
    rw [halpha, hlogδ]
  have hfmem : aInfinity F ζ hζ u ∈
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).H :=
    aInfinity_mem_source F ζ hζ 0 u
  let hEl : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).H :=
    ⟨aInfinity F ζ hζ u, hfmem⟩
  have hElv : hEl.val = aInfinity F ζ hζ u := rfl
  have hf : f.val.val ((aInfinity F ζ hζ u).val * g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ hEl.val *
        (((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character
          hEl : ℂˣ) : ℂ) * f.val.val g := by
    have h := f.val.property hEl 0 g
    rwa [hN0, mul_one] at h
  have hdh : KPGlobalTorusFunctionData.deltaHalf F ζ hζ hEl.val =
      (Real.exp (∑ v, u v) : ℂ) := by
    rw [hElv, KPGlobalTorusFunctionData.deltaHalf, aInfinity_delta F ζ hζ u]
    congr 1
    rw [show Real.exp (2 * ∑ v, u v) = Real.exp (∑ v, u v) ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num]
    exact Real.sqrt_sq (Real.exp_pos _).le
  have hchi : (((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character
        hEl : ℂˣ) : ℂ) =
      Complex.exp (((1 : ℂ) / 6) * ((2 * ∑ v, u v : ℝ) : ℂ)) := by
    have h := source_character F ζ hζ 0 u
    rw [show (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character
        (sourceElement F ζ hζ 0 u) =
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character
        hEl from rfl] at h
    simpa using h
  calc (KPContFlatSourceRecipe.flatR F ζ hζ s f).val ((aInfinity F ζ hζ u).val * g)
      = Complex.exp (s * ((2 * ∑ v, u v : ℝ) : ℂ) +
            s * ((KPContFlatSourceRecipe.alpha F ζ hζ g : ℝ) : ℂ)) *
          (Complex.exp ((∑ v, u v : ℝ) : ℂ) *
            Complex.exp (((1 : ℂ) / 6) * ((2 * ∑ v, u v : ℝ) : ℂ)) * f.val.val g) := by
        rw [KPContFlatSourceRecipe.flatR_formula, halpha', hf, hdh, hchi,
          Complex.ofReal_exp, Complex.ofReal_add, mul_add, Complex.exp_add]
    _ = Complex.exp (((4 : ℂ) / 3 + 2 * s) * ((∑ v, u v : ℝ) : ℂ)) *
          (Complex.exp (s * ((KPContFlatSourceRecipe.alpha F ζ hζ g : ℝ) : ℂ)) *
            f.val.val g) := by
        rw [show Complex.exp (((4 : ℂ) / 3 + 2 * s) * ((∑ v, u v : ℝ) : ℂ)) *
              (Complex.exp (s * ((KPContFlatSourceRecipe.alpha F ζ hζ g : ℝ) : ℂ)) *
                f.val.val g) =
              Complex.exp (((4 : ℂ) / 3 + 2 * s) * ((∑ v, u v : ℝ) : ℂ) +
                s * ((KPContFlatSourceRecipe.alpha F ζ hζ g : ℝ) : ℂ)) *
                f.val.val g from by
          rw [← mul_assoc, ← Complex.exp_add]]
        rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        apply congrArg (fun z => Complex.exp z * f.val.val g)
        push_cast
        ring
    _ = Complex.exp (((4 : ℂ) / 3 + 2 * s) * ((∑ v, u v : ℝ) : ℂ)) *
          (KPContFlatSourceRecipe.flatR F ζ hζ s f).val g := by
        rw [KPContFlatSourceRecipe.flatR_formula]

theorem complexDimension_eq (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    Module.finrank ℚ F / 2 = InfinitePlace.nrComplexPlaces F :=
  (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1.symm

theorem complexDimension_eq_card (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    Module.finrank ℚ F / 2 = Fintype.card (InfinitePlace F) := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).1, zero_add]
  exact complexDimension_eq F ζ hζ

theorem complexDimension_pos (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    0 < Module.finrank ℚ F / 2 := by
  rw [complexDimension_eq F ζ hζ]
  exact (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.2

theorem mean_height_multiplier (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (s : ℂ) (t : ℝ) (b : InfinitePlace F → ℝ)
    (hb : ∑ v, b v = 0) :
    Complex.exp (((4 : ℂ) / 3 + 2 * s) * ((∑ v, (t + b v) : ℝ) : ℂ)) =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s t := by
  rw [KPIncomingCasimir.heightFactor]
  congr 1
  have hsum : (∑ v, (t + b v)) = (Fintype.card (InfinitePlace F) : ℝ) * t := by
    rw [Finset.sum_add_distrib, hb, add_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [hsum]
  have hd : ((Module.finrank ℚ F / 2 : ℕ) : ℂ) =
      ((Fintype.card (InfinitePlace F) : ℕ) : ℂ) := by
    rw [complexDimension_eq_card F ζ hζ]
  rw [hd]
  push_cast
  ring

theorem flatR_mean_height (s : ℂ) (t : ℝ) (b : InfinitePlace F → ℝ)
    (hb : ∑ v, b v = 0)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (KPContFlatSourceRecipe.flatR F ζ hζ s f).val
      ((aInfinity F ζ hζ (fun v => t + b v)).val * g) =
        KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s t *
          (KPContFlatSourceRecipe.flatR F ζ hζ s f).val g := by
  rw [flatR_covariance F ζ hζ s (fun v => t + b v) f g]
  congr 1
  rw [KPIncomingCasimir.heightFactor]
  congr 1
  have hsum : (∑ v, (t + b v)) = (Fintype.card (InfinitePlace F) : ℝ) * t := by
    rw [Finset.sum_add_distrib, hb, add_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [hsum]
  have hd : ((Module.finrank ℚ F / 2 : ℕ) : ℂ) =
      ((Fintype.card (InfinitePlace F) : ℕ) : ℂ) := by
    rw [complexDimension_eq_card F ζ hζ]
  rw [hd]
  push_cast
  ring

theorem flatR_sum_zero (s : ℂ) (u : InfinitePlace F → ℝ)
    (hu : ∑ v, u v = 0)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (KPContFlatSourceRecipe.flatR F ζ hζ s f).val
      ((aInfinity F ζ hζ u).val * g) =
        (KPContFlatSourceRecipe.flatR F ζ hζ s f).val g := by
  rw [flatR_covariance F ζ hζ s u f g, hu]
  simp

end DedekindZetaZeroFree.KPContFlatArchDiagonalMultiplier

namespace DedekindZetaZeroFree

theorem kp_cont_flat_arch_diagonal_multiplier
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    (0 < Module.finrank ℚ F / 2) ∧
    (Module.finrank ℚ F / 2 = InfinitePlace.nrComplexPlaces F) ∧
    ∀ (s : ℂ) (u : InfinitePlace F → ℝ)
      (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ
        (KPContFlatSourceRecipe.D F ζ hζ))
      (g : KPGlobalTorusFunctionData.G F ζ hζ),
      (KPContFlatSourceRecipe.flatR F ζ hζ s f).val
        ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ u).val * g) =
          Complex.exp (((4 : ℂ) / 3 + 2 * s) * ((∑ v, u v : ℝ) : ℂ)) *
            (KPContFlatSourceRecipe.flatR F ζ hζ s f).val g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show Module.finrank ℚ F / 2 = InfinitePlace.nrComplexPlaces F from
      (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1.symm]
    exact (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.2
  · exact (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1.symm
  · intro s u f g
    exact KPContFlatArchDiagonalMultiplier.flatR_covariance F ζ hζ s u f g

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Iwasawa.ArchimedeanInsertion
section








noncomputable section
open scoped Classical NumberField
open NumberField

namespace DedekindZetaZeroFree.KPContinuation.ChamberFlatCasimir

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def horizontalAdele (x : KPArch.Space (KPCuspLogShape.dimension F)) : InfiniteAdeleRing F :=
  fun w => (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).symm
      (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).1

def heights (x : KPArch.Space (KPCuspLogShape.dimension F)) : InfinitePlace F → ℝ :=
  fun w => (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).2

open KPAdelicCoverRestrictedProduct

def diagonalSection (u : InfinitePlace F → ℝ) : KPSmoothActualFlowData.GInfinity F :=
  fun w => Matrix.ProjGenLinGroup.mk
    (KubotaRankTwo.d ℂ (Units.mk0 ((Real.exp (u w) : ℝ) : ℂ) (by simp)) 1)

private theorem hyperbolicGLSection_factor (z : KPArch.H3) :
    KPArithmeticAction.hyperbolicGLSection z =
      KubotaRankTwo.n ℂ z.1 *
        KubotaRankTwo.d ℂ (Units.mk0 ((Real.exp z.2 : ℝ) : ℂ) (by simp)) 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KPArithmeticAction.hyperbolicGLSection, KPArch.height, KubotaRankTwo.coe_n,
      KubotaRankTwo.coe_d]

 def archUnit (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : w.Completionˣ :=
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)
  if h : z w = 0 then 1 else Units.mk0 (e.symm (z w))
    (by exact fun h0 => h (by simpa using congrArg e h0))

private theorem map_diagonal {K L : Type} [Field K] [Field L] (e : K →+* L)
    (y : Kˣ) : Matrix.GeneralLinearGroup.map e (KubotaRankTwo.d K y 1) =
      KubotaRankTwo.d L (Units.map e y) 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply, KubotaRankTwo.d]

theorem arch_diagonal_insertion (z : InfinitePlace F → ℂ) (hz : ∀ w, z w ≠ 0) :
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (Units.mk0 (z w) (hz w)) 1)) =
      KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ z := by
  rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2]
  simp only [map_diagonal]
  have he : ∀ w, Units.map
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (Units.mk0 (z w) (hz w)) =
        archUnit F ζ hζ z w := by
    intro w
    apply Units.ext
    simp [archUnit, hz w]
  simp only [he]
  let l := (Finset.univ : Finset (InfinitePlace F)).toList
  let f := fun w => localToRestricted F ζ hζ (Sum.inl w)
    (KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) (archUnit F ζ hζ z w))
  have ht : KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ z = (l.map f).prod := by
    apply Subtype.ext
    funext v
    let p : RestrictedCover F ζ hζ →* KPLocalCover.CubicGL2Raw F ζ hζ v :=
      RestrictedProduct.evalMonoidHom (KPLocalCover.CubicGL2Raw F ζ hζ)
        (B := compact F ζ hζ) v
    change _ = p ((l.map f).prod)
    rw [map_list_prod]
    simp only [List.map_map, Function.comp_def]
    cases v with
    | inl w =>
      rw [List.prod_map_eq_pow_single w (fun v => p (f v)) (by
        intro v hv _
        simp [p, f, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
          RestrictedProduct.coe_mulSingle_apply, hv])]
      have hc : l.count w = 1 := List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp [l])
      rw [hc, pow_one]
      simp [p, f, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
        RestrictedProduct.coe_mulSingle_apply, KPGlobalTorusFunctionData.archDiagonalTuple, archUnit]
    | inr q =>
      have hf : ∀ w, p (f w) = 1 := by
        intro w
        simp [p, f, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
          RestrictedProduct.coe_mulSingle_apply]
      simp [hf, KPGlobalTorusFunctionData.archDiagonalTuple]
  unfold KPGlobalTorusFunctionData.archDiagonalLift
  rw [ht, map_list_prod, map_list_prod]
  simp only [List.map_map]
  rfl

theorem diagonalSection_insertion (u : InfinitePlace F → ℝ) :
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (diagonalSection F u) =
      KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (Real.exp (u w) : ℂ)) :=
  arch_diagonal_insertion F ζ hζ (fun w => (Real.exp (u w) : ℂ)) (fun w => by simp)

theorem iwasawaSection_factor (x : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x =
      KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.archRoot
        (KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.complexParameter
          F ζ hζ (horizontalAdele F ζ hζ x)) *
      diagonalSection F (heights F ζ hζ x) := by
  funext w
  have hu : KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.complexParameter
      F ζ hζ (horizontalAdele F ζ hζ x) w
      = (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).1 := by
    simp [KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.complexParameter,
      horizontalAdele]
  simp only [KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.archRoot,
    Pi.mul_apply]
  rw [hu]
  show Matrix.ProjGenLinGroup.mk (KPArithmeticAction.hyperbolicGLSection
      (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w))) =
    Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.n ℂ (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).1) *
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d ℂ (Units.mk0
          ((Real.exp (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).2 : ℝ) : ℂ)
          (by simp)) 1)
  rw [← map_mul]
  exact congrArg Matrix.ProjGenLinGroup.mk
    (hyperbolicGLSection_factor
      (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)))

theorem iwasawa_insertion (x : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x) =
    KPGlobalTorusFunctionData.N F ζ hζ (horizontalAdele F ζ hζ x, 0) *
      (KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ (heights F ζ hζ x)).val := by
  rw [iwasawaSection_factor F ζ hζ x,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1,
    ← KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.root_arch_insertion
      F ζ hζ (horizontalAdele F ζ hζ x)]
  congr 1
  exact diagonalSection_insertion F ζ hζ (heights F ζ hζ x)

end DedekindZetaZeroFree.KPContinuation.ChamberFlatCasimir

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Cusps.IncomingSheetEvaluation
section









noncomputable section
open scoped Classical NumberField BigOperators

namespace DedekindZetaZeroFree.KPContFlatCuspIncomingEvaluation

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

abbrev atlasLevel :=
  let _ := C; let _ := R; let _ := P; let _ := H
  EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U

abbrev atlas := H.atlas (atlasLevel F ζ hζ C R P H U)

abbrev Cusps := Σ i : Fin (atlas F ζ hζ C R P H U).componentCount,
  Fin ((atlas F ζ hζ C R P H U).cuspAtlas i).cuspCount

variable (a : Cusps F ζ hζ C R P H U)

abbrev sigma := ((atlas F ζ hζ C R P H U).cuspAtlas a.1).representative a.2
abbrev component := KPCuspGenuineMonodromy.Component F ζ hζ
  (atlasLevel F ζ hζ C R P H U) ((atlas F ζ hζ C R P H U).representative a.1)
abbrev stabilizer := KPCuspArithmetic.conjugatedStabilizer F
  (component F ζ hζ C R P H U a)
  (((atlas F ζ hζ C R P H U).cuspAtlas a.1).cusp a.2)
  (sigma F ζ hζ C R P H U a)
abbrev parabolic := ((atlas F ζ hζ C R P H U).cuspAtlas a.1).parabolic a.2
abbrev geometry := ((atlas F ζ hζ C R P H U).cuspAtlas a.1).geometry a.2
abbrev rho := ((atlas F ζ hζ C R P H U).line a.1).rho.comp
  (KPCuspGenuineMonodromy.cuspInclusion F (component F ζ hζ C R P H U a)
    (((atlas F ζ hζ C R P H U).cuspAtlas a.1).cusp a.2)
    (sigma F ζ hζ C R P H U a))
abbrev monodromy := ((atlas F ζ hζ C R P H U).cuspAtlas a.1).monodromy a.2
abbrev frequencies := ((atlas F ζ hζ C R P H U).cuspAtlas a.1).frequencies a.2
abbrev Coefficient := KPCuspGenuineMonodromy.scalarFiber F ζ hζ
  (atlasLevel F ζ hζ C R P H U)
abbrev KernelTorus := KPCuspGenuineMonodromy.KernelTorus
  (stabilizer F ζ hζ C R P H U a) (parabolic F ζ hζ C R P H U a)
  (rho F ζ hζ C R P H U a)
abbrev ZeroFiber := KPCuspFrequencyGap.constantSections (ζ := ζ) (hζ := hζ)
  (stabilizer F ζ hζ C R P H U a) (parabolic F ζ hζ C R P H U a)
  (rho F ζ hζ C R P H U a) (Coefficient F ζ hζ C R P H U)

def LocalZeroSections : Submodule ℂ
    (KPCuspCharts.Shape F → ZeroFiber F ζ hζ C R P H U a) where
  carrier := {f | ∀ (g : stabilizer F ζ hζ C R P H U a) (b : KPCuspCharts.Shape F),
    f (b + KPCuspLogShape.logarithm F H.totallyComplex
      (parabolic F ζ hζ C R P H U a).E
      (parabolic F ζ hζ C R P H U a).integralUnits
      (Additive.ofMul ((parabolic F ζ hζ C R P H U a).ratio g))) =
        (frequencies F ζ hζ C R P H U a).constantSystem.transport
          ((parabolic F ζ hζ C R P H U a).ratio g) (f b)}
  zero_mem' := by
    intro g b
    simp
  add_mem' := by
    intro f g hf hg
    intro h b
    simp only [Pi.add_apply, map_add, hf h b, hg h b]
  smul_mem' := by
    intro c f hf
    intro g b
    simp only [Pi.smul_apply, map_smul, hf g b]

def finiteRepresentative (ε : rootsOfUnity 3 F) : KPFiniteCuspAtlas.FiniteCover F ζ hζ :=
  KPCuspGenuineMonodromy.central F ζ hζ ε *
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
      (sigma F ζ hζ C R P H U a)⁻¹ *
        (atlas F ζ hζ C R P H U).representative a.1

 theorem central_comm (ε : rootsOfUnity 3 F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
      ⟨ε, rfl⟩) c).symm

theorem atlasLevel_mem_globalLevel
    (u : (atlasLevel F ζ hζ C R P H U).toOpenSubgroup) :
    (u.val : KPGlobalTorusFunctionData.G F ζ hζ) ∈
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U := by
  rw [EisensteinSmoothGerms.ScalarSource.level_matching F ζ hζ U]
  exact Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩

theorem finiteRepresentative_stabilizer
    (g : stabilizer F ζ hζ C R P H U a) (ε : rootsOfUnity 3 F) :
    ∃ u : (atlasLevel F ζ hζ C R P H U).toOpenSubgroup,
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ g *
          finiteRepresentative F ζ hζ C R P H U a ε =
        KPCuspGenuineMonodromy.central F ζ hζ
          (rho F ζ hζ C R P H U a g)⁻¹ *
          finiteRepresentative F ζ hζ C R P H U a ε * u := by
  obtain ⟨u, hu⟩ := ((atlas F ζ hζ C R P H U).line a.1).finite_comparison
    (KPCuspGenuineMonodromy.cuspInclusion F (component F ζ hζ C R P H U a)
      (((atlas F ζ hζ C R P H U).cuspAtlas a.1).cusp a.2)
      (sigma F ζ hζ C R P H U a) g)
  refine ⟨u, ?_⟩
  rw [KPCuspGenuineMonodromy.cuspInclusion_formula, map_mul, map_mul, map_inv] at hu
  have h := congrArg (fun z =>
    (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
      (sigma F ζ hζ C R P H U a))⁻¹ * z) hu
  change _ = _ at h
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at h
  rw [← central_comm F ζ hζ _
    (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
      (sigma F ζ hζ C R P H U a))⁻¹] at h
  have hh := congrArg (fun z => KPCuspGenuineMonodromy.central F ζ hζ ε * z) h
  simp only [finiteRepresentative, map_inv]
  calc
    _ = KPCuspGenuineMonodromy.central F ζ hζ ε *
      (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ g *
        (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
          (sigma F ζ hζ C R P H U a))⁻¹ *
        (atlas F ζ hζ C R P H U).representative a.1) := by
      simp only [← mul_assoc]
      rw [← central_comm F ζ hζ ε]
    _ = _ := hh.trans (by
      simp only [← mul_assoc]
      change KPCuspGenuineMonodromy.central F ζ hζ ε *
        KPCuspGenuineMonodromy.central F ζ hζ (rho F ζ hζ C R P H U a g)⁻¹ * _ * _ * _ = _
      rw [central_comm F ζ hζ ε, map_inv])

def reindex : KPChamberBruhatTwoCells.RationalQuotient F ≃
    KPChamberBruhatTwoCells.RationalQuotient F where
  toFun := Quotient.map (fun γ => γ * sigma F ζ hζ C R P H U a) (by
    intro x y hxy
    exact QuotientGroup.rightRel_apply.mpr (by
      have h := QuotientGroup.rightRel_apply.mp hxy
      rw [show (y * sigma F ζ hζ C R P H U a) * (x * sigma F ζ hζ C R P H U a)⁻¹
        = y * x⁻¹ from by group]
      exact h))
  invFun := Quotient.map (fun γ => γ * (sigma F ζ hζ C R P H U a)⁻¹) (by
    intro x y hxy
    exact QuotientGroup.rightRel_apply.mpr (by
      have h := QuotientGroup.rightRel_apply.mp hxy
      rw [show (y * (sigma F ζ hζ C R P H U a)⁻¹)
        * (x * (sigma F ζ hζ C R P H U a)⁻¹)⁻¹ = y * x⁻¹ from by group]
      exact h))
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro γ
    simp [mul_inv_cancel_right]
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro γ
    simp [mul_inv_cancel_left]

theorem reindex_mk (γ : KPCuspArithmetic.PGL2 F) :
    reindex F ζ hζ C R P H U a (KPChamberBruhatTwoCells.rationalCoset F γ) =
      KPChamberBruhatTwoCells.rationalCoset F (γ * sigma F ζ hζ C R P H U a) :=
  rfl

def localGroup (t : ℝ) (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) : KPGlobalTorusFunctionData.G F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ
      (KPCuspCharts.toArch F ((x,b),t))) *
    (finiteRepresentative F ζ hζ C R P H U a ε).val

def cuspGroup (t : ℝ) (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) : KPGlobalTorusFunctionData.G F ζ hζ :=
  KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ
    (sigma F ζ hζ C R P H U a) * localGroup F ζ hζ C R P H U a t x b ε

variable {S : Type*} [AddCommGroup S] [Module ℂ S]
variable (ι : S →ₗ[ℂ] KPContFlatCommonLevelKernel.CommonSphericalStage F ζ hζ U)

def sheetEvaluation (s : ℂ) : S →ₗ[ℂ] (rootsOfUnity 3 F → ℂ) where
  toFun v ε := KPContFlatCommonLevelKernel.L F ζ hζ U ι s v
    (finiteRepresentative F ζ hζ C R P H U a ε).val
  map_add' := by
    intro v w
    funext ε
    simp only [Pi.add_apply]
    exact congr_fun (map_add (KPContFlatCommonLevelKernel.L F ζ hζ U ι s) v w) _
  map_smul' := by
    intro c v
    funext ε
    simp only [Pi.smul_apply, smul_eq_mul]
    exact congr_fun (map_smul (KPContFlatCommonLevelKernel.L F ζ hζ U ι s) c v) _

theorem sheetEvaluation_formula (s : ℂ) (v : S) (ε : rootsOfUnity 3 F) :
    sheetEvaluation F ζ hζ C R P H U a ι s v ε =
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
        (finiteRepresentative F ζ hζ C R P H U a ε).val : ℂ)) *
          sheetEvaluation F ζ hζ C R P H U a ι 0 v ε := by
  simp only [sheetEvaluation, KPContFlatCommonLevelKernel.L_formula]
  simp

theorem sheetEvaluation_phase (s : ℂ) (v : S) (ε η : rootsOfUnity 3 F) :
    sheetEvaluation F ζ hζ C R P H U a ι s v (ε * η) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        sheetEvaluation F ζ hζ C R P H U a ι s v η := by
  have hrepr : finiteRepresentative F ζ hζ C R P H U a (ε * η) =
      KPCuspGenuineMonodromy.central F ζ hζ ε *
        finiteRepresentative F ζ hζ C R P H U a η := by
    simp only [finiteRepresentative, map_mul, mul_assoc]
  show KPContFlatCommonLevelKernel.L F ζ hζ U ι s v
      (finiteRepresentative F ζ hζ C R P H U a (ε * η)).val = _
  rw [hrepr, Subgroup.coe_mul]
  show KPContFlatRationalCosetCovariance.L F ζ hζ s (ι v).val
      (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε *
        (finiteRepresentative F ζ hζ C R P H U a η).val) =
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      KPContFlatRationalCosetCovariance.L F ζ hζ s (ι v).val
        (finiteRepresentative F ζ hζ C R P H U a η).val
  rw [KPContFlatRationalCosetCovariance.L_centre,
    KPContSectorCoveredQuotientVocabulary.chi_coe]

def identitySheet (s : ℂ) (v : S) (t : ℝ) (x : KPCuspCharts.Horizontal F)
    (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) : ℂ :=
  KPContFlatRationalCosetCovariance.rationalTerm F ζ hζ s (ι v).val
    (cuspGroup F ζ hζ C R P H U a t x b ε)
    (KPContFlatRationalCosetCovariance.cosetEquiv F ζ hζ
      ((reindex F ζ hζ C R P H U a).symm
        (KPChamberBruhatTwoCells.rationalCoset F 1)))

theorem identitySheet_reindexed (s : ℂ) (v : S) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    identitySheet F ζ hζ C R P H U a ι s v t x b ε =
      KPContFlatCommonLevelKernel.L F ζ hζ U ι s v
        (localGroup F ζ hζ C R P H U a t x b ε) := by
  have hsymm : (reindex F ζ hζ C R P H U a).symm
        (KPChamberBruhatTwoCells.rationalCoset F 1) =
      KPChamberBruhatTwoCells.rationalCoset F (sigma F ζ hζ C R P H U a)⁻¹ := by
    apply (reindex F ζ hζ C R P H U a).injective
    rw [Equiv.apply_symm_apply, reindex_mk]
    simp
  have hB : KPChamberBruhatTwoCells.ScalarRationalBorelInvariant F
      (KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ)
      (KPContFlatRationalCosetCovariance.L F ζ hζ s (ι v).val) := by
    intro bb g
    have hmem : (bb : Matrix.ProjGenLinGroup (Fin 2) F) ∈
        (KPGlobalResidualKernel.rationalBorel F ζ hζ).comap
          (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F).toMonoidHom := by
      rw [KPContFlatRationalCosetCovariance.rationalBorel_eq F ζ hζ]
      exact bb.property
    have hb : KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F bb ∈
        KPGlobalResidualKernel.rationalBorel F ζ hζ := Subgroup.mem_comap.mp hmem
    show KPContFlatRationalCosetCovariance.L F ζ hζ s (ι v).val
        (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
          (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F bb) * g) = _
    exact KPContFlatRationalCosetCovariance.L_rationalBorel F ζ hζ s (ι v).val ⟨_, hb⟩ g
  show KPContFlatRationalCosetCovariance.rationalTerm F ζ hζ s (ι v).val
      (cuspGroup F ζ hζ C R P H U a t x b ε)
      (KPContFlatRationalCosetCovariance.cosetEquiv F ζ hζ
        ((reindex F ζ hζ C R P H U a).symm
          (KPChamberBruhatTwoCells.rationalCoset F 1))) = _
  rw [hsymm, KPContFlatRationalCosetCovariance.rationalTerm_transport]
  rw [KPChamberBruhatTwoCells.rationalTerm_eq F
    (KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ)
    (KPContFlatRationalCosetCovariance.L F ζ hζ s (ι v).val) hB
    (cuspGroup F ζ hζ C R P H U a t x b ε) (sigma F ζ hζ C R P H U a)⁻¹]
  show KPContFlatRationalCosetCovariance.L F ζ hζ s (ι v).val
      (KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ
        (sigma F ζ hζ C R P H U a)⁻¹ * cuspGroup F ζ hζ C R P H U a t x b ε) = _
  rw [show KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ
        (sigma F ζ hζ C R P H U a)⁻¹ * cuspGroup F ζ hζ C R P H U a t x b ε =
      localGroup F ζ hζ C R P H U a t x b ε from by
    rw [cuspGroup, map_inv, ← mul_assoc, inv_mul_cancel, one_mul]]
  rfl

theorem flatR_unipotent_left (s : ℂ)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (x : KPGlobalTorusFunctionData.Adeles F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (KPContFlatSourceRecipe.flatR F ζ hζ s f).val
      (KPGlobalTorusFunctionData.N F ζ hζ x * g) =
      (KPContFlatSourceRecipe.flatR F ζ hζ s f).val g := by
  have h := (KPContFlatSourceRecipe.flatR F ζ hζ s f).property
    (⟨1, Subgroup.one_mem _⟩ :
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H) x g
  have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ
      (1 : KPGlobalTorusFunctionData.E F ζ hζ) = 1 := by
    simp [KPGlobalTorusFunctionData.deltaHalf, KPGlobalTorusFunctionData.delta]
  have hc : (((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character
      (⟨1, Subgroup.one_mem _⟩ :
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H) : ℂˣ) : ℂ) = 1 := by
    rw [show (((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character
      (⟨1, Subgroup.one_mem _⟩ :
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H) : ℂˣ)) = 1
        from map_one _]
    rfl
  rw [show (⟨1, Subgroup.one_mem _⟩ :
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H).val =
      (1 : KPGlobalTorusFunctionData.E F ζ hζ) from rfl] at h
  rw [hd, hc, one_mul, one_mul] at h
  simpa using h

theorem identitySheet_height [FiniteDimensional ℂ S]
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    identitySheet F ζ hζ C R P H U a ι s v t x b ε =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s t *
        sheetEvaluation F ζ hζ C R P H U a ι s v ε := by
  rw [identitySheet_reindexed F ζ hζ C R P H U a ι s v t x b ε]
  set fv : KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ) := (ι v).val with hfv
  have hL : ∀ g : KPGlobalTorusFunctionData.G F ζ hζ,
      KPContFlatCommonLevelKernel.L F ζ hζ U ι s v g =
        (KPContFlatSourceRecipe.flatR F ζ hζ s fv).val g := by
    intro g
    rw [KPContFlatCommonLevelKernel.L_formula, KPContFlatSourceRecipe.flatR_formula]
  rw [show KPContFlatCommonLevelKernel.L F ζ hζ U ι s v
      (localGroup F ζ hζ C R P H U a t x b ε) =
        (KPContFlatSourceRecipe.flatR F ζ hζ s fv).val
          (localGroup F ζ hζ C R P H U a t x b ε) from hL _]
  rw [show sheetEvaluation F ζ hζ C R P H U a ι s v ε =
      (KPContFlatSourceRecipe.flatR F ζ hζ s fv).val
        (finiteRepresentative F ζ hζ C R P H U a ε).val from by
    show KPContFlatCommonLevelKernel.L F ζ hζ U ι s v
        (finiteRepresentative F ζ hζ C R P H U a ε).val = _
    exact hL _]
  rw [localGroup]
  rw [KPContinuation.ChamberFlatCasimir.iwasawa_insertion]
  rw [mul_assoc]
  rw [flatR_unipotent_left F ζ hζ s fv
    (KPContinuation.ChamberFlatCasimir.horizontalAdele F ζ hζ
      (KPCuspCharts.toArch F ((x, b), t)), 0)
    ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ
      (KPContinuation.ChamberFlatCasimir.heights F ζ hζ
        (KPCuspCharts.toArch F ((x, b), t)))).val *
      (finiteRepresentative F ζ hζ C R P H U a ε).val)]
  have hheights : KPContinuation.ChamberFlatCasimir.heights F ζ hζ
        (KPCuspCharts.toArch F ((x, b), t)) =
      (fun w => t + (b : Fin (KPCuspLogShape.dimension F) → ℝ)
        (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)) := by
    funext w
    simp [KPContinuation.ChamberFlatCasimir.heights, KPCuspCharts.toArch]
  rw [hheights]
  have hb' : (∑ v : NumberField.InfinitePlace F,
      (b : Fin (KPCuspLogShape.dimension F) → ℝ)
      (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ v)) = 0 := by
    rw [Equiv.sum_comp (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ)]
    simpa [KPCuspLogShape.sumCoordinates, KPCuspLogShape.hyperplane] using b.property
  rw [KPContFlatArchDiagonalMultiplier.flatR_mean_height F ζ hζ s t
    (fun w => (b : Fin (KPCuspLogShape.dimension F) → ℝ)
      (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)) hb' fv
    (finiteRepresentative F ζ hζ C R P H U a ε).val]

private theorem rationalLift_eq_matrixRationalHom (γ : KPCuspArithmetic.PGL2 F) :
    KPMsClearedTruncationL2.rationalLift F ζ hζ γ =
      KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ γ := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with
  | mk m =>
    simp only [KPContFlatRationalCosetCovariance.matrixRationalHom,
      MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_mk,
      KPRationalAdelicSplitting.rationalPGLHom_mk, KPMsClearedTruncationL2.rationalLift_mk]
    rfl

private theorem arch_comm_finite (r : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ r) c.val := by
  apply RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ r
    ⟨c.val, RepresentationTheory.ArchFiniteSplitting.arch_kernel_le_finite F ζ hζ ?_⟩
  have hc := c.property
  rw [MonoidHom.mem_ker] at hc ⊢
  obtain ⟨d, hd⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ) c.val
  rw [← hd] at hc ⊢
  funext w
  have hw := congrFun hc w
  change Matrix.ProjGenLinGroup.mk
    (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ d)) = 1 at hw
  have hh := congrArg
    (Matrix.ProjGenLinGroup.map
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom) hw
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
    ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w)))
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ d)) = 1
  simpa only [Matrix.ProjGenLinGroup.map_mk, map_one,
    Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply,
    KPAdelicCoverRestrictedProduct.matrixEval] using hh

open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability in
private theorem stabilizer_arch_height_zero
    (g : stabilizer F ζ hζ C R P H U a) :
    ∃ x : KPCuspCharts.Horizontal F, ∃ b : KPCuspCharts.Shape F,
      KPMsFixedHaarDisintegration.archBasepoint F (archRational (g : KPCuspArithmetic.PGL2 F)) =
        KPCuspCharts.toArch F ((x,b),0) := by
  obtain ⟨m, hm, hupper⟩ := (parabolic F ζ hζ C R P H U a).upper g g.property
  have h := (geometry F ζ hζ C R P H U a).actual_action g m hm hupper ((0,0),0)
  rw [← archRational_action] at h
  have hz : KPCuspCharts.toArch F (((0 : KPCuspCharts.Horizontal F),
      (0 : KPCuspCharts.Shape F)),0) = fun _ => (0,0) := by
    funext i; simp [KPCuspCharts.toArch]
  rw [hz] at h
  change KPMsFixedHaarDisintegration.archBasepoint F (archRational (g : KPCuspArithmetic.PGL2 F)) = _ at h
  refine ⟨_, _, h⟩

open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability in
private theorem L_stabilizer_arch [FiniteDimensional ℂ S]
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (g : stabilizer F ζ hζ C R P H U a) (ε : rootsOfUnity 3 F) :
    KPContFlatCommonLevelKernel.L F ζ hζ U ι s v
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational (g : KPCuspArithmetic.PGL2 F)) *
        (finiteRepresentative F ζ hζ C R P H U a ε).val) =
      sheetEvaluation F ζ hζ C R P H U a ι s v ε := by
  obtain ⟨x,b,hb⟩ := stabilizer_arch_height_zero F ζ hζ C R P H U a g
  obtain ⟨k,hk⟩ := (KPContSectorArchSphericalFibers.archBasepoint_eq_iff F
    (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ
      (KPCuspCharts.toArch F ((x,b),0))) (archRational (g : KPCuspArithmetic.PGL2 F))).mp
        (by rw [KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection, hb])
  rw [hk, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  rw [mul_assoc, (arch_comm_finite F ζ hζ k.val
    (finiteRepresentative F ζ hζ C R P H U a ε)).eq, ← mul_assoc]
  rw [(KPContFlatCommonLevelKernel.stage_properties F ζ hζ U ι s hs).2.1 v _ k]
  have hh := identitySheet_height F ζ hζ C R P H U a ι s hs v 0 x b ε
  rw [identitySheet_reindexed] at hh
  simpa only [localGroup, KPIncomingCasimir.heightFactor, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul] using hh

theorem sheetEvaluation_stabilizer [FiniteDimensional ℂ S]
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (g : stabilizer F ζ hζ C R P H U a) (ε : rootsOfUnity 3 F) :
    (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a g) : ℂ) *
      sheetEvaluation F ζ hζ C R P H U a ι s v ε =
        sheetEvaluation F ζ hζ C R P H U a ι s v ε := by
  obtain ⟨m, hm, hupper⟩ := (parabolic F ζ hζ C R P H U a).upper g g.property
  have hgB : (g : KPCuspArithmetic.PGL2 F) ∈ KPChamberBruhatTwoCells.rationalBorel F :=
    Subgroup.mem_map.mpr ⟨m, hupper, hm⟩
  have hgR :
      KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F g ∈
        KPGlobalResidualKernel.rationalBorel F ζ hζ := by
    change (g : KPCuspArithmetic.PGL2 F) ∈
      (KPGlobalResidualKernel.rationalBorel F ζ hζ).comap
        (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F).toMonoidHom
    rw [KPContFlatRationalCosetCovariance.rationalBorel_eq]
    exact hgB
  have hrat := KPContFlatRationalCosetCovariance.L_rationalBorel F ζ hζ s (ι v).val
    ⟨_,hgR⟩ (finiteRepresentative F ζ hζ C R P H U a ε).val
  change KPContFlatCommonLevelKernel.L F ζ hζ U ι s v
    (KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ g *
      (finiteRepresentative F ζ hζ C R P H U a ε).val) =
    sheetEvaluation F ζ hζ C R P H U a ι s v ε at hrat
  rw [← rationalLift_eq_matrixRationalHom,
    KPContinuation.RationalArchFiniteSplitting.rationalLift_product, mul_assoc] at hrat
  obtain ⟨u,hu⟩ := finiteRepresentative_stabilizer F ζ hζ C R P H U a g ε
  have hu' := congrArg (fun z : KPFiniteCuspAtlas.FiniteCover F ζ hζ => z.val) hu
  simp only [Subgroup.coe_mul] at hu'
  rw [hu', ← mul_assoc,
    (KPContFlatCommonLevelKernel.stage_properties F ζ hζ U ι s hs).1 v _
      ⟨u.val, atlasLevel_mem_globalLevel F ζ hζ C R P H U u⟩] at hrat
  rw [← mul_assoc, (arch_comm_finite F ζ hζ _
    (KPCuspGenuineMonodromy.central F ζ hζ (rho F ζ hζ C R P H U a g)⁻¹)).eq,
    mul_assoc] at hrat
  have hc := (KPContFlatCommonLevelKernel.stage_properties F ζ hζ U ι s hs).2.2.1
    v (rho F ζ hζ C R P H U a g)⁻¹
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.archRational
        (g : KPCuspArithmetic.PGL2 F)) * (finiteRepresentative F ζ hζ C R P H U a ε).val)
  change KPContFlatCommonLevelKernel.L F ζ hζ U ι s v
    ((KPCuspGenuineMonodromy.central F ζ hζ (rho F ζ hζ C R P H U a g)⁻¹).val * _) = _ at hc
  rw [hc, L_stabilizer_arch F ζ hζ C R P H U a ι s hs v g ε] at hrat
  have hh := congrArg (fun z : ℂ =>
    (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a g) : ℂ) * z) hrat
  have hchi : (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ
      (rho F ζ hζ C R P H U a g)⁻¹ : ℂ) =
        (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a g) : ℂ)⁻¹ := by
    change (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a g)⁻¹ : ℂ) = _
    simp only [map_inv, Units.val_inv_eq_inv_val]
  rw [hchi, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul] at hh
  exact hh.symm

abbrev TranslationDeck := (parabolic F ζ hζ C R P H U a).L ⧸
  (KPCuspGenuineMonodromy.kernelLattice (stabilizer F ζ hζ C R P H U a)
    (parabolic F ζ hζ C R P H U a) (rho F ζ hζ C R P H U a)).addSubgroupOf
      (parabolic F ζ hζ C R P H U a).L

def deckCoefficient (q : TranslationDeck F ζ hζ C R P H U a) : ℂ :=
  (KPCuspGenuineMonodromy.chi F ζ hζ
    (rho F ζ hζ C R P H U a
      ((parabolic F ζ hζ C R P H U a).inclusion
        (Multiplicative.ofAdd (Quotient.out q)))) : ℂ)⁻¹

theorem deckCoefficient_mk (x : (parabolic F ζ hζ C R P H U a).L) :
    deckCoefficient F ζ hζ C R P H U a (QuotientAddGroup.mk x) =
      (KPCuspGenuineMonodromy.chi F ζ hζ
        (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd x))) : ℂ)⁻¹ := by
  let q : TranslationDeck F ζ hζ C R P H U a := QuotientAddGroup.mk x
  change deckCoefficient F ζ hζ C R P H U a q =
    (KPCuspGenuineMonodromy.chi F ζ hζ
      (rho F ζ hζ C R P H U a
        ((parabolic F ζ hζ C R P H U a).inclusion
          (Multiplicative.ofAdd x))) : ℂ)⁻¹
  have heq : QuotientAddGroup.mk (Quotient.out q) = q := Quotient.out_eq _
  have hmem : -Quotient.out q + x ∈
      (KPCuspGenuineMonodromy.kernelLattice (stabilizer F ζ hζ C R P H U a)
        (parabolic F ζ hζ C R P H U a) (rho F ζ hζ C R P H U a)).addSubgroupOf
        (parabolic F ζ hζ C R P H U a).L :=
    QuotientAddGroup.leftRel_apply.mp (Quotient.exact heq)
  have hmemK : ((-Quotient.out q + x : (parabolic F ζ hζ C R P H U a).L) : F) ∈
      KPCuspGenuineMonodromy.kernelLattice (stabilizer F ζ hζ C R P H U a)
        (parabolic F ζ hζ C R P H U a) (rho F ζ hζ C R P H U a) :=
    AddSubgroup.mem_addSubgroupOf.mp hmem
  have hker : rho F ζ hζ C R P H U a
      ((parabolic F ζ hζ C R P H U a).inclusion
        (Multiplicative.ofAdd (-Quotient.out q + x))) = 1 := by
    have h := hmemK.2 hmemK.1
    rwa [show (⟨((-Quotient.out q + x : (parabolic F ζ hζ C R P H U a).L) : F), hmemK.1⟩ :
        (parabolic F ζ hζ C R P H U a).L) = -Quotient.out q + x from Subtype.ext rfl] at h
  have hkey : rho F ζ hζ C R P H U a
        ((parabolic F ζ hζ C R P H U a).inclusion (Multiplicative.ofAdd x)) =
      rho F ζ hζ C R P H U a
        ((parabolic F ζ hζ C R P H U a).inclusion (Multiplicative.ofAdd (Quotient.out q))) := by
    have hx : x = Quotient.out q + (-Quotient.out q + x) := by abel
    rw [hx, ofAdd_add, map_mul, map_mul, hker, mul_one]
  simp only [deckCoefficient, hkey]

private lemma chi_mul_sum_inv {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂˣ) (h : G) :
    (χ h : ℂ) * (∑ g : G, (χ g : ℂ)⁻¹) = ∑ g : G, (χ g : ℂ)⁻¹ := by
  rw [Finset.mul_sum]
  have hbij : ∀ g : G, (χ h : ℂ) * (χ g : ℂ)⁻¹ = (χ (g * h⁻¹) : ℂ)⁻¹ := by
    intro g
    rw [map_mul, Units.val_mul, mul_inv_rev, map_inv, Units.val_inv_eq_inv_val, inv_inv, mul_comm]
  rw [Finset.sum_congr rfl (fun g _ => hbij g)]
  exact Equiv.sum_comp (Equiv.mulRight h⁻¹) (fun g => (χ g : ℂ)⁻¹)

private lemma ofAdd_inv_mul (y z : (parabolic F ζ hζ C R P H U a).L) :
    (KPCuspGenuineMonodromy.chi F ζ hζ
        (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd (y + z)))) : ℂ)⁻¹ =
      (KPCuspGenuineMonodromy.chi F ζ hζ
          (rho F ζ hζ C R P H U a
            ((parabolic F ζ hζ C R P H U a).inclusion
              (Multiplicative.ofAdd z))) : ℂ)⁻¹ *
        (KPCuspGenuineMonodromy.chi F ζ hζ
          (rho F ζ hζ C R P H U a
            ((parabolic F ζ hζ C R P H U a).inclusion
              (Multiplicative.ofAdd y))) : ℂ)⁻¹ := by
  rw [ofAdd_add, map_mul, map_mul, map_mul, Units.val_mul, mul_inv_rev]

private lemma phiC_neg (x : (parabolic F ζ hζ C R P H U a).L) :
    (KPCuspGenuineMonodromy.chi F ζ hζ
        (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd (-x)))) : ℂ)⁻¹ =
      (KPCuspGenuineMonodromy.chi F ζ hζ
        (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd x))) : ℂ) := by
  rw [ofAdd_neg, map_inv, map_inv, map_inv, Units.val_inv_eq_inv_val, inv_inv]

 lemma deck_avg_invariance [Fintype (TranslationDeck F ζ hζ C R P H U a)]
    (x : (parabolic F ζ hζ C R P H U a).L) :
    (KPCuspGenuineMonodromy.chi F ζ hζ
        (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd x))) : ℂ) *
      ((Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
        ∑ q : TranslationDeck F ζ hζ C R P H U a,
          deckCoefficient F ζ hζ C R P H U a q) =
    (Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
        ∑ q : TranslationDeck F ζ hζ C R P H U a,
          deckCoefficient F ζ hζ C R P H U a q := by
  have hT : (KPCuspGenuineMonodromy.chi F ζ hζ
        (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd x))) : ℂ) *
      (∑ q : TranslationDeck F ζ hζ C R P H U a,
          deckCoefficient F ζ hζ C R P H U a q) =
      ∑ q : TranslationDeck F ζ hζ C R P H U a,
          deckCoefficient F ζ hζ C R P H U a q := by
    have hkey : ∀ q : TranslationDeck F ζ hζ C R P H U a,
        deckCoefficient F ζ hζ C R P H U a (q + QuotientAddGroup.mk (-x)) =
          (KPCuspGenuineMonodromy.chi F ζ hζ
            (rho F ζ hζ C R P H U a
              ((parabolic F ζ hζ C R P H U a).inclusion
                (Multiplicative.ofAdd x))) : ℂ) *
          deckCoefficient F ζ hζ C R P H U a q := by
      intro q
      have hq : q + QuotientAddGroup.mk (-x) =
          QuotientAddGroup.mk (Quotient.out q + (-x)) := by
        conv_lhs => rw [← Quotient.out_eq q]
        exact (QuotientAddGroup.mk_add
          ((KPCuspGenuineMonodromy.kernelLattice
            (stabilizer F ζ hζ C R P H U a) (parabolic F ζ hζ C R P H U a)
            (rho F ζ hζ C R P H U a)).addSubgroupOf
              (parabolic F ζ hζ C R P H U a).L) _ _).symm
      rw [hq, deckCoefficient_mk]
      rw [ofAdd_inv_mul, phiC_neg]
      rw [deckCoefficient]
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun q _ => (hkey q).symm)]
    exact Equiv.sum_comp (Equiv.addRight (QuotientAddGroup.mk (-x)))
      (fun q => deckCoefficient F ζ hζ C R P H U a q)
  calc (KPCuspGenuineMonodromy.chi F ζ hζ
        (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd x))) : ℂ) *
      ((Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
        ∑ q : TranslationDeck F ζ hζ C R P H U a,
          deckCoefficient F ζ hζ C R P H U a q) =
        (Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
          ((KPCuspGenuineMonodromy.chi F ζ hζ
            (rho F ζ hζ C R P H U a
              ((parabolic F ζ hζ C R P H U a).inclusion
                (Multiplicative.ofAdd x))) : ℂ) *
            ∑ q : TranslationDeck F ζ hζ C R P H U a,
              deckCoefficient F ζ hζ C R P H U a q) := by ring
    _ = (Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
        ∑ q : TranslationDeck F ζ hζ C R P H U a,
          deckCoefficient F ζ hζ C R P H U a q := by rw [hT]

 lemma cent_avg_invariance
    [Fintype (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
      (atlasLevel F ζ hζ C R P H U))]
    (ε : rootsOfUnity 3 F)
    (hε : ε ∈ KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
      (atlasLevel F ζ hζ C R P H U)) :
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      ((Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
          (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
        ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
          (atlasLevel F ζ hζ C R P H U),
          (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹) =
    (Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
      ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U),
        (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹ := by
  have h := chi_mul_sum_inv
    ((KPCuspGenuineMonodromy.chi F ζ hζ).comp
      (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U)).subtype) ⟨ε, hε⟩
  have h' : (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      (∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U),
        (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹) =
      ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U),
        (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹ := h
  calc (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      ((Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
          (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
        ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
          (atlasLevel F ζ hζ C R P H U),
          (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹) =
        (Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
          (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
          ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
            ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
              (atlasLevel F ζ hζ C R P H U),
              (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹) := by ring
    _ = (Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
      ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U),
        (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹ := by rw [h']

def projectedScalar (e : rootsOfUnity 3 F → ℂ) : ℂ := by
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  letI := (monodromy F ζ hζ C R P H U a).finite_deck
  letI := Fintype.ofFinite (TranslationDeck F ζ hζ C R P H U a)
  letI := Fintype.ofFinite
    (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ (atlasLevel F ζ hζ C R P H U))
  exact ((Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
    ∑ q : TranslationDeck F ζ hζ C R P H U a, deckCoefficient F ζ hζ C R P H U a q) *
    ((Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
      (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
      ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U), (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹) *
    ((Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ *
      ∑ ε : rootsOfUnity 3 F, (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ * e ε)

def zeroProjection : (rootsOfUnity 3 F → ℂ) →ₗ[ℂ] ZeroFiber F ζ hζ C R P H U a where
  toFun e := ⟨fun _ => projectedScalar F ζ hζ C R P H U a e, by
    refine ⟨?_, fun z => rfl⟩
    refine ⟨fun z => ?_, fun x y => ?_⟩
    · intro ε hε
      letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
      letI : Finite (TranslationDeck F ζ hζ C R P H U a) :=
        (monodromy F ζ hζ C R P H U a).finite_deck
      letI : Fintype (TranslationDeck F ζ hζ C R P H U a) := Fintype.ofFinite _
      letI : Fintype (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U)) := Fintype.ofFinite _
      simp only [projectedScalar]
      set A : ℂ := (Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
        ∑ q : TranslationDeck F ζ hζ C R P H U a,
          deckCoefficient F ζ hζ C R P H U a q with hAdef
      set B : ℂ := (Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
          (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
        ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
          (atlasLevel F ζ hζ C R P H U),
          (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹ with hBdef
      set D : ℂ := (Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ *
        ∑ ε : rootsOfUnity 3 F,
          (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ * e ε with hDdef
      have hB : (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * B = B := by
        rw [hBdef]
        exact cent_avg_invariance F ζ hζ C R P H U ε hε
      rw [show (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * ((A * B) * D) =
        (A * ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * B)) * D from by ring, hB]
    · show projectedScalar F ζ hζ C R P H U a e =
        (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd x))) : ℂ) *
        projectedScalar F ζ hζ C R P H U a e
      letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
      letI : Finite (TranslationDeck F ζ hζ C R P H U a) :=
        (monodromy F ζ hζ C R P H U a).finite_deck
      letI : Fintype (TranslationDeck F ζ hζ C R P H U a) := Fintype.ofFinite _
      letI : Fintype (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U)) := Fintype.ofFinite _
      simp only [projectedScalar]
      set A : ℂ := (Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
        ∑ q : TranslationDeck F ζ hζ C R P H U a,
          deckCoefficient F ζ hζ C R P H U a q with hAdef
      set B : ℂ := (Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
          (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
        ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
          (atlasLevel F ζ hζ C R P H U),
          (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹ with hBdef
      set D : ℂ := (Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ *
        ∑ ε : rootsOfUnity 3 F,
          (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ * e ε with hDdef
      have hA : (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd x))) : ℂ) * A = A := by
        rw [hAdef]
        exact deck_avg_invariance F ζ hζ C R P H U a x
      rw [show (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd x))) : ℂ) * ((A * B) * D) =
        (((KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
          ((parabolic F ζ hζ C R P H U a).inclusion
            (Multiplicative.ofAdd x))) : ℂ) * A) * B) * D from by ring, hA] ⟩
  map_add' := by
    intro e f
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_add, Pi.add_apply]
    simp only [projectedScalar, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c e
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_smul, Pi.smul_apply]
    letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
    have key : (∑ x : rootsOfUnity 3 F,
          (KPCuspGenuineMonodromy.chi F ζ hζ x : ℂ)⁻¹ * (c * e x)) =
        c * ∑ x : rootsOfUnity 3 F, (KPCuspGenuineMonodromy.chi F ζ hζ x : ℂ)⁻¹ * e x := by
      rw [show (∑ x : rootsOfUnity 3 F,
            (KPCuspGenuineMonodromy.chi F ζ hζ x : ℂ)⁻¹ * (c * e x)) =
          ∑ x : rootsOfUnity 3 F, c * ((KPCuspGenuineMonodromy.chi F ζ hζ x : ℂ)⁻¹ * e x) from
        Finset.sum_congr rfl (fun x _ => by ring), ← Finset.mul_sum]
    simp only [projectedScalar, Pi.smul_apply, smul_eq_mul, key, RingHom.id_apply]
    ring

theorem zeroProjection_formula (e : rootsOfUnity 3 F → ℂ)
    (z : KernelTorus F ζ hζ C R P H U a) :
    (zeroProjection F ζ hζ C R P H U a e).val z =
      projectedScalar F ζ hζ C R P H U a e :=
  rfl

theorem projectedScalar_stabilizer [FiniteDimensional ℂ S]
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (g : stabilizer F ζ hζ C R P H U a) :
    (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a g) : ℂ) *
      projectedScalar F ζ hζ C R P H U a
        (sheetEvaluation F ζ hζ C R P H U a ι s v) =
      projectedScalar F ζ hζ C R P H U a
        (sheetEvaluation F ζ hζ C R P H U a ι s v) := by
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  letI : Finite (TranslationDeck F ζ hζ C R P H U a) :=
    (monodromy F ζ hζ C R P H U a).finite_deck
  letI : Fintype (TranslationDeck F ζ hζ C R P H U a) := Fintype.ofFinite _
  letI : Fintype (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
    (atlasLevel F ζ hζ C R P H U)) := Fintype.ofFinite _
  have hsum : (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a g) : ℂ) *
      (∑ ε : rootsOfUnity 3 F, (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ *
        sheetEvaluation F ζ hζ C R P H U a ι s v ε) =
      ∑ ε : rootsOfUnity 3 F, (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ *
        sheetEvaluation F ζ hζ C R P H U a ι s v ε := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ε _
    rw [mul_left_comm, sheetEvaluation_stabilizer F ζ hζ C R P H U a ι s hs v g ε]
  let M : ℂ := ((Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
      ∑ q : TranslationDeck F ζ hζ C R P H U a, deckCoefficient F ζ hζ C R P H U a q) *
    ((Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
      (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
      ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U), (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹)
  let N : ℂ := ∑ ε : rootsOfUnity 3 F, (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ *
    sheetEvaluation F ζ hζ C R P H U a ι s v ε
  change (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a g) : ℂ) *
    (M * ((Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ * N)) = M *
      ((Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ * N)
  calc
    _ = M * ((Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ *
      ((KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a g) : ℂ) * N)) := by ring
    _ = _ := by rw [hsum]

def b [FiniteDimensional ℂ S] (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) :
    S →ₗ[ℂ] LocalZeroSections F ζ hζ C R P H U a where
  toFun v := ⟨fun _ => zeroProjection F ζ hζ C R P H U a
    (sheetEvaluation F ζ hζ C R P H U a ι s v), by
      intro g shape
      apply Subtype.ext
      funext z
      rw [(frequencies F ζ hζ C R P H U a).constantSystem.transition_formula g]
      simp only [zeroProjection_formula]
      exact (projectedScalar_stabilizer F ζ hζ C R P H U a ι s hs v g).symm⟩
  map_add' := by
    intro v w
    apply Subtype.ext
    funext shape
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [map_add (sheetEvaluation F ζ hζ C R P H U a ι s) v w, map_add]
  map_smul' := by
    intro c v
    apply Subtype.ext
    funext shape
    simp only [Submodule.coe_smul, Pi.smul_apply]
    rw [map_smul (sheetEvaluation F ζ hζ C R P H U a ι s) c v, map_smul]
    simp only [RingHom.id_apply]

theorem b_formula [FiniteDimensional ℂ S] (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (shape : KPCuspCharts.Shape F) :
    (b F ζ hζ C R P H U a ι s hs v).val shape =
      zeroProjection F ζ hζ C R P H U a
        (sheetEvaluation F ζ hζ C R P H U a ι s v) :=
  rfl

def W (s : ℂ) (v : S) (t : ℝ) (shape : KPCuspCharts.Shape F) :
    ZeroFiber F ζ hζ C R P H U a :=
  zeroProjection F ζ hζ C R P H U a
    (fun ε => identitySheet F ζ hζ C R P H U a ι s v t 0 shape ε)

theorem incoming_formula [FiniteDimensional ℂ S]
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (t : ℝ) (shape : KPCuspCharts.Shape F) :
    W F ζ hζ C R P H U a ι s v t shape =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s t •
        (b F ζ hζ C R P H U a ι s hs v).val shape := by
  rw [b_formula F ζ hζ C R P H U a ι s hs v shape]
  show zeroProjection F ζ hζ C R P H U a
      (fun ε => identitySheet F ζ hζ C R P H U a ι s v t 0 shape ε) = _
  have hfun : (fun ε => identitySheet F ζ hζ C R P H U a ι s v t 0 shape ε) =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s t •
        sheetEvaluation F ζ hζ C R P H U a ι s v := by
    funext ε
    rw [identitySheet_height F ζ hζ C R P H U a ι s hs v t 0 shape ε]
    rfl
  rw [hfun, map_smul]

end DedekindZetaZeroFree.KPContFlatCuspIncomingEvaluation

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.RadialHeightLowerBound
section








noncomputable section
open scoped Classical NumberField Matrix
open NumberField Matrix

namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
 def radialGL (t : ℝ) : KPChamberHeight.AdelGL F :=
  KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
    (KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun _ => (Real.exp t : ℂ)))
private lemma radial_infinite (t : ℝ) (w : InfinitePlace F) :
    GeneralLinearGroup.map (KPChamberHeight.infiniteEval F w) (radialGL F ζ hζ t) =
      KubotaRankTwo.d w.Completion
        (Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp t : ℂ))
          (by simpa using Real.exp_ne_zero t)) 1 := by
  have H := KPAdelicCoverRestrictedProduct.restrictedProjection_eval F ζ hζ
    (KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun _ => (Real.exp t : ℂ))) (Sum.inl w)
  change GeneralLinearGroup.map (KPChamberHeight.infiniteEval F w) (radialGL F ζ hζ t) =
    (KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
      (if hh : (Real.exp t : ℂ) = 0 then 1 else Units.mk0 _ _)).g at H
  simp only [show (Real.exp t : ℂ) ≠ 0 by exact_mod_cast Real.exp_ne_zero t, ↓reduceDIte] at H
  exact H

private lemma radial_finite (t : ℝ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    GeneralLinearGroup.map (KPChamberHeight.finiteEval F v) (radialGL F ζ hζ t) = 1 := by
  have H := KPAdelicCoverRestrictedProduct.restrictedProjection_eval F ζ hζ
    (KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun _ => (Real.exp t : ℂ))) (Sum.inr v)
  simpa [KPGlobalTorusFunctionData.archDiagonalTuple, KPAdelicCoverRestrictedProduct.matrixEval,
    KPAdelicCoverRestrictedProduct.adeleEval, KPChamberHeight.finiteEval, radialGL] using H

private lemma radial_local_lower {K : Type*} [NormedField K]
    (r : Fin 2 → K) (A : GL (Fin 2) K) (y : Kˣ)
    (t : ℝ) (hy : ‖(y : K)‖ = Real.exp t) (ht : 0 ≤ t) :
    Real.exp (-t) *
      (Real.sqrt (‖KPChamberHeight.rowAction r A 0‖ ^ 2 + ‖KPChamberHeight.rowAction r A 1‖ ^ 2) /
        Real.sqrt ‖(GeneralLinearGroup.det A : K)‖) ^ 2 ≤
      (Real.sqrt (‖KPChamberHeight.rowAction r (A * KubotaRankTwo.d K y 1) 0‖ ^ 2 +
        ‖KPChamberHeight.rowAction r (A * KubotaRankTwo.d K y 1) 1‖ ^ 2) /
        Real.sqrt ‖(GeneralLinearGroup.det (A * KubotaRankTwo.d K y 1) : K)‖) ^ 2 := by
  have hrow (j : Fin 2) : KPChamberHeight.rowAction r (A * KubotaRankTwo.d K y 1) j =
      if j = 0 then KPChamberHeight.rowAction r A 0 * (y : K) else KPChamberHeight.rowAction r A 1 := by
    fin_cases j <;>
      simp [KPChamberHeight.rowAction, GeneralLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, KubotaRankTwo.d, mul_add, add_mul, mul_assoc]
  have hdet : ‖(GeneralLinearGroup.det (A * KubotaRankTwo.d K y 1) : K)‖ =
      ‖(GeneralLinearGroup.det A : K)‖ * Real.exp t := by
    rw [map_mul, Units.val_mul, norm_mul]
    simp [KubotaRankTwo.d, GeneralLinearGroup.det, Matrix.det_fin_two, hy]
  rw [hrow 0, hrow 1, if_pos rfl, if_neg (by decide), norm_mul, hy, hdet,
    div_pow, div_pow, Real.sq_sqrt (norm_nonneg _),
    Real.sq_sqrt (mul_nonneg (norm_nonneg _) (Real.exp_pos t).le),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hd : 0 < ‖(GeneralLinearGroup.det A : K)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have he : 1 ≤ Real.exp t := Real.one_le_exp ht
  rw [Real.exp_neg]
  field_simp
  have he2 : 1 ≤ Real.exp t ^ 2 := one_le_pow₀ he
  have H := mul_le_mul_of_nonneg_right he2 (sq_nonneg ‖KPChamberHeight.rowAction r A 0‖)
  nlinarith

private lemma infinite_lower (r : Fin 2 → F) (A : KPChamberHeight.AdelGL F)
    (t : ℝ) (ht : 0 ≤ t) (w : InfinitePlace F) :
    Real.exp (-t) * KPChamberHeight.infiniteFactor F r A w ≤
      KPChamberHeight.infiniteFactor F r (A * radialGL F ζ hζ t) w := by
  have hy : ‖(InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp t : ℂ)‖ = Real.exp t := by
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)
    have H := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) (e.symm (Real.exp t : ℂ))
    change ‖e (e.symm (Real.exp t : ℂ))‖ = _ at H
    rw [e.apply_symm_apply] at H
    simpa using H.symm
  simp only [KPChamberHeight.infiniteFactor, KPChamberHeight.infiniteDegree,
    InfinitePlace.not_isReal_iff_isComplex.mpr (KPHilbert.infinite_isComplex F ζ hζ w), ↓reduceIte, map_mul,
    radial_infinite F ζ hζ t w]
  simpa only [map_mul] using radial_local_lower (fun i => algebraMap F w.Completion (r i))
    (GeneralLinearGroup.map (KPChamberHeight.infiniteEval F w) A)
    (Units.mk0 _ (by simpa using Real.exp_ne_zero t)) t hy ht

private lemma row_radial_lower (r : Fin 2 → F) (hr : r ≠ 0) (A : KPChamberHeight.AdelGL F)
    (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(KPCuspLogShape.dimension F : ℝ) * t) * KPChamberHeight.rowHeight F r A ≤
      KPChamberHeight.rowHeight F r (A * radialGL F ζ hζ t) := by
  have hf : ∀ v, KPChamberHeight.finiteFactor F r (A * radialGL F ζ hζ t) v =
      KPChamberHeight.finiteFactor F r A v := by
    intro v
    simp only [KPChamberHeight.finiteFactor, map_mul, radial_finite F ζ hζ t v, mul_one]
  simp only [KPChamberHeight.rowHeight, hf]
  have H := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun w => Real.exp (-t) * KPChamberHeight.infiniteFactor F r A w)
    (g := fun w => KPChamberHeight.infiniteFactor F r (A * radialGL F ζ hζ t) w)
    (fun w _ => mul_nonneg (Real.exp_pos _).le (by unfold KPChamberHeight.infiniteFactor; positivity))
    (fun w _ => infinite_lower F ζ hζ r A t ht w)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at H
  have hn : Fintype.card (InfinitePlace F) = KPCuspLogShape.dimension F := by
    have he := KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ
    simpa only [Fintype.card_fin, KPCuspLogShape.dimension] using Fintype.card_congr he
  rw [← Real.exp_nat_mul, hn] at H
  have hE : (KPCuspLogShape.dimension F : ℝ) * -t = -(KPCuspLogShape.dimension F : ℝ) * t := by ring
  rw [hE] at H
  have hp : 0 ≤ ∏ᶠ v, KPChamberHeight.finiteFactor F r A v := by
    apply finprod_nonneg
    intro v
    unfold KPChamberHeight.finiteFactor
    positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right H hp

private lemma radial_projection (t : ℝ) :
    KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ
      (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun _ => (Real.exp t : ℂ))) =
      ProjGenLinGroup.mk (radialGL F ζ hζ t) := by
  rfl

 def radialSection (t : ℝ) : KPSmoothActualFlowData.GInfinity F := fun w =>
  ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (Units.mk0 (Real.exp t : ℂ)
    (by exact_mod_cast Real.exp_ne_zero t)) 1)
private lemma section_radial (xb : KPCuspCharts.Cross F) (t : ℝ) :
    KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (xb,t)) =
      KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (xb,0)) *
        radialSection F t := by
  funext w
  change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _ * ProjGenLinGroup.mk _
  rw [← map_mul]
  congr 1
  apply Units.ext
  change KPContSectorArchSphericalFibers.sectionMatrix F ζ hζ (KPCuspCharts.toArch F (xb,t)) w =
    (KPContSectorArchSphericalFibers.sectionMatrix F ζ hζ (KPCuspCharts.toArch F (xb,0)) w) * _
  rw [KPContSectorArchSphericalFibers.sectionMatrix_formula,
    KPContSectorArchSphericalFibers.sectionMatrix_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KPCuspCharts.toArch, radialSection, KubotaRankTwo.d, Matrix.mul_apply,
      Fin.sum_univ_two, Real.exp_add, mul_comm]

private lemma height_radial_lower (ℓ : KPChamberHeight.Line F) (g : KPChamberHeight.AdelPGL F)
    (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(KPCuspLogShape.dimension F : ℝ) * t) * KPChamberHeight.height F ℓ g ≤
      KPChamberHeight.height F ℓ (g * ProjGenLinGroup.mk (radialGL F ζ hζ t)) := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [← map_mul, ← ℓ.mk_rep, KPChamberHeight.height_mk, KPChamberHeight.height_mk]
  exact row_radial_lower F ζ hζ ℓ.rep ℓ.rep_nonzero A t ht

 def zeroHeight (xb : KPCuspCharts.Cross F) : KPSmoothActualFlowData.G F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (xb,0)))
private lemma zeroHeight_continuous : Continuous (zeroHeight F ζ hζ) := by
  apply (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
  apply (KPContSectorArchSphericalFibers.section_continuous F ζ hζ).comp
  exact (KPCuspCharts.toArch_contDiff F).continuous.comp (continuous_id.prodMk continuous_const)

theorem movingRowHeight_lower
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (B : Set (KPCuspCharts.Cross F)) (hB : IsCompact B)
    (D : Set (KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ))
    (hD : IsCompact D) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (ℓ : KPChamberHeight.Line F) (xb : KPCuspCharts.Cross F), xb ∈ B →
        ∀ c ∈ D, ∀ (t : ℝ), 0 ≤ t →
          m * Real.exp (-(KPCuspLogShape.dimension F : ℝ) * t) *
              Projectivization.mulHeight ℓ ≤
            KPChamberHeight.height F ℓ
              (KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ
                (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
                  (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ
                    (KPCuspCharts.toArch F (xb, t))) * c.val)) := by
  let E : Set (KPChamberHeight.AdelPGL F) :=
    (fun p : KPCuspCharts.Cross F × KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ =>
      KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ (zeroHeight F ζ hζ p.1 * p.2.val)) '' (B ×ˢ D)
  have hE : IsCompact E := by
    apply (hB.prod hD).image
    apply (KPLiteralExceptionalResidue.coveredHeightProjection_continuous F ζ hζ).comp
    exact ((zeroHeight_continuous F ζ hζ).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  obtain ⟨m, M, hm, hmM, hbound⟩ := KPChamberHeight.compact_uniform_height F E hE
  refine ⟨m, hm, ?_⟩
  intro ℓ xb hxb c hc t ht
  have hmem : KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ (zeroHeight F ζ hζ xb * c.val) ∈ E :=
    ⟨(xb,c), ⟨hxb,hc⟩, rfl⟩
  have hb := (hbound ℓ _ hmem).1
  obtain ⟨CF, hCF, hcompare⟩ := KPChamberHeight.height_one_compare F
  have hh := (hcompare ℓ).2.1
  have H := height_radial_lower F ζ hζ ℓ
    (KPLiteralExceptionalResidue.coveredHeightProjection F ζ hζ (zeroHeight F ζ hζ xb * c.val)) t ht
  have hf : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (xb,t))) * c.val =
      (zeroHeight F ζ hζ xb * c.val) *
        KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun _ => (Real.exp t : ℂ)) := by
    rw [section_radial F ζ hζ xb t,
      (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    have hd : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (radialSection F t) =
      KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun _ => (Real.exp t : ℂ)) := by
      exact ChamberFlatCasimir.arch_diagonal_insertion F ζ hζ _ (fun _ => by exact_mod_cast Real.exp_ne_zero t)
    have hc' := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.insertion_commutes_cover
      F ζ hζ (radialSection F t) c
    change zeroHeight F ζ hζ xb * _ * c.val = _
    rw [mul_assoc, hc'.eq, ← mul_assoc, hd]
  rw [hf, map_mul, radial_projection F ζ hζ t]
  apply le_trans _ H
  have hb' := (mul_le_mul_of_nonneg_left hh hm.le).trans hb
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Cusps.HolomorphicZeroModeTransitions
section







noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContFlatCuspCoefficientTransition

open KPContFlatCuspIncomingEvaluation

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (a : Cusps F ζ hζ C R P H U)

def zeroFiberEvaluation : ZeroFiber F ζ hζ C R P H U a →ₗ[ℂ] ℂ where
  toFun f := f.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zeroFiberEvaluation_injective :
    Function.Injective (zeroFiberEvaluation F ζ hζ C R P H U a) := by
  intro f g h
  apply Subtype.ext
  funext z
  exact (f.property.2 z).trans (h.trans (g.property.2 z).symm)

instance zeroFiberNormedAddCommGroup : NormedAddCommGroup (ZeroFiber F ζ hζ C R P H U a) :=
  NormedAddCommGroup.induced _ ℂ (zeroFiberEvaluation F ζ hζ C R P H U a)
    (zeroFiberEvaluation_injective F ζ hζ C R P H U a)

instance zeroFiberNormedSpace : NormedSpace ℂ (ZeroFiber F ζ hζ C R P H U a) :=
  NormedSpace.induced ℂ _ ℂ (zeroFiberEvaluation F ζ hζ C R P H U a)

instance zeroFiberFiniteDimensional : FiniteDimensional ℂ (ZeroFiber F ζ hζ C R P H U a) :=
  (frequencies F ζ hζ C R P H U a).constantSystem.finiteDimensional

variable {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

 def stageCoordinates : S ≃ₗ[ℂ] (Fin (Module.finrank ℂ S) → ℂ) :=
  (Module.finBasis ℂ S).equivFun

 abbrev stageNormedAddCommGroup : NormedAddCommGroup S :=
  NormedAddCommGroup.induced _ _ (stageCoordinates (S := S)).toLinearMap
    (stageCoordinates (S := S)).injective

attribute [local instance] stageNormedAddCommGroup

 abbrev stageNormedSpace : NormedSpace ℂ S :=
  NormedSpace.induced ℂ _ _ (stageCoordinates (S := S)).toLinearMap

attribute [local instance] stageNormedSpace

variable (ι : S →ₗ[ℂ] KPContFlatCommonLevelKernel.CommonSphericalStage F ζ hζ U)

def frameCoefficient (shape : KPCuspCharts.Shape F) (s : ℂ) :
    S →L[ℂ] ZeroFiber F ζ hζ C R P H U a :=
  ((zeroProjection F ζ hζ C R P H U a).comp
    (sheetEvaluation F ζ hζ C R P H U a ι s)).toContinuousLinearMap

theorem frameCoefficient_formula (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (shape : KPCuspCharts.Shape F) :
    frameCoefficient F ζ hζ C R P H U a ι shape s v =
      (b F ζ hζ C R P H U a ι s hs v).val shape := by
  rfl

theorem locally_parallel (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (j : Fin (geometry F ζ hζ C R P H U a).atlas.chartCount) :
    IsLocallyConstant (fun shape : (geometry F ζ hζ C R P H U a).atlas.shapeLift j =>
      (b F ζ hζ C R P H U a ι s hs v).val shape.val) := by
  have h : (fun shape : (geometry F ζ hζ C R P H U a).atlas.shapeLift j =>
      (b F ζ hζ C R P H U a ι s hs v).val shape.val) =
      Function.const _ ((b F ζ hζ C R P H U a ι s hs v).val
        (Classical.arbitrary (KPCuspCharts.Shape F))) := by
    funext shape; rfl
  rw [h]
  exact IsLocallyConstant.const _

theorem transport_formula (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (g : stabilizer F ζ hζ C R P H U a) (shape : KPCuspCharts.Shape F) :
    let shape' := shape + KPCuspLogShape.logarithm F H.totallyComplex
      (parabolic F ζ hζ C R P H U a).E
      (parabolic F ζ hζ C R P H U a).integralUnits
      (Additive.ofMul ((parabolic F ζ hζ C R P H U a).ratio g))
    (b F ζ hζ C R P H U a ι s hs v).val shape' =
      (frequencies F ζ hζ C R P H U a).constantSystem.transport
        ((parabolic F ζ hζ C R P H U a).ratio g)
        ((b F ζ hζ C R P H U a ι s hs v).val shape) ∧
    ∀ z : KernelTorus F ζ hζ C R P H U a,
      ((b F ζ hζ C R P H U a ι s hs v).val shape').val z =
        (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a g) : ℂ) *
          ((b F ζ hζ C R P H U a ι s hs v).val shape).val
            ((monodromy F ζ hζ C R P H U a).monodromy g⁻¹ z) := by
  have h1 := (b F ζ hζ C R P H U a ι s hs v).property g shape
  refine ⟨h1, ?_⟩
  intro z
  rw [h1]
  exact (frequencies F ζ hζ C R P H U a).constantSystem.transition_formula g
    ((b F ζ hζ C R P H U a ι s hs v).val shape) z

 instance instFintypeCentralLevel
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    Fintype (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ U) :=
  Fintype.ofFinite _

 instance instFintypeRootsOfUnity : Fintype (rootsOfUnity 3 F) :=
  Fintype.ofFinite _

 def sheetComponent (ε : rootsOfUnity 3 F) :
    S →L[ℂ] (rootsOfUnity 3 F → ℂ) :=
  (((LinearMap.proj ε).comp (sheetEvaluation F ζ hζ C R P H U a ι 0)).smulRight
    (Pi.single ε (1 : ℂ))).toContinuousLinearMap

private lemma sheetEvaluation_toContinuousLinearMap_eq_sum (s : ℂ) :
    (sheetEvaluation F ζ hζ C R P H U a ι s).toContinuousLinearMap =
      ∑ ε : rootsOfUnity 3 F,
        Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
          (finiteRepresentative F ζ hζ C R P H U a ε).val : ℂ)) •
          sheetComponent F ζ hζ C R P H U a ι ε := by
  ext v ε'
  change sheetEvaluation F ζ hζ C R P H U a ι s v ε' =
    (∑ ε : rootsOfUnity 3 F,
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
        (finiteRepresentative F ζ hζ C R P H U a ε).val : ℂ)) •
        sheetComponent F ζ hζ C R P H U a ι ε) v ε'
  rw [sheetEvaluation_formula F ζ hζ C R P H U a ι s v ε']
  simp only [sum_apply, Finset.sum_apply, smul_apply, Pi.smul_apply, sheetComponent,
    LinearMap.coe_toContinuousLinearMap', LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single ε']
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne' hb]
    simp
  · intro h
    exact absurd (Finset.mem_univ ε') h

private lemma differentiableOn_postcompose
    {E₀ E₁ E₂ : Type*} [AddCommGroup E₀] [Module ℂ E₀] [TopologicalSpace E₀]
    [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    (T : E₁ →L[ℂ] E₂) {f : E₀ → E₁} {Ω : Set E₀}
    (hf : DifferentiableOn ℂ f Ω) : DifferentiableOn ℂ (fun x => T (f x)) Ω := by
  intro x hx
  obtain ⟨f', hf'⟩ := hf x hx
  refine ⟨T.comp f', ⟨?_⟩⟩
  have h := (T.isBigOTVS_fun_comp
    (f := fun p : E₀ × E₀ => f p.1 - f p.2 - f' (p.1 - p.2))).trans_isLittleOTVS
    (HasFDerivAtFilter.isLittleOTVS hf')
  simpa only [map_sub, ContinuousLinearMap.comp_apply] using h

theorem frameCoefficient_holomorphic
    (j : Fin (geometry F ζ hζ C R P H U a).atlas.chartCount)
    (shape : (geometry F ζ hζ C R P H U a).atlas.shapeLift j) :
    DifferentiableOn ℂ (frameCoefficient F ζ hζ C R P H U a ι shape.val)
      KPContinuation.spectralDomain := by
  let Z := (zeroProjection F ζ hζ C R P H U a).toContinuousLinearMap
  let W : rootsOfUnity 3 F → (S →L[ℂ] ZeroFiber F ζ hζ C R P H U a) :=
    fun ε => Z.comp (sheetComponent F ζ hζ C R P H U a ι ε)
  let T : (rootsOfUnity 3 F → ℂ) →ₗ[ℂ]
      (S →L[ℂ] ZeroFiber F ζ hζ C R P H U a) :=
    { toFun := fun c => ∑ ε, c ε • W ε
      map_add' := by
        intro c d
        ext v z
        simp only [sum_apply, smul_apply, Pi.smul_apply, add_apply,
          Pi.add_apply, Submodule.coe_sum, Submodule.coe_add, Submodule.coe_smul,
          Finset.sum_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c d
        ext v z
        simp only [sum_apply, smul_apply, Pi.smul_apply, Submodule.coe_sum,
          Submodule.coe_smul, Finset.sum_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc, RingHom.id_apply] }
  have hpi : DifferentiableOn ℂ
      (fun s : ℂ => fun ε : rootsOfUnity 3 F =>
        Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
          (finiteRepresentative F ζ hζ C R P H U a ε).val : ℂ)))
      KPContinuation.spectralDomain := by
    apply differentiableOn_pi.mpr
    intro ε
    exact (differentiableOn_id.mul_const _).cexp
  have h := differentiableOn_postcompose T.toContinuousLinearMap hpi
  apply h.congr
  intro s hs
  change frameCoefficient F ζ hζ C R P H U a ι shape.val s =
    ∑ ε : rootsOfUnity 3 F,
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
        (finiteRepresentative F ζ hζ C R P H U a ε).val : ℂ)) •
        Z.comp (sheetComponent F ζ hζ C R P H U a ι ε)
  have heq : frameCoefficient F ζ hζ C R P H U a ι shape.val s =
      Z.comp (sheetEvaluation F ζ hζ C R P H U a ι s).toContinuousLinearMap := by
    ext v
    rfl
  rw [heq, sheetEvaluation_toContinuousLinearMap_eq_sum F ζ hζ C R P H U a ι s,
    ContinuousLinearMap.comp_finsetSum]
  simp only [ContinuousLinearMap.comp_smul]

end DedekindZetaZeroFree.KPContFlatCuspCoefficientTransition

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.PrincipalProbes.CosetTermsAndNormalization
section






namespace DedekindZetaZeroFree.ProbeCoset
noncomputable section
open scoped Classical NumberField
open MeasureTheory IsDedekindDomain NumberField

variable {F : Type} [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance localProductMeasurable
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    MeasurableSpace (SLocalProduct F S) := borel _

def modulus (A : SArithmeticData F) (a : A.R) : ℝ :=
  (FiniteTransform.exteriorNorm A.R.toSubring a : ℝ)

def originalTerm (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (W0 : SLocalProduct F A.Sf → ℂ) (s a : A.R) (hs : s ≠ 0)
    (X : ℝ) (t : A.G1) (m : A.R) : ℂ := by
  letI := D.finiteResidue s hs
  exact (Real.sqrt (modulus A s) : ℂ)⁻¹ *
    FiniteTransform.gaussSum A.R.toSubring s (D.character s) D.additiveCharacter (-m) *
    D.character a (FiniteTransform.residueMap A.R.toSubring a m) *
    W0 (sLocalDiagonal F A.Sf (m : F) *
      NormalizedProbe.asLocalPoint A
        (((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X))⁻¹))

def frequencyPoint (A : SArithmeticData F) (s a : A.R)
    (X : ℝ) (t : A.G1) (h : A.R) : SLocalProduct F A.Sf :=
  NormalizedProbe.asLocalPoint A
      ((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X)) *
    sLocalDiagonal F A.Sf ((h : F) / ((s : F) * (a : F)))

def frequencyTerm (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (W0 : SLocalProduct F A.Sf → ℂ) (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (X : ℝ) (t : A.G1) (h : A.R) : ℂ := by
  letI := D.finiteResidue s hs
  letI := D.finiteResidue a ha
  exact FiniteTransform.finiteCoefficient A.R.toSubring s a h
      (D.character s) (D.character a) D.additiveCharacter *
    ProbeWeight.fourier F A.Sf e μ W0 (frequencyPoint A s a X t h)

structure Normalization (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS) where
  localMeasure : (v : ↥A.Sf) → Measure (v.val.adicCompletion F)
  localHaar : ∀ v, (localMeasure v).IsAddHaarMeasure
  localNormalization : PoissonS.LocalNormalization F A.Sf localMeasure
  traceConductor : PoissonS.TraceConductor F A.Sf P.finiteTrace
  containsDifferent : PoissonS.ContainsDifferent F A.Sf
  sameMeasure : P.additiveMeasure =
    Measure.map (PoissonS.localProductToSpace F A.Sf).symm
      (PoissonS.productMeasure F A.Sf localMeasure)

theorem modulus_pos (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    {a : A.R} (ha : a ≠ 0) : 0 < modulus A a := by
  letI := D.finiteResidue a ha
  rw [modulus, FiniteTransform.exteriorNorm, Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_pos_iff.mpr inferInstance

end
end DedekindZetaZeroFree.ProbeCoset

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.PrincipalProbes.FourierLatticeSummability
section






namespace DedekindZetaZeroFree.ProbeCoset
noncomputable section
open scoped Classical NumberField SchwartzMap
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

local instance (v : HeightOneSpectrum (RingOfIntegers F)) : MeasurableSpace (v.adicCompletion F) := borel _
local instance (S : Finset (HeightOneSpectrum (RingOfIntegers F))) : MeasurableSpace (SLocalProduct F S) := borel _
local instance (S : Finset (HeightOneSpectrum (RingOfIntegers F))) : BorelSpace (SLocalProduct F S) := ⟨rfl⟩
local instance (v : HeightOneSpectrum (RingOfIntegers F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private theorem annular_tensor (A : SArithmeticData F) (W : SLocalProduct F A.Sf → ℂ)
    (hw : ProbeWeight.IsAnnularTensor F A.Sf W) :
    ∃ (f : 𝓢(PoissonArch.Space F, ℂ)) (φ : (v : A.Sf) → v.val.adicCompletion F → ℂ),
      (∀ v, IsLocallyConstant (φ v)) ∧ (∀ v, HasCompactSupport (φ v)) ∧
      ∀ x, W ((PoissonS.localProductToSpace F A.Sf).symm x) = PoissonS.tensorFunction F A.Sf f φ x := by
  obtain ⟨r, c, φ, hr, hc, hφ, hW⟩ := hw
  let E := mixedEmbedding.euclidean.toMixed F
  let f : PoissonArch.Space F → ℂ := fun x => (∏ v, r v ((E x).1 v)) * ∏ v, c v ((E x).2 v)
  have hs : ContDiff ℝ (⊤ : ℕ∞) f := by
    apply ContDiff.mul
    · apply contDiff_prod
      intro v hv
      exact (hr v).1.comp ((contDiff_apply ℝ (fun _ => ℝ) v).comp (contDiff_fst.comp E.contDiff))
    · apply contDiff_prod
      intro v hv
      exact (hc v).1.comp ((contDiff_apply ℝ (fun _ => ℂ) v).comp (contDiff_snd.comp E.contDiff))
  let K := E ⁻¹' ((Set.pi Set.univ fun v => tsupport (r v)) ×ˢ (Set.pi Set.univ fun v => tsupport (c v)))
  have hK : IsCompact K := E.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_univ_pi fun v => (hr v).2.1).prod (isCompact_univ_pi fun v => (hc v).2.1))
  have ht : HasCompactSupport f := by
    apply HasCompactSupport.intro hK
    intro x hx
    by_contra hne
    have hp := mul_ne_zero_iff.mp hne
    apply hx
    constructor <;> intro v hv
    · exact subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hp.1) v (Finset.mem_univ _))
    · exact subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hp.2) v (Finset.mem_univ _))
  refine ⟨ht.toSchwartzMap hs, φ, fun v => (hφ v).1, fun v => (hφ v).2.1, ?_⟩
  intro x
  rw [hW]
  change _ = f x.1 * ∏ v, φ v (x.2 v)
  have he : InfiniteAdeleRing.ringEquiv_mixedSpace F ((PoissonS.localProductToSpace F A.Sf).symm x).1 = E x.1 := by
    rw [← PoissonArch.infiniteAdeleToSpace_coordinates]
    congr 1
    exact congrArg Prod.fst ((PoissonS.localProductToSpace F A.Sf).apply_symm_apply x)
  rw [he]
  rfl

private theorem trace_pair (A : SArithmeticData F) (u v : InfiniteAdeleRing F) :
    PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F u) (PoissonArch.infiniteAdeleToSpace F v) =
      ∑ w : InfinitePlace F, 2 * (InfinitePlace.Completion.extensionEmbedding w (u w * v w)).re := by
  letI : IsEmpty {w : InfinitePlace F // w.IsReal} := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place w)) w.property⟩
  simp only [PoissonArch.tracePairing, PoissonArch.infiniteAdeleToSpace_coordinates,
    InfiniteAdeleRing.ringEquiv_mixedSpace_apply, Finset.univ_eq_empty, Finset.sum_empty, zero_add, map_mul]
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun w => A.complex_place w))
  intro w
  rfl

private theorem fourier_transport (A : SArithmeticData F)
    (e : (v : A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : A.Sf) → Measure (v.val.adicCompletion F))
    (W : SLocalProduct F A.Sf → ℂ) (y : SLocalProduct F A.Sf) :
    ProbeWeight.fourier F A.Sf e
      (Measure.map (PoissonS.localProductToSpace F A.Sf).symm (PoissonS.productMeasure F A.Sf μ)) W y =
    PoissonS.fourierIntegral F A.Sf e μ (fun x => W ((PoissonS.localProductToSpace F A.Sf).symm x))
      (PoissonS.localProductToSpace F A.Sf y) := by
  let E : SLocalProduct F A.Sf ≃ₜ PoissonS.Space F A.Sf := (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.prodCongr (Homeomorph.refl _)
  rw [ProbeWeight.fourier]
  change (∫ x, W x * ProbeAdditive.phase F A.Sf e (-x * y) ∂Measure.map E.symm _) = _
  rw [show (E.symm : PoissonS.Space F A.Sf → SLocalProduct F A.Sf) = E.symm.toMeasurableEquiv from rfl,
    integral_map_equiv E.symm.toMeasurableEquiv]
  unfold PoissonS.fourierIntegral
  apply integral_congr_ae
  filter_upwards [] with x
  unfold ProbeAdditive.phase ProbeAdditive.archPhase
  have ht := trace_pair A (- (E.symm x).1) y.1
  have hx : PoissonArch.infiniteAdeleToSpace F (E.symm x).1 = x.1 := by
    exact congrArg Prod.fst (E.apply_symm_apply x)
  have hy : (PoissonS.localProductToSpace F A.Sf y).1 = PoissonArch.infiniteAdeleToSpace F y.1 := rfl
  rw [map_neg, hx, PoissonArch.tracePairing_eq_inner, inner_neg_left, ← PoissonArch.tracePairing_eq_inner] at ht
  simp only [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  change W (E.symm x) * (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I *
    ((∑ w : InfinitePlace F, 2 * (InfinitePlace.Completion.extensionEmbedding w
      ((-(E.symm x).1) w * y.1 w)).re : ℝ) : ℂ)) * ∏ v, (e v (-x.2 v * y.2 v) : ℂ)) = _
  rw [← ht]
  simp only [hy, Complex.ofReal_neg]
  rw [← mul_assoc]
  congr 1
  congr 1
  congr 1
  push_cast
  ring

theorem raw_fourier_norm_summable
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (N : Normalization A σ η hS P)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (X : ℝ) (hX : 0 < X) (t : A.G1) :
    Summable (fun h : A.R =>
      ‖ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0
        (frequencyPoint A s a X t h)‖) := by
  letI : ∀ v, (N.localMeasure v).IsAddHaarMeasure := N.localHaar
  obtain ⟨f, φ, hl, hc, hW⟩ := annular_tensor A P.W0 P.annular
  let d0 : A.G := (t : A.G) * NormalizedProbe.radialSection A (modulus A s * X)
  let d : (SLocalProduct F A.Sf)ˣ :=
    ((MulEquiv.piUnits).symm.prodCongr (MulEquiv.piUnits).symm).trans
      (MulEquiv.prodUnits).symm d0
  have hd : d.val = NormalizedProbe.asLocalPoint A d0 := rfl
  obtain ⟨g, ψ, hg, hψ, hψl, hψc, hfun⟩ :=
    PoissonS.tensorFunction_local_dilation_bruhatSchwartz F A.Sf f φ hl hc d
  have hp : (s : F) * (a : F) ≠ 0 := mul_ne_zero (by exact_mod_cast hs) (by exact_mod_cast ha)
  have hsum := PoissonS.summable_norm_fourierIntegral_tensorFunction_lattice F A.Sf
    P.finiteTrace N.localMeasure P.continuousTrace
    (PoissonS.ScaleShift.traceConductor_nontrivial F A.Sf P.finiteTrace N.traceConductor)
    g ψ hψl hψc ((s : F) * (a : F)) hp
  let i : A.R → PoissonS.lattice F A.Sf ((s : F) * (a : F))⁻¹ := fun h =>
    ⟨PoissonS.diagonalHom F A.Sf (((s : F) * (a : F))⁻¹ * (h : F)), by
      exact AddSubgroup.mem_map.mpr ⟨(h : F), h.property, rfl⟩⟩
  have hi : Function.Injective i := by
    intro x y hxy
    have he := congrArg (fun z : PoissonS.lattice F A.Sf ((s : F) * (a : F))⁻¹ =>
      mixedEmbedding.euclidean.toMixed F z.val.1) hxy
    change mixedEmbedding F (((s : F) * (a : F))⁻¹ * (x : F)) =
      mixedEmbedding F (((s : F) * (a : F))⁻¹ * (y : F)) at he
    rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp] at he
    have he' := (algebraMap F (InfiniteAdeleRing F)).injective
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).injective he)
    apply Subtype.ext
    exact mul_left_cancel₀ (inv_ne_zero hp) he'
  have hsum' := hsum.comp_injective hi
  have hscale (h : A.R) :
      PoissonS.fourierIntegral F A.Sf P.finiteTrace N.localMeasure (PoissonS.tensorFunction F A.Sf g ψ) (i h) =
        (PoissonS.localDilationModule F A.Sf d : ℂ) *
        ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0 (frequencyPoint A s a X t h) := by
    rw [← show (fun x => PoissonS.tensorFunction F A.Sf f φ (PoissonS.localDilation F A.Sf d⁻¹ x)) =
      PoissonS.tensorFunction F A.Sf g ψ from funext hfun]
    rw [PoissonS.fourierIntegral_local_dilation F A.Sf P.finiteTrace N.localMeasure P.continuousTrace f φ hl hc d]
    congr 1
    rw [N.sameMeasure, fourier_transport]
    simp_rw [hW]
    congr 1
    apply (PoissonS.localProductToSpace F A.Sf).symm.injective
    simp only [PoissonS.localDilation, AddEquiv.symm_apply_apply]
    rw [hd]
    congr 1
    change (PoissonS.localProductToSpace F A.Sf).symm
      (PoissonS.diagonalHom F A.Sf (((s : F) * (a : F))⁻¹ * (h : F))) =
      sLocalDiagonal F A.Sf ((h : F) / ((s : F) * (a : F)))
    have he : PoissonS.localProductToSpace F A.Sf (sLocalDiagonal F A.Sf ((h : F) / ((s : F) * (a : F)))) =
      PoissonS.diagonalHom F A.Sf (((s : F) * (a : F))⁻¹ * (h : F)) := by
      rw [div_eq_mul_inv, mul_comm (h : F)]
      apply Prod.ext
      · apply (mixedEmbedding.euclidean.toMixed F).injective
        change (mixedEmbedding.euclidean.toMixed F)
          (PoissonArch.infiniteAdeleToSpace F (algebraMap F (InfiniteAdeleRing F) _)) =
            (mixedEmbedding.euclidean.toMixed F) ((mixedEmbedding.euclidean.toMixed F).symm _)
        rw [PoissonArch.infiniteAdeleToSpace_coordinates, ContinuousLinearEquiv.apply_symm_apply]
        exact (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp (K := F)).symm
      · rfl
    exact (PoissonS.localProductToSpace F A.Sf).symm_apply_eq.mpr he.symm
  have hpos : 0 < PoissonS.localDilationModule F A.Sf d := by
    unfold PoissonS.localDilationModule
    apply mul_pos
    · rw [InfiniteAdeleRing.norm_def]
      apply Finset.prod_pos
      intro v hv
      exact pow_pos (norm_pos_iff.mpr (Units.ne_zero ((Units.map (Pi.evalRingHom _ v).toMonoidHom)
        ((Units.map (RingHom.fst _ _).toMonoidHom) d)))) _
    · apply Finset.prod_pos
      intro v hv
      let dv : (v.val.adicCompletion F)ˣ := Units.map
        ((Pi.evalRingHom _ v).comp (RingHom.snd _ _)).toMonoidHom d
      exact norm_pos_iff.mpr (show (d.val.2 v) ≠ 0 from Units.ne_zero dv)
  simp only [Function.comp_def, hscale, norm_mul] at hsum'
  exact (summable_mul_left_iff (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hpos.ne'))).mp hsum'

end
end DedekindZetaZeroFree.ProbeCoset

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.PrincipalProbes.ResidueSummationAndPrimitivity
section








namespace DedekindZetaZeroFree.ProbeCoset
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

local instance bridgeCompletionMeasurable (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
local instance bridgeLocalProductMeasurable
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    MeasurableSpace (SLocalProduct F S) := borel _

local instance bridgeCompletionBorel (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩
local instance bridgeLocalProductBorel
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    BorelSpace (SLocalProduct F S) := ⟨rfl⟩

theorem raw_tracePhase_eq (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (u v : SLocalProduct F A.Sf) :
    PoissonS.tracePhase F A.Sf e (PoissonS.localProductToSpace F A.Sf u)
      (PoissonS.localProductToSpace F A.Sf v) =
      ProbeAdditive.phase F A.Sf e (u * v) := by
  have ht : PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F u.1)
      (PoissonArch.infiniteAdeleToSpace F v.1) =
      ∑ w : InfinitePlace F, 2 * (InfinitePlace.Completion.extensionEmbedding w
        (u.1 w * v.1 w)).re := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace F => w.IsReal)]
    unfold PoissonArch.tracePairing
    rw [PoissonArch.infiniteAdeleToSpace_coordinates,
      PoissonArch.infiniteAdeleToSpace_coordinates]
    dsimp only
    congr 1
    · apply Finset.sum_congr rfl
      intro w hw
      exact (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place w.val)
        w.property).elim
    · rw [Finset.mul_sum]
      apply Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun w : InfinitePlace F =>
          InfinitePlace.not_isReal_iff_isComplex).symm
      intro w
      simp only [InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply,
        map_mul]
      rfl
  unfold PoissonS.tracePhase ProbeAdditive.phase ProbeAdditive.archPhase
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F u.1)
        (PoissonArch.infiniteAdeleToSpace F v.1) : ℂ)) * _ = _
  rw [ht]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

theorem raw_diagonal_tracePhase_eq (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS) (x y : F) :
    PoissonS.tracePhase F A.Sf P.finiteTrace (PoissonS.diagonalHom F A.Sf x)
      (PoissonS.diagonalHom F A.Sf y) = P.coefficients.additiveCharacter (x * y) := by
  rw [P.sameTrace]
  have hd (z : F) : PoissonS.diagonalHom F A.Sf z =
      PoissonS.localProductToSpace F A.Sf (sLocalDiagonal F A.Sf z) := by
    apply Prod.ext
    · apply (mixedEmbedding.euclidean.toMixed F).injective
      change (mixedEmbedding.euclidean.toMixed F)
          ((mixedEmbedding.euclidean.toMixed F).symm (mixedEmbedding F z)) =
        (mixedEmbedding.euclidean.toMixed F) (PoissonArch.infiniteAdeleToSpace F
          ((sLocalDiagonal F A.Sf z).1))
      rw [ContinuousLinearEquiv.apply_symm_apply,
        PoissonArch.infiniteAdeleToSpace_coordinates]
      have hfst : (sLocalDiagonal F A.Sf z).1 = algebraMap F (InfiniteAdeleRing F) z := by
        funext w
        rw [sLocalDiagonal_infinite]
        rfl
      rw [hfst, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    · rfl
  rw [hd, hd, raw_tracePhase_eq]
  congr 1
  exact (sLocalDiagonal F A.Sf).map_mul x y |>.symm

theorem raw_fourier_coordinate_eq (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (N : Normalization A σ η hS P) (y : SLocalProduct F A.Sf) :
    ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0 y =
      PoissonS.fourierIntegral F A.Sf P.finiteTrace N.localMeasure
        (fun x => P.W0 ((PoissonS.localProductToSpace F A.Sf).symm x))
        (PoissonS.localProductToSpace F A.Sf y) := by
  let E : SLocalProduct F A.Sf ≃ₜ PoissonS.Space F A.Sf :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.prodCongr (Homeomorph.refl _)
  have hE : E.toEquiv = (PoissonS.localProductToSpace F A.Sf).toEquiv := rfl
  rw [ProbeWeight.fourier, N.sameMeasure]
  change (∫ x, P.W0 x * ProbeAdditive.phase F A.Sf P.finiteTrace (-x * y)
      ∂Measure.map E.symm (PoissonS.productMeasure F A.Sf N.localMeasure)) = _
  rw [E.symm.measurableEmbedding.integral_map]
  unfold PoissonS.fourierIntegral
  apply integral_congr_ae
  filter_upwards [] with x
  rw [show ProbeAdditive.phase F A.Sf P.finiteTrace
      (-E.symm x * y) = PoissonS.tracePhase F A.Sf P.finiteTrace
        (-x) (PoissonS.localProductToSpace F A.Sf y) by
    rw [← raw_tracePhase_eq A P.finiteTrace]
    change PoissonS.tracePhase F A.Sf P.finiteTrace
      (PoissonS.localProductToSpace F A.Sf (-((PoissonS.localProductToSpace F A.Sf).symm x)))
      (PoissonS.localProductToSpace F A.Sf y) = _
    rw [map_neg, AddEquiv.apply_symm_apply]]
  simp only [PoissonS.tracePhase, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
    PoissonArch.tracePairing_eq_inner, inner_neg_left, Complex.ofReal_neg]
  rw [← mul_assoc]
  change P.W0 ((PoissonS.localProductToSpace F A.Sf).symm x) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * -_) * _ = _
  congr 2
  congr 1
  ring

theorem raw_annular_tensor_coordinates (A : SArithmeticData F) (W : SLocalProduct F A.Sf → ℂ)
    (hW : ProbeWeight.IsAnnularTensor F A.Sf W) :
    ∃ (f : SchwartzMap (PoissonArch.Space F) ℂ)
      (φ : (v : ↥A.Sf) → v.val.adicCompletion F → ℂ),
      (∀ v, IsLocallyConstant (φ v)) ∧ (∀ v, HasCompactSupport (φ v)) ∧
      ∀ x, W ((PoissonS.localProductToSpace F A.Sf).symm x) =
        PoissonS.tensorFunction F A.Sf f φ x := by
  letI : NumberField.IsTotallyComplex F := ⟨A.complex_place⟩
  letI : IsEmpty {v : InfinitePlace F // v.IsReal} :=
    ⟨fun v => (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place v.val)) v.property⟩
  obtain ⟨fr, fc, ff, hr, hc, hf, hw⟩ := hW
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (TateTensorProfile.archTensor F fc) := by
    apply contDiff_prod
    intro v _
    exact (hc v).1.comp ((contDiff_apply ℝ (fun _ => ℂ) v).comp
      (contDiff_snd.comp (mixedEmbedding.euclidean.toMixed F).contDiff))
  let Kc := Set.pi Set.univ (fun v => tsupport (fc v))
  let K := (mixedEmbedding.euclidean.toMixed F) ⁻¹'
    ((Set.univ : Set ((v : {v : InfinitePlace F // v.IsReal}) → ℝ)) ×ˢ Kc)
  have hK : IsCompact K :=
    (mixedEmbedding.euclidean.toMixed F).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ.prod (isCompact_univ_pi (fun v => (hc v).2.1)))
  have hco : HasCompactSupport (TateTensorProfile.archTensor F fc) := by
    refine HasCompactSupport.intro hK ?_
    intro x hx
    by_contra hn
    apply hx
    refine ⟨Set.mem_univ _, ?_⟩
    intro v _
    exact subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hn) v (Finset.mem_univ v))
  refine ⟨hco.toSchwartzMap hsm, ff, fun v => (hf v).1, fun v => (hf v).2.1, ?_⟩
  intro x
  rw [hw]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  change (∏ v, fc v ((InfiniteAdeleRing.ringEquiv_mixedSpace F
    ((PoissonArch.infiniteAdeleToSpace F).symm x.1)).2 v)) * (∏ v, ff v (x.2 v)) =
    TateTensorProfile.archTensor F fc x.1 * (∏ v, ff v (x.2 v))
  rw [TateTensorProfile.archTensor]
  have hh := PoissonArch.infiniteAdeleToSpace_coordinates F
    ((PoissonArch.infiniteAdeleToSpace F).symm x.1)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hh
  rw [hh]

theorem raw_productModule_eq_modulus (A : SArithmeticData F) (a : A.R) (ha : a ≠ 0) :
    PoissonS.productModule F A.Sf (a : F) = ProbeCoset.modulus A a := by
  exact (sProductModulus_eq_principalIdeal_index F A.Sf a ha).2

def raw_localUnits (A : SArithmeticData F) : A.G ≃* (SLocalProduct F A.Sf)ˣ :=
  ((MulEquiv.piUnits).symm.prodCongr (MulEquiv.piUnits).symm).trans
    (MulEquiv.prodUnits).symm

theorem raw_localDilationModule_eq_norm (A : SArithmeticData F) (g : A.G) :
    PoissonS.localDilationModule F A.Sf (raw_localUnits A g) = A.norm g := by
  unfold PoissonS.localDilationModule SArithmeticData.norm
  congr 1
  change ‖((raw_localUnits A g).val).1‖ = _
  rw [InfiniteAdeleRing.norm_def]
  apply Finset.prod_congr rfl
  intro v _
  rw [(A.complex_place v).mult_eq_two]
  rfl

 theorem raw_diagonal_coordinates (A : SArithmeticData F) (z : F) : PoissonS.diagonalHom F A.Sf z =
      PoissonS.localProductToSpace F A.Sf (sLocalDiagonal F A.Sf z) := by
    apply Prod.ext
    · apply (mixedEmbedding.euclidean.toMixed F).injective
      change (mixedEmbedding.euclidean.toMixed F)
          ((mixedEmbedding.euclidean.toMixed F).symm (mixedEmbedding F z)) =
        (mixedEmbedding.euclidean.toMixed F) (PoissonArch.infiniteAdeleToSpace F
          ((sLocalDiagonal F A.Sf z).1))
      rw [ContinuousLinearEquiv.apply_symm_apply,
        PoissonArch.infiniteAdeleToSpace_coordinates]
      have hfst : (sLocalDiagonal F A.Sf z).1 = algebraMap F (InfiniteAdeleRing F) z := by
        funext w
        rw [sLocalDiagonal_infinite]
        rfl
      rw [hfst, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    · rfl

 theorem raw_scalar_diagonal (A : SArithmeticData F) (c x : F) :
    PoissonS.ScaleShift.scalarAction F A.Sf c (PoissonS.diagonalHom F A.Sf x) =
      PoissonS.diagonalHom F A.Sf (c*x) := by
  rw [raw_diagonal_coordinates, raw_diagonal_coordinates]
  unfold PoissonS.ScaleShift.scalarAction
  change PoissonS.localProductToSpace F A.Sf
    (sLocalDiagonal F A.Sf c * (PoissonS.localProductToSpace F A.Sf).symm
      (PoissonS.localProductToSpace F A.Sf (sLocalDiagonal F A.Sf x))) = _
  rw [AddEquiv.symm_apply_apply, ← map_mul]

 theorem raw_tsum_scalar_lattice (A : SArithmeticData F) (c : Fˣ) (f : PoissonS.Space F A.Sf → ℂ) :
    (∑' m : PoissonS.lattice F A.Sf (c : F), f m) =
      ∑' n : A.R, f (PoissonS.diagonalHom F A.Sf ((c : F)*(n : F))) := by
  have hr := PoissonS.ScaleShift.tsum_scalar_lattice F A.Sf c 1 f
  rw [mul_one] at hr
  rw [← hr, ← (PoissonS.ScaleShift.diagonalLatticeEquiv F A.Sf).tsum_eq]
  apply tsum_congr
  intro n
  change f (PoissonS.ScaleShift.scalarAction F A.Sf (c : F)
    (PoissonS.diagonalHom F A.Sf (n : F))) = _
  rw [raw_scalar_diagonal]

set_option maxHeartbeats 800000 in
 theorem raw_translate_dilate_poisson (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (N : Normalization A σ η hS P)
    (c : Fˣ) (b : F) (d : (SLocalProduct F A.Sf)ˣ) :
    (∑' n : A.R, P.W0 (sLocalDiagonal F A.Sf ((c : F)*(n : F)+b) * d⁻¹.val)) =
      ((PoissonS.productModule F A.Sf (c : F))⁻¹ : ℂ) *
      (PoissonS.localDilationModule F A.Sf d : ℂ) *
      ∑' h : A.R, P.coefficients.additiveCharacter (((c⁻¹ : Fˣ) : F)*(h : F)*b) *
        ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0
          (d.val * sLocalDiagonal F A.Sf (((c⁻¹ : Fˣ) : F)*(h : F))) := by
  letI := N.localHaar
  obtain ⟨f, φ, hl, hs, hw⟩ := raw_annular_tensor_coordinates A P.W0 P.annular
  obtain ⟨g, ψ, hga, hψ, hψl, hψs, hfun⟩ :=
    PoissonS.tensorFunction_local_dilation_bruhatSchwartz F A.Sf f φ hl hs d
  have hdiag (r : A.R) : PoissonS.tracePhase F A.Sf P.finiteTrace
      (PoissonS.diagonalHom F A.Sf (r : F)) (PoissonS.diagonalHom F A.Sf 1) = 1 := by
    rw [raw_diagonal_tracePhase_eq]
    rw [mul_one, P.sameTrace]
    exact P.traceCompatible r
  have hp := PoissonS.poisson_scale_shift F A.Sf N.containsDifferent P.finiteTrace
    N.localMeasure P.continuousTrace N.traceConductor N.localNormalization hdiag
    g ψ hψl hψs c (PoissonS.diagonalHom F A.Sf b) 0
  rw [raw_tsum_scalar_lattice A c (fun x => PoissonS.tensorFunction F A.Sf g ψ
    (x + PoissonS.diagonalHom F A.Sf b) * PoissonS.tracePhase F A.Sf P.finiteTrace 0 x),
    raw_tsum_scalar_lattice A c⁻¹ (fun x => PoissonS.tracePhase F A.Sf P.finiteTrace (x-0)
      (PoissonS.diagonalHom F A.Sf b) * PoissonS.fourierIntegral F A.Sf P.finiteTrace
      N.localMeasure (PoissonS.tensorFunction F A.Sf g ψ) (x-0))] at hp
  have hgf : PoissonS.tensorFunction F A.Sf g ψ =
      (fun x => PoissonS.tensorFunction F A.Sf f φ (PoissonS.localDilation F A.Sf d⁻¹ x)) :=
    funext fun x => (hfun x).symm
  simp only [sub_zero] at hp
  have hzero (x : PoissonS.Space F A.Sf) : PoissonS.tracePhase F A.Sf P.finiteTrace 0 x = 1 := by
    simp [PoissonS.tracePhase, PoissonArch.tracePairing, map_zero]
  simp only [hzero, mul_one, hgf] at hp
  simp_rw [PoissonS.fourierIntegral_local_dilation F A.Sf P.finiteTrace N.localMeasure
    P.continuousTrace f φ hl hs d] at hp
  have hleft : (∑' n : A.R, P.W0 (sLocalDiagonal F A.Sf ((c : F)*(n : F)+b) * d⁻¹.val)) =
      ∑' n : A.R, PoissonS.tensorFunction F A.Sf f φ
        (PoissonS.localDilation F A.Sf d⁻¹
          (PoissonS.diagonalHom F A.Sf ((c : F)*(n : F)) + PoissonS.diagonalHom F A.Sf b)) := by
    apply tsum_congr
    intro n
    rw [← map_add, raw_diagonal_coordinates, ← hw]
    simp only [PoissonS.localDilation, AddEquiv.symm_apply_apply]
    rw [mul_comm]
  rw [hleft, hp]
  rw [mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro h
  rw [raw_diagonal_tracePhase_eq]
  rw [mul_assoc, mul_left_comm _ (PoissonS.localDilationModule F A.Sf d : ℂ)]
  congr 1
  have hW : PoissonS.tensorFunction F A.Sf f φ =
      (fun x => P.W0 ((PoissonS.localProductToSpace F A.Sf).symm x)) := funext fun x => (hw x).symm
  rw [hW, raw_fourier_coordinate_eq A σ η hS P N, raw_diagonal_coordinates]
  simp only [PoissonS.localDilation, AddEquiv.symm_apply_apply]

def raw_residueCosetEquiv (A : SArithmeticData F) (s a : A.R)
    (hs : s ≠ 0) (ha : a ≠ 0) (r : FiniteTransform.Residue A.R.toSubring (s*a)) :
    A.R ≃ {m : A.R // FiniteTransform.residueMap A.R.toSubring (s*a) m = r} := by
  let l := (FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r
  have hl : FiniteTransform.residueMap A.R.toSubring (s*a) l = r :=
    (FiniteTransform.canonicalLifts A.R.toSubring (s*a)).property r
  let f (n : A.R) : {m : A.R // FiniteTransform.residueMap A.R.toSubring (s*a) m = r} :=
    ⟨l + (s*a)*n, by
      rw [← hl]
      apply Ideal.Quotient.eq.mpr
      apply Ideal.mem_span_singleton.mpr
      exact ⟨n, by ring⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have hh : l + (s*a)*x = l + (s*a)*y := congrArg Subtype.val h
    exact mul_left_cancel₀ (mul_ne_zero hs ha) (add_left_cancel hh)
  · intro m
    have hh : FiniteTransform.residueMap A.R.toSubring (s*a) m.val =
        FiniteTransform.residueMap A.R.toSubring (s*a) l := m.property.trans hl.symm
    obtain ⟨n, hn⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hh)
    refine ⟨n, Subtype.ext ?_⟩
    change l + (s*a)*n = m.val
    rw [← hn]
    ring

theorem raw_tsum_residueCoset (A : SArithmeticData F) (s a : A.R)
    (hs : s ≠ 0) (ha : a ≠ 0) (r : FiniteTransform.Residue A.R.toSubring (s*a))
    (w : A.R → ℂ) :
    (∑' m : {m : A.R // FiniteTransform.residueMap A.R.toSubring (s*a) m = r}, w m.val) =
    ∑' n : A.R, w ((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r + (s*a)*n) :=
  ((raw_residueCosetEquiv A s a hs ha r).tsum_eq (fun m => w m.val)).symm

theorem raw_productModule_mul (A : SArithmeticData F) (x y : F) :
    PoissonS.productModule F A.Sf (x*y) =
      PoissonS.productModule F A.Sf x * PoissonS.productModule F A.Sf y := by
  simp only [PoissonS.productModule, map_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem raw_localUnits_point (A : SArithmeticData F) (g : A.G) :
    (raw_localUnits A g).val = NormalizedProbe.asLocalPoint A g := rfl

theorem raw_norm_mul (A : SArithmeticData F) (g h : A.G) : A.norm (g*h) = A.norm g * A.norm h := by
  simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    Units.val_mul, _root_.norm_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem raw_residue_poisson
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (N : Normalization A σ η hS P)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (X : ℝ) (hX : 0 < X) (t : A.G1)
    (r : FiniteTransform.Residue A.R.toSubring (s*a)) :
    (∑' m : {m : A.R // FiniteTransform.residueMap A.R.toSubring (s*a) m = r},
      P.W0 (sLocalDiagonal F A.Sf (m.val : F) * NormalizedProbe.asLocalPoint A
        (((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X))⁻¹))) =
    ((X / modulus A a : ℝ) : ℂ) *
      ∑' h : A.R, P.coefficients.additiveCharacter ((h : F) *
        (((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r) : F) /
          ((s : F)*(a : F))) *
        ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0
          (frequencyPoint A s a X t h) := by
  let c : Fˣ := Units.mk0 ((s : F)*(a : F)) (mul_ne_zero (by exact_mod_cast hs) (by exact_mod_cast ha))
  let b : A.R := (FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r
  let d : (SLocalProduct F A.Sf)ˣ := raw_localUnits A
    ((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X))
  have hd : PoissonS.localDilationModule F A.Sf d = modulus A s * X := by
    rw [raw_localDilationModule_eq_norm, raw_norm_mul]
    rw [show A.norm (t : A.G) = 1 from t.property, one_mul]
    rw [NormalizedProbe.radialSection, dif_pos (mul_pos (modulus_pos A P.coefficients hs) hX)]
    exact A.norm_radialSection _ _
  have hc : PoissonS.productModule F A.Sf (c : F) = modulus A s * modulus A a := by
    rw [show (c : F) = (s : F)*(a : F) from rfl, raw_productModule_mul,
      raw_productModule_eq_modulus A s hs, raw_productModule_eq_modulus A a ha]
  have hscalar : ((PoissonS.productModule F A.Sf (c : F))⁻¹ : ℂ) *
      (PoissonS.localDilationModule F A.Sf d : ℂ) = ((X / modulus A a : ℝ) : ℂ) := by
    rw [hd, hc, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    field_simp [(modulus_pos A P.coefficients hs).ne', (modulus_pos A P.coefficients ha).ne']
  have hp := raw_translate_dilate_poisson A σ η hS P N c (b : F) d
  rw [hscalar] at hp
  rw [raw_tsum_residueCoset A s a hs ha r (fun m => P.W0
    (sLocalDiagonal F A.Sf (m : F) * NormalizedProbe.asLocalPoint A
      (((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X))⁻¹)))]
  calc
    _ = ∑' n : A.R, P.W0 (sLocalDiagonal F A.Sf ((c : F)*(n : F)+(b : F)) * d⁻¹.val) := by
      apply tsum_congr
      intro n
      have hinv : d⁻¹.val = NormalizedProbe.asLocalPoint A
        (((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X))⁻¹) := rfl
      rw [hinv]
      have heq : (((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r +
          (s*a)*n : A.R) : F) = (c : F)*(n : F)+(b : F) := by
        change (b : F) + ((s : F)*(a : F))*(n : F) = (c : F)*(n : F)+(b : F)
        dsimp [c]
        ring
      rw [heq]
    _ = _ := hp
    _ = _ := by
      congr 1
      apply tsum_congr
      intro h
      have hfreq : d.val * sLocalDiagonal F A.Sf (((c⁻¹ : Fˣ) : F)*(h : F)) =
          frequencyPoint A s a X t h := by
        rw [frequencyPoint, ← raw_localUnits_point]
        congr 2
        simp only [c, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [div_eq_mul_inv, mul_comm]
      rw [hfreq]
      congr 2
      simp only [c, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [div_eq_mul_inv]
      ring

theorem raw_principal_additiveCharacter_primitive
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (N : Normalization A σ η hS P)
    (s : A.R) (hs : s ≠ 0) :
    FiniteTransform.IsPrimitiveAt A.R.toSubring s P.coefficients.additiveCharacter := by
  classical
  have hfield (x : F) : P.coefficients.additiveCharacter x =
      (sLocalTraceCharacter F A.Sf (sLocalDiagonal F A.Sf x) : ℂ) := by
    rw [P.sameTrace]
    exact TateSLocalComparison.compatible_phase_eq_trace F A P.finiteTrace
      P.continuousTrace P.traceCompatible _
  intro k hk
  by_contra h
  push Not at h
  have hall : ∀ j : A.R,
      sLocalTraceCharacter F A.Sf
        (sLocalDiagonal F A.Sf ((k : F) * (j : F) / (s : F))) = 1 := by
    intro j
    apply Subtype.ext
    simpa only [hfield, Circle.coe_one] using h j
  have htest : ∀ m : sIntegerRing F A.Sf,
      sLocalTraceCharacter F A.Sf
        (sLocalDiagonal F A.Sf ((k : F) / (s : F)) * sIntegerDiagonal F A.Sf m) = 1 := by
    intro m
    rw [sIntegerDiagonal_apply, ← map_mul]
    simpa only [div_mul_eq_mul_div] using hall m
  obtain ⟨n, hn⟩ := (sInteger_trace_annihilator F A.Sf
    (fun v hv => N.containsDifferent v (Ideal.dvd_iff_le.mpr hv)) _).mp htest
  have hkn : (k : F) / (s : F) = (n : F) := by
    apply (sLocalDiagonal F A.Sf).injective
    exact hn
  apply hk
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨n, ?_⟩
  apply Subtype.ext
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs
  change (k : F) = (s : F) * (n : F)
  rw [div_eq_iff hsF] at hkn
  simpa [mul_comm] using hkn

end
end DedekindZetaZeroFree.ProbeCoset

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.PrincipalProbes.CosetSummation
section








namespace DedekindZetaZeroFree.ProbeCoset
noncomputable section
open scoped Classical NumberField

variable {F : Type} [Field F] [NumberField F]

theorem raw_originalTerm_support_finite
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (W : SLocalProduct F A.Sf → ℂ) (hW : HasCompactSupport W)
    (s a : A.R) (hs : s ≠ 0) (X : ℝ) (t : A.G1) :
    (Function.support (originalTerm A D W s a hs X t)).Finite := by
  let d : A.G := (t : A.G) * NormalizedProbe.radialSection A (modulus A s * X)
  have hmul : NormalizedProbe.asLocalPoint A d⁻¹ * NormalizedProbe.asLocalPoint A d = 1 := by
    apply Prod.ext
    · funext v
      simp only [NormalizedProbe.asLocalPoint, SArithmeticData.localToAdditive,
        Prod.fst_mul, Prod.fst_inv, Pi.inv_apply, Units.val_inv_eq_inv_val,
        NumberField.InfiniteAdeleRing, Pi.mul_apply, Pi.one_apply]
      exact inv_mul_cancel₀ (Units.ne_zero _)
    · funext v
      simp [NormalizedProbe.asLocalPoint, SArithmeticData.localToAdditive]
  let C : Set (SLocalProduct F A.Sf) :=
    (fun x => x * NormalizedProbe.asLocalPoint A d) '' tsupport W
  have hC : IsCompact C := hW.image (continuous_id.mul continuous_const)
  have hfin := sIntegerDiagonal_finite_preimage_of_isCompact F A.Sf C hC
  apply hfin.subset
  intro m hm
  have hnon : W (sLocalDiagonal F A.Sf (m : F) * NormalizedProbe.asLocalPoint A d⁻¹) ≠ 0 := by
    intro hz
    apply hm
    simp only [Function.mem_support, ne_eq] at hm ⊢
    unfold originalTerm
    change _ * W (sLocalDiagonal F A.Sf (m : F) * NormalizedProbe.asLocalPoint A d⁻¹) = 0
    rw [hz, mul_zero]
  refine ⟨sLocalDiagonal F A.Sf (m : F) * NormalizedProbe.asLocalPoint A d⁻¹,
    subset_tsupport W hnon, ?_⟩
  change (sLocalDiagonal F A.Sf (m : F) * NormalizedProbe.asLocalPoint A d⁻¹) *
    NormalizedProbe.asLocalPoint A d = sLocalDiagonal F A.Sf (m : F)
  rw [mul_assoc, hmul, mul_one]

theorem raw_originalTerm_summable
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (W : SLocalProduct F A.Sf → ℂ) (hW : HasCompactSupport W)
    (s a : A.R) (hs : s ≠ 0) (X : ℝ) (t : A.G1) :
    Summable (fun m : A.R => ‖originalTerm A D W s a hs X t m‖) := by
  apply summable_of_hasFiniteSupport
  change (Function.support (fun m : A.R => ‖originalTerm A D W s a hs X t m‖)).Finite
  simpa only [Function.support, norm_ne_zero_iff] using
    raw_originalTerm_support_finite A D W hW s a hs X t

def rowCoefficient (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (s a : A.R) (hs : s ≠ 0) (m : A.R) : ℂ := by
  letI := D.finiteResidue s hs
  exact (Real.sqrt (modulus A s) : ℂ)⁻¹ *
    FiniteTransform.gaussSum A.R.toSubring s (D.character s) D.additiveCharacter (-m) *
    D.character a (FiniteTransform.residueMap A.R.toSubring a m)

theorem rowCoefficient_eq_of_residue_eq
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (he : FiniteTransform.IsTrivialOn A.R.toSubring D.additiveCharacter)
    (s a : A.R) (hs : s ≠ 0) (x y : A.R)
    (hxy : FiniteTransform.residueMap A.R.toSubring (s*a) x =
      FiniteTransform.residueMap A.R.toSubring (s*a) y) :
    rowCoefficient A D s a hs x = rowCoefficient A D s a hs y := by
  letI := D.finiteResidue s hs
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hxy)
  have ha : FiniteTransform.residueMap A.R.toSubring a x =
      FiniteTransform.residueMap A.R.toSubring a y := by
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr ⟨s*r, by rw [hr]; ring⟩
  have hg : FiniteTransform.gaussSum A.R.toSubring s (D.character s) D.additiveCharacter (-x) =
      FiniteTransform.gaussSum A.R.toSubring s (D.character s) D.additiveCharacter (-y) := by
    unfold FiniteTransform.gaussSum FiniteTransform.gaussSumWithLifts
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    let l := (FiniteTransform.canonicalLifts A.R.toSubring s).val d
    have hsF : (s : F) ≠ 0 := by exact_mod_cast hs
    have hrF : (s : F)*(a : F)*(r : F) = (x : F)-(y : F) := by exact_mod_cast hr.symm
    have hp : ((-x : A.R) : F) * (l : F) / (s : F) =
        ((-y : A.R) : F) * (l : F) / (s : F) + ((-a*r*l : A.R) : F) := by
      push_cast
      field_simp
      linear_combination (l : F) * hrF
    rw [hp, D.additiveCharacter.map_add_eq_mul, he, mul_one]
  unfold rowCoefficient
  rw [hg, ha]

theorem principal_additiveCharacter_trivial
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS) :
    FiniteTransform.IsTrivialOn A.R.toSubring P.coefficients.additiveCharacter := by
  intro r
  rw [P.sameTrace]
  exact P.traceCompatible r

theorem principal_additiveCharacter_norm
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS) (x : F) :
    ‖P.coefficients.additiveCharacter x‖ = 1 := by
  rw [P.sameTrace]
  unfold ProbeAdditive.phase ProbeAdditive.archPhase
  rw [norm_mul, norm_prod]
  have hexp : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((∑ v : NumberField.InfinitePlace F, 2 *
      (NumberField.InfinitePlace.Completion.extensionEmbedding v
        ((sLocalDiagonal F A.Sf x).1 v)).re) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hexp]
  simp

theorem rowCoefficient_finite_transform
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (he : FiniteTransform.IsTrivialOn A.R.toSubring D.additiveCharacter)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (hp : FiniteTransform.IsPrimitiveAt A.R.toSubring s D.additiveCharacter) (h : A.R) :
    (letI := D.finiteResidue s hs
     letI := D.finiteResidue a ha
     letI := D.finiteResidue (s*a) (mul_ne_zero hs ha)
     ∑ r : FiniteTransform.Residue A.R.toSubring (s*a),
       rowCoefficient A D s a hs ((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r) *
       D.additiveCharacter ((h : F) *
         (((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r) : F) /
         ((s : F)*(a : F)))) =
    (letI := D.finiteResidue s hs
     letI := D.finiteResidue a ha
     (Real.sqrt (modulus A s) : ℂ) * FiniteTransform.finiteCoefficient A.R.toSubring s a h
       (D.character s) (D.character a) D.additiveCharacter) := by
  letI := D.finiteResidue s hs
  letI := D.finiteResidue a ha
  letI := D.finiteResidue (s*a) (mul_ne_zero hs ha)
  exact FiniteTransform.exact_finite_transform A.R.toSubring s a h hs ha
    (D.character s) (D.character a) D.additiveCharacter he hp

theorem row_sum_eq_sum_residue
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (he : FiniteTransform.IsTrivialOn A.R.toSubring D.additiveCharacter)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (w : A.R → ℂ) (hw : Summable (fun m => rowCoefficient A D s a hs m * w m)) :
    (∑' m : A.R, rowCoefficient A D s a hs m * w m) =
    (letI := D.finiteResidue (s*a) (mul_ne_zero hs ha)
     ∑ r : FiniteTransform.Residue A.R.toSubring (s*a),
       rowCoefficient A D s a hs ((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r) *
       ∑' m : {m : A.R // FiniteTransform.residueMap A.R.toSubring (s*a) m = r}, w m) := by
  letI := D.finiteResidue (s*a) (mul_ne_zero hs ha)
  have hf := hw.hasSum.tsum_fiberwise (FiniteTransform.residueMap A.R.toSubring (s*a))
  rw [← hf.tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro r _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  congr 1
  apply rowCoefficient_eq_of_residue_eq A D he s a hs
  exact m.property.trans ((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).property r).symm

theorem raw_frequencyTerm_summable_of_fourier
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @MeasureTheory.Measure (SLocalProduct F A.Sf) (borel _))
    (W : SLocalProduct F A.Sf → ℂ)
    (he : ∀ x : F, ‖D.additiveCharacter x‖ = 1)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0) (X : ℝ) (t : A.G1)
    (hhat : Summable (fun h : A.R =>
      ‖ProbeWeight.fourier F A.Sf e μ W (frequencyPoint A s a X t h)‖)) :
    Summable (fun h : A.R => ‖frequencyTerm A D e μ W s a hs ha X t h‖) := by
  letI := D.finiteResidue s hs
  letI := D.finiteResidue a ha
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun h => ?_) (hhat.mul_left (modulus A s * modulus A a))
  unfold frequencyTerm
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (FiniteTransform.finiteCoefficient_norm_le A.R.toSubring s a h
      (D.character s) (D.character a) D.additiveCharacter he) (norm_nonneg _)

theorem raw_exact_coset_poisson_of_residue_poisson
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @MeasureTheory.Measure (SLocalProduct F A.Sf) (borel _))
    (W : SLocalProduct F A.Sf → ℂ) (hW : HasCompactSupport W)
    (he : FiniteTransform.IsTrivialOn A.R.toSubring D.additiveCharacter)
    (hnorm : ∀ x : F, ‖D.additiveCharacter x‖ = 1)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0) (X : ℝ) (t : A.G1)
    (hp : FiniteTransform.IsPrimitiveAt A.R.toSubring s D.additiveCharacter)
    (hhat : Summable (fun h : A.R =>
      ‖ProbeWeight.fourier F A.Sf e μ W (frequencyPoint A s a X t h)‖))
    (hcoset : ∀ r : FiniteTransform.Residue A.R.toSubring (s*a),
      (∑' m : {m : A.R // FiniteTransform.residueMap A.R.toSubring (s*a) m = r},
        W (sLocalDiagonal F A.Sf (m.val : F) * NormalizedProbe.asLocalPoint A
          (((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X))⁻¹))) =
      ((X / modulus A a : ℝ) : ℂ) *
      ∑' h : A.R, D.additiveCharacter ((h : F) *
        (((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r) : F) /
          ((s : F)*(a : F))) *
        ProbeWeight.fourier F A.Sf e μ W (frequencyPoint A s a X t h)) :
    Summable (fun m : A.R => ‖originalTerm A D W s a hs X t m‖) ∧
    Summable (fun h : A.R => ‖frequencyTerm A D e μ W s a hs ha X t h‖) ∧
    (∑' m : A.R, originalTerm A D W s a hs X t m) =
      ((X * Real.sqrt (modulus A s) / modulus A a : ℝ) : ℂ) *
        ∑' h : A.R, frequencyTerm A D e μ W s a hs ha X t h := by
  letI := D.finiteResidue s hs
  letI := D.finiteResidue a ha
  letI := D.finiteResidue (s*a) (mul_ne_zero hs ha)
  refine ⟨raw_originalTerm_summable A D W hW s a hs X t,
    raw_frequencyTerm_summable_of_fourier A D e μ W hnorm s a hs ha X t hhat, ?_⟩
  let w (m : A.R) := W (sLocalDiagonal F A.Sf (m : F) * NormalizedProbe.asLocalPoint A
    (((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X))⁻¹))
  let H (h : A.R) := ProbeWeight.fourier F A.Sf e μ W (frequencyPoint A s a X t h)
  let c (r : FiniteTransform.Residue A.R.toSubring (s*a)) :=
    rowCoefficient A D s a hs ((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r)
  let phase (r : FiniteTransform.Residue A.R.toSubring (s*a)) (h : A.R) :=
    D.additiveCharacter ((h : F) *
      (((FiniteTransform.canonicalLifts A.R.toSubring (s*a)).val r) : F) / ((s : F)*(a : F)))
  have hsum (r : FiniteTransform.Residue A.R.toSubring (s*a)) :
      Summable (fun h => c r * (phase r h * H h)) := by
    apply Summable.of_norm_bounded (hhat.mul_left ‖c r‖)
    intro h
    simp only [norm_mul, phase, hnorm, one_mul]
    rfl
  have horig : Summable (fun m => rowCoefficient A D s a hs m * w m) := by
    exact (raw_originalTerm_summable A D W hW s a hs X t).of_norm
  change (∑' m : A.R, rowCoefficient A D s a hs m * w m) = _
  rw [row_sum_eq_sum_residue A D he s a hs ha w horig]
  change (∑ r, c r * ∑' m : {m : A.R //
    FiniteTransform.residueMap A.R.toSubring (s*a) m = r}, w m.val) = _
  have hc (r : FiniteTransform.Residue A.R.toSubring (s*a)) :
      (∑' m : {m : A.R // FiniteTransform.residueMap A.R.toSubring (s*a) m = r}, w m.val) =
      ((X / modulus A a : ℝ) : ℂ) * ∑' h : A.R, phase r h * H h := hcoset r
  simp_rw [hc]
  calc
    (∑ r, c r * (((X / modulus A a : ℝ) : ℂ) * ∑' h, phase r h * H h)) =
        ((X / modulus A a : ℝ) : ℂ) * ∑ r, ∑' h, c r * (phase r h * H h) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [tsum_mul_left]
      ring
    _ = ((X / modulus A a : ℝ) : ℂ) *
        ∑' h, (∑ r, c r * phase r h) * H h := by
      rw [← Summable.tsum_finsetSum (fun r _ => hsum r)]
      congr 1
      apply tsum_congr
      intro h
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ((X * Real.sqrt (modulus A s) / modulus A a : ℝ) : ℂ) *
        ∑' h : A.R, frequencyTerm A D e μ W s a hs ha X t h := by
      have ht (h : A.R) : (∑ r, c r * phase r h) =
          (Real.sqrt (modulus A s) : ℂ) *
          FiniteTransform.finiteCoefficient A.R.toSubring s a h
            (D.character s) (D.character a) D.additiveCharacter :=
        rowCoefficient_finite_transform A D he s a hs ha hp h
      simp_rw [ht, mul_assoc]
      rw [tsum_mul_left, ← mul_assoc]
      congr 1
      push_cast
      ring

theorem raw_exact_coset_poisson
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (N : Normalization A σ η hS P)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (X : ℝ) (hX : 0 < X) (t : A.G1) :
    Summable (fun m : A.R =>
      ‖originalTerm A P.coefficients P.W0 s a hs X t m‖) ∧
    Summable (fun h : A.R =>
      ‖frequencyTerm A P.coefficients P.finiteTrace
        P.additiveMeasure P.W0 s a hs ha X t h‖) ∧
    (∑' m : A.R,
      originalTerm A P.coefficients P.W0 s a hs X t m) =
      ((X * Real.sqrt (modulus A s) / modulus A a : ℝ) : ℂ) *
        ∑' h : A.R,
          frequencyTerm A P.coefficients P.finiteTrace
            P.additiveMeasure P.W0 s a hs ha X t h := by
  exact raw_exact_coset_poisson_of_residue_poisson A P.coefficients P.finiteTrace
    P.additiveMeasure P.W0 P.compactSupport
    (principal_additiveCharacter_trivial A σ η hS P)
    (principal_additiveCharacter_norm A σ η hS P) s a hs ha X t
    (raw_principal_additiveCharacter_primitive A σ η hS P N s hs)
    (raw_fourier_norm_summable A σ η hS P N s a hs ha X hX t)
    (raw_residue_poisson A σ η hS P N s a hs ha X hX t)

end
end DedekindZetaZeroFree.ProbeCoset

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.NormalizedPoissonRow
section






namespace DedekindZetaZeroFree.PoissonNormalizedRow
noncomputable section
open scoped Classical NumberField
open MeasureTheory IsDedekindDomain NumberField

variable {F : Type} [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance localProductMeasurable
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    MeasurableSpace (SLocalProduct F S) := borel _

def modulus (A : SArithmeticData F) (a : A.R) : ℝ :=
  (FiniteTransform.exteriorNorm A.R.toSubring a : ℝ)

def originalTerm (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (W0 : SLocalProduct F A.Sf → ℂ) (s a : A.R) (hs : s ≠ 0)
    (X : ℝ) (t : A.G1) (m : A.R) : ℂ := by
  letI := D.finiteResidue s hs
  exact (Real.sqrt (modulus A s) : ℂ)⁻¹ *
    FiniteTransform.gaussSum A.R.toSubring s (D.character s) D.additiveCharacter (-m) *
    D.character a (FiniteTransform.residueMap A.R.toSubring a m) *
    W0 (sLocalDiagonal F A.Sf (m : F) *
      NormalizedProbe.asLocalPoint A
        (((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X))⁻¹))

def frequencyPoint (A : SArithmeticData F) (s a : A.R)
    (X : ℝ) (t : A.G1) (h : A.R) : SLocalProduct F A.Sf :=
  NormalizedProbe.asLocalPoint A
      ((t : A.G) * NormalizedProbe.radialSection A (modulus A s * X)) *
    sLocalDiagonal F A.Sf ((h : F) / ((s : F) * (a : F)))

def frequencyTerm (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (W0 : SLocalProduct F A.Sf → ℂ) (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (X : ℝ) (t : A.G1) (h : A.R) : ℂ := by
  letI := D.finiteResidue s hs
  letI := D.finiteResidue a ha
  exact FiniteTransform.finiteCoefficient A.R.toSubring s a h
      (D.character s) (D.character a) D.additiveCharacter *
    ProbeWeight.fourier F A.Sf e μ W0 (frequencyPoint A s a X t h)

structure Normalization (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS) where
  localMeasure : (v : ↥A.Sf) → Measure (v.val.adicCompletion F)
  localHaar : ∀ v, (localMeasure v).IsAddHaarMeasure
  localNormalization : PoissonS.LocalNormalization F A.Sf localMeasure
  traceConductor : PoissonS.TraceConductor F A.Sf P.finiteTrace
  containsDifferent : PoissonS.ContainsDifferent F A.Sf
  sameMeasure : P.additiveMeasure =
    Measure.map (PoissonS.localProductToSpace F A.Sf).symm
      (PoissonS.productMeasure F A.Sf localMeasure)

theorem frequencyTerm_zero (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hzero : ProbeWeight.fourier F A.Sf e μ W0 0 = 0)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0) (X : ℝ) (t : A.G1) :
    frequencyTerm A D e μ W0 s a hs ha X t 0 =
      (letI := D.finiteResidue s hs
       letI := D.finiteResidue a ha
       FiniteTransform.finiteCoefficient A.R.toSubring s a 0
         (D.character s) (D.character a) D.additiveCharacter *
         ProbeWeight.fourier F A.Sf e μ W0 0) ∧
    frequencyTerm A D e μ W0 s a hs ha X t 0 = 0 := by
  simp [frequencyTerm, frequencyPoint, hzero]

theorem modulus_pos (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    {a : A.R} (ha : a ≠ 0) : 0 < modulus A a := by
  letI := D.finiteResidue a ha
  rw [modulus, FiniteTransform.exteriorNorm, Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_pos_iff.mpr inferInstance

theorem exact_normalized_poisson_row_of_coset_dilation
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS) (N : Normalization A σ η hS P)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (X : ℝ) (hX : 0 < X) (t : A.G1)
    (hsumOrig : Summable (fun m : A.R =>
      ‖originalTerm A P.coefficients P.W0 s a hs X t m‖))
    (hsumFreq : Summable (fun h : A.R =>
      ‖frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h‖))
    (hrow : (Real.sqrt (modulus A s * X) : ℂ)⁻¹ *
        (∑' m : A.R, originalTerm A P.coefficients P.W0 s a hs X t m) =
      ((Real.sqrt X / modulus A a : ℝ) : ℂ) *
        ∑' h : A.R,
          frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
            s a hs ha X t h) :
    Summable (fun m : A.R => ‖originalTerm A P.coefficients P.W0 s a hs X t m‖) ∧
    Summable (fun h : A.R =>
      ‖frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h‖) ∧
    Summable (fun h : {h : A.R // h ≠ 0} =>
      ‖frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h.val‖) ∧
    (Real.sqrt (modulus A s * X) : ℂ)⁻¹ *
        (∑' m : A.R, originalTerm A P.coefficients P.W0 s a hs X t m) =
      ((Real.sqrt X / modulus A a : ℝ) : ℂ) *
        ∑' h : {h : A.R // h ≠ 0},
          frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
            s a hs ha X t h.val := by
  have hzero : frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure
      P.W0 s a hs ha X t 0 = 0 :=
    (frequencyTerm_zero A P.coefficients P.finiteTrace P.additiveMeasure P.W0
      P.zeroFrequency s a hs ha X t).2
  have hF : Summable (fun h : A.R =>
      frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h) := hsumFreq.of_norm
  have hsplit := hF.sum_add_tsum_subtype_compl ({0} : Finset A.R)
  have hsub : (∑' x : {x : A.R // x ∉ ({0} : Finset A.R)},
      frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t x) =
      ∑' h : A.R,
        frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
          s a hs ha X t h := by
    have h := hsplit
    rw [Finset.sum_singleton, hzero, zero_add] at h
    exact h
  have hcongr := tsum_congr_subtype (fun h : A.R =>
      frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h)
    (P := fun x : A.R => x ∉ ({0} : Finset A.R)) (Q := fun x : A.R => x ≠ 0)
    (fun x => by simp [Finset.mem_singleton])
  have heq : (∑' h : A.R,
      frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h) =
      ∑' h : {h : A.R // h ≠ 0},
        frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
          s a hs ha X t h.val := by
    rw [← hsub, hcongr]
  exact ⟨hsumOrig, hsumFreq, hsumFreq.subtype (fun h => h ≠ 0),
    by rw [heq] at hrow; exact hrow⟩

theorem normalized_dilation_scalar {qs qa X : ℝ}
    (hqs : 0 < qs) (hqa : 0 < qa) (hX : 0 < X) :
    (Real.sqrt (qs * X) : ℂ)⁻¹ * ((X * Real.sqrt qs / qa : ℝ) : ℂ) =
      ((Real.sqrt X / qa : ℝ) : ℂ) := by
  have hs : Real.sqrt (qs * X) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos hqs hX))
  have hc : (Real.sqrt (qs * X) : ℂ) ≠ 0 := by exact_mod_cast hs
  apply mul_left_cancel₀ hc
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_mul hqs.le]
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX.le
  calc
    X * Real.sqrt qs / qa = Real.sqrt qs * (Real.sqrt X * Real.sqrt X) / qa := by
      rw [hsq]; ring
    _ = Real.sqrt qs * Real.sqrt X * (Real.sqrt X / qa) := by ring

theorem exact_normalized_poisson_row_of_unnormalized_coset
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS) (N : Normalization A σ η hS P)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (X : ℝ) (hX : 0 < X) (t : A.G1)
    (hcoset :
      Summable (fun m : A.R => ‖originalTerm A P.coefficients P.W0 s a hs X t m‖) ∧
      Summable (fun h : A.R =>
        ‖frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
          s a hs ha X t h‖) ∧
      (∑' m : A.R, originalTerm A P.coefficients P.W0 s a hs X t m) =
        ((X * Real.sqrt (modulus A s) / modulus A a : ℝ) : ℂ) *
          ∑' h : A.R,
            frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
              s a hs ha X t h) :
    Summable (fun m : A.R => ‖originalTerm A P.coefficients P.W0 s a hs X t m‖) ∧
    Summable (fun h : A.R =>
      ‖frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h‖) ∧
    Summable (fun h : {h : A.R // h ≠ 0} =>
      ‖frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h.val‖) ∧
    (Real.sqrt (modulus A s * X) : ℂ)⁻¹ *
        (∑' m : A.R, originalTerm A P.coefficients P.W0 s a hs X t m) =
      ((Real.sqrt X / modulus A a : ℝ) : ℂ) *
        ∑' h : {h : A.R // h ≠ 0},
          frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
            s a hs ha X t h.val := by
  obtain ⟨hO, hF, hrow⟩ := hcoset
  apply exact_normalized_poisson_row_of_coset_dilation
    A σ η hS P N s a hs ha X hX t hO hF
  rw [hrow, ← mul_assoc,
    normalized_dilation_scalar (modulus_pos A P.coefficients hs)
      (modulus_pos A P.coefficients ha) hX]

theorem exact_normalized_poisson_row (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS) (N : Normalization A σ η hS P)
    (s a : A.R) (hs : s ≠ 0) (ha : a ≠ 0)
    (X : ℝ) (hX : 0 < X) (t : A.G1) :
    Summable (fun m : A.R => ‖originalTerm A P.coefficients P.W0 s a hs X t m‖) ∧
    Summable (fun h : A.R =>
      ‖frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h‖) ∧
    Summable (fun h : {h : A.R // h ≠ 0} =>
      ‖frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
        s a hs ha X t h.val‖) ∧
    (Real.sqrt (modulus A s * X) : ℂ)⁻¹ *
        (∑' m : A.R, originalTerm A P.coefficients P.W0 s a hs X t m) =
      ((Real.sqrt X / modulus A a : ℝ) : ℂ) *
        ∑' h : {h : A.R // h ≠ 0},
          frequencyTerm A P.coefficients P.finiteTrace P.additiveMeasure P.W0
            s a hs ha X t h.val := by
  let Nraw : ProbeCoset.Normalization A σ η hS P :=
    ⟨N.localMeasure, N.localHaar, N.localNormalization, N.traceConductor,
      N.containsDifferent, N.sameMeasure⟩
  apply exact_normalized_poisson_row_of_unnormalized_coset
    A σ η hS P N s a hs ha X hX t
  exact ProbeCoset.raw_exact_coset_poisson A σ η hS P Nraw s a hs ha X hX t

end
end DedekindZetaZeroFree.PoissonNormalizedRow

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PositiveAxisSheetDisintegration
section








open MeasureTheory NumberField
open scoped ENNReal

namespace DedekindZetaZeroFree
namespace ThetaProfileHaarSheets

noncomputable section
set_option autoImplicit false

abbrev PositiveAxis := {x : ℝ // 0 < x}

def positiveHaar : Measure PositiveAxis :=
  Measure.comap Subtype.val
    (volume.withDensity (fun x : ℝ => ENNReal.ofReal x⁻¹))

theorem positiveHaar_map_val :
    Measure.map Subtype.val positiveHaar =
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal x⁻¹)).restrict (Set.Ioi 0) := by
  exact NormSheetsPositiveAxis.density_and_haar.1

instance positiveHaar_isHaarMeasure : positiveHaar.IsHaarMeasure := by
  exact NormSheetsPositiveAxis.density_and_haar.2

variable {F : Type} [Field F] [NumberField F]

instance groupMeasurableSpace (A : SArithmeticData F) : MeasurableSpace A.G :=
  borel A.G

instance groupBorelSpace (A : SArithmeticData F) : BorelSpace A.G := ⟨rfl⟩

def sqrtUnit (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (x : PositiveAxis) : v₀.Completionˣ :=
  Units.map
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (A.complex_place v₀)).symm.toMonoidHom
    (Units.mk0 (Real.sqrt (x : ℝ) : ℂ) (by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 x.property))))

def normSection (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (x : PositiveAxis) : A.G := by
  classical
  exact (Pi.mulSingle v₀ (sqrtUnit A v₀ x), 1)

theorem normSection_at_other_place (A : SArithmeticData F)
    (v₀ v : InfinitePlace F) (hv : v ≠ v₀) (x : PositiveAxis) :
    (normSection A v₀ x).1 v = 1 := by
  exact NormSheetsCoordinates.section_at_other_place A v₀ v hv x

theorem normSection_at_finite_place (A : SArithmeticData F)
    (v₀ : InfinitePlace F) (x : PositiveAxis) (v : A.Sf) :
    (normSection A v₀ x).2 v = 1 := rfl

theorem norm_normSection (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (x : PositiveAxis) : A.norm (normSection A v₀ x) = (x : ℝ) := by
  exact (NormSheetsCoordinates.section_laws A v₀).1 x

theorem norm_positive (A : SArithmeticData F) (y : A.G) : 0 < A.norm y := by
  exact NormSheetsCoordinates.norm_positive A y

def normSplit (A : SArithmeticData F) (v₀ : InfinitePlace F) :
    (PositiveAxis × A.G1) ≃ₜ* A.G where
  toFun p := normSection A v₀ p.1 * p.2.val
  invFun y :=
    (⟨A.norm y, norm_positive A y⟩,
      ⟨(normSection A v₀ ⟨A.norm y, norm_positive A y⟩)⁻¹ * y, by
          exact NormSheetsCoordinates.inverse_section_mem A v₀ _ y rfl⟩)
  left_inv := (NormSheetsCoordinates.split A v₀).left_inv
  right_inv := (NormSheetsCoordinates.split A v₀).right_inv
  map_mul' := (NormSheetsCoordinates.split A v₀).map_mul'
  continuous_toFun := (NormSheetsCoordinates.split A v₀).continuous_toFun
  continuous_invFun := (NormSheetsCoordinates.split A v₀).continuous_invFun

theorem exists_unique_kernelHaar (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] :
    ∃! ν : Measure A.G1, ν.IsHaarMeasure ∧
      Measure.map (normSplit A v₀) (positiveHaar.prod ν) = μG := by
  letI : LocallyCompactSpace A.G1 := (NormSheetsCoordinates.normOne_geometry A).1
  letI : SecondCountableTopology A.G1 := (NormSheetsCoordinates.normOne_geometry A).2
  exact NormSheetsProductHaar.exists_unique_product_haar (normSplit A v₀) positiveHaar μG

def kernelHaar (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] : Measure A.G1 :=
  Classical.choose (exists_unique_kernelHaar A v₀ μG)

instance kernelHaar_isHaarMeasure (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] :
    (kernelHaar A v₀ μG).IsHaarMeasure := by
  exact (Classical.choose_spec (exists_unique_kernelHaar A v₀ μG)).1.1

theorem map_product_kernelHaar (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] :
    Measure.map (normSplit A v₀) (positiveHaar.prod (kernelHaar A v₀ μG)) = μG := by
  exact (Classical.choose_spec (exists_unique_kernelHaar A v₀ μG)).1.2

abbrev Sheet (A : SArithmeticData F) (x : PositiveAxis) :=
  {y : A.G // A.norm y = (x : ℝ)}

def sheetTranslation (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (x : PositiveAxis) : A.G1 ≃ₜ Sheet A x where
  toFun z := ⟨normSection A v₀ x * z.val, by
    change A.norm (NormSheetsCoordinates.normSectionRaw A v₀ x * z.val) = (x : ℝ)
    rw [NormSheetsCoordinates.norm_mul, (NormSheetsCoordinates.section_laws A v₀).1,
      z.property, mul_one]⟩
  invFun y := ⟨(normSection A v₀ x)⁻¹ * y.val, by
    exact NormSheetsCoordinates.inverse_section_mem A v₀ x y.val y.property⟩
  left_inv := (NormSheetsCoordinates.translation A v₀ x).left_inv
  right_inv := (NormSheetsCoordinates.translation A v₀ x).right_inv
  continuous_toFun := (NormSheetsCoordinates.translation A v₀ x).continuous_toFun
  continuous_invFun := (NormSheetsCoordinates.translation A v₀ x).continuous_invFun

def sheetHaar (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (x : PositiveAxis) : Measure (Sheet A x) :=
  Measure.map (sheetTranslation A v₀ x) (kernelHaar A v₀ μG)

theorem integral_disintegration (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (g : A.G → ℂ) (hg : Integrable g μG) :
    (∀ᵐ x ∂positiveHaar, Integrable (fun y : Sheet A x => g y.val)
      (sheetHaar A v₀ μG x)) ∧
    Integrable (fun x : PositiveAxis =>
      ∫ y : Sheet A x, g y.val ∂sheetHaar A v₀ μG x) positiveHaar ∧
    (∫ y, g y ∂μG) =
      ∫ x : PositiveAxis, (∫ y : Sheet A x, g y.val ∂sheetHaar A v₀ μG x)
        ∂positiveHaar := by
  letI : LocallyCompactSpace A.G1 := (NormSheetsCoordinates.normOne_geometry A).1
  letI : SecondCountableTopology A.G1 := (NormSheetsCoordinates.normOne_geometry A).2
  exact NormSheetsProductHaar.integral_fibers (Sheet A)
    (normSplit A v₀).toHomeomorph.toMeasurableEquiv
    (fun x => (sheetTranslation A v₀ x).toMeasurableEquiv)
    (fun _ y => y.val) (fun _ _ => rfl)
    positiveHaar (kernelHaar A v₀ μG) μG (map_product_kernelHaar A v₀ μG) g hg

end
end ThetaProfileHaarSheets
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.SheetFundamentalDomains
section







open MeasureTheory NumberField
open scoped ENNReal Topology Pointwise

namespace DedekindZetaZeroFree.ThetaSheetExactUnfolding

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 220000

open ThetaProfileHaarSheets

variable {F : Type} [Field F] [NumberField F]

 theorem norm_mul' (A : SArithmeticData F) (y z : A.G) :
    A.norm (y * z) = A.norm y * A.norm z := by
  simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    Units.val_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
  ring

 theorem norm_inv' (A : SArithmeticData F) (y : A.G) :
    A.norm y⁻¹ = (A.norm y)⁻¹ := by
  simp only [SArithmeticData.norm, Prod.fst_inv, Prod.snd_inv, Pi.inv_apply,
    Units.val_inv_eq_inv_val, norm_inv, inv_pow, Finset.prod_inv_distrib, mul_inv]

 theorem norm_div' (A : SArithmeticData F) (y z : A.G) :
    A.norm (y / z) = A.norm y / A.norm z := by
  simp only [div_eq_mul_inv, norm_mul', norm_inv']

 instance groupSecondCountable (A : SArithmeticData F) : SecondCountableTopology A.G := by
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completionˣ :=
    fun w => Units.isEmbedding_val₀.secondCountableTopology
  letI : ∀ v : A.Sf, SecondCountableTopology (v.val.adicCompletion F) := fun v => inferInstance
  letI : ∀ v : A.Sf, SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    fun v => Units.isEmbedding_val₀.secondCountableTopology
  infer_instance

 instance kernelSecondCountable (A : SArithmeticData F) : SecondCountableTopology A.G1 :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance sheetMulAction (A : SArithmeticData F) (x : PositiveAxis) :
    MulAction A.Gamma1 (Sheet A x) where
  smul γ y := ⟨γ.val.val * y.val, by
    rw [norm_mul', show A.norm γ.val.val = 1 from γ.val.property, y.property, one_mul]⟩
  one_smul := by
    intro y
    exact Subtype.ext (one_mul y.val)
  mul_smul := by
    intro γ δ y
    exact Subtype.ext (mul_assoc γ.val.val δ.val.val y.val)

theorem exists_sheetFundamentalDomain (A : SArithmeticData F)
    (v₀ : InfinitePlace F) (μG : Measure A.G) [μG.IsHaarMeasure]
    (x : PositiveAxis) :
    ∃ Ω : Set (Sheet A x),
      MeasurableSet Ω ∧ IsCompact (closure Ω) ∧
      (∀ y : Sheet A x, ∃! γ : A.Gamma1, γ • y ∈ Ω) ∧
      IsFundamentalDomain A.Gamma1 Ω (sheetHaar A v₀ μG x) := by
  obtain ⟨K, D, _, _, hD, hDc, _, htiling⟩ :=
    A.exists_multiplicative_quotient_balanced_tiling
  let e := sheetTranslation A v₀ x
  let Ω := e '' D
  have hD' : MeasurableSet D := by
    convert hD using 1 <;> exact (BorelSpace.measurable_eq (α := A.G1))
  have hΩ : MeasurableSet Ω := e.measurableEmbedding.measurableSet_image.mpr hD'
  have hΩc : IsCompact (closure Ω) := by
    rw [show closure Ω = e '' closure D from e.image_closure D |>.symm]
    exact hDc.image e.continuous
  have he (γ : A.Gamma1) (z : A.G1) : e (γ.val * z) = γ • e z := by
    apply Subtype.ext
    change normSection A v₀ x * (γ.val.val * z.val) =
      γ.val.val * (normSection A v₀ x * z.val)
    ac_rfl
  have ht : ∀ y : Sheet A x, ∃! γ : A.Gamma1, γ • y ∈ Ω := by
    intro y
    obtain ⟨γ, hγ, hu⟩ := htiling (e.symm y)
    have hm (δ : A.Gamma1) : δ • y ∈ Ω ↔ δ.val * e.symm y ∈ D := by
      rw [← e.apply_symm_apply y, ← he]
      simpa only [Ω, e.symm_apply_apply] using (e.injective.mem_set_image (s := D) (a := δ.val * e.symm y))
    exact ⟨γ, (hm γ).mpr hγ, fun δ hδ => hu δ ((hm δ).mp hδ)⟩
  exact ⟨Ω, hΩ, hΩc, ht, IsFundamentalDomain.mk' hΩ.nullMeasurableSet ht⟩

abbrev SheetQuotient (A : SArithmeticData F) (x : PositiveAxis) :=
  Quotient (MulAction.orbitRel A.Gamma1 (Sheet A x))

def sheetProjection (A : SArithmeticData F) (x : PositiveAxis) :
    Sheet A x → SheetQuotient A x :=
  Quotient.mk (MulAction.orbitRel A.Gamma1 (Sheet A x))

 instance sheetContinuousConstSMul (A : SArithmeticData F) (x : PositiveAxis) :
    ContinuousConstSMul A.Gamma1 (Sheet A x) where
  continuous_const_smul γ := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val

 instance sheetInvariant (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (x : PositiveAxis) :
    SMulInvariantMeasure A.Gamma1 (Sheet A x) (sheetHaar A v₀ μG x) := by
  have he (γ : A.Gamma1) (z : A.G1) :
      sheetTranslation A v₀ x (γ • z) = γ • sheetTranslation A v₀ x z := by
    apply Subtype.ext
    change normSection A v₀ x * (γ.val.val * z.val) =
      γ.val.val * (normSection A v₀ x * z.val)
    ac_rfl
  exact smulInvariantMeasure_map (kernelHaar A v₀ μG) (sheetTranslation A v₀ x)
    he (sheetTranslation A v₀ x).measurable

theorem exists_unique_sheetQuotientHaar (A : SArithmeticData F)
    (v₀ : InfinitePlace F) (μG : Measure A.G) [μG.IsHaarMeasure]
    (x : PositiveAxis) :
    ∃! ν : Measure (SheetQuotient A x),
      QuotientMeasureEqMeasurePreimage (sheetHaar A v₀ μG x) ν := by
  obtain ⟨Ω, _, _, _, hΩ⟩ := exists_sheetFundamentalDomain A v₀ μG x
  let ν := Measure.map (sheetProjection A x) ((sheetHaar A v₀ μG x).restrict Ω)
  have hv : QuotientMeasureEqMeasurePreimage (sheetHaar A v₀ μG x) ν :=
    hΩ.quotientMeasureEqMeasurePreimage_quotientMeasure
  refine ⟨ν, hv, ?_⟩
  intro ν' hv'
  letI := hv'
  exact hΩ.projection_respects_measure ν'

def sheetQuotientHaar (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (x : PositiveAxis) :
    Measure (SheetQuotient A x) :=
  Classical.choose (exists_unique_sheetQuotientHaar A v₀ μG x)

theorem sheetQuotientHaar_eq (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (x : PositiveAxis)
    (Ω : Set (Sheet A x))
    (hΩ : IsFundamentalDomain A.Gamma1 Ω (sheetHaar A v₀ μG x)) :
    sheetQuotientHaar A v₀ μG x =
      Measure.map (sheetProjection A x) ((sheetHaar A v₀ μG x).restrict Ω) := by
  letI : QuotientMeasureEqMeasurePreimage (sheetHaar A v₀ μG x)
      (sheetQuotientHaar A v₀ μG x) :=
    (Classical.choose_spec (exists_unique_sheetQuotientHaar A v₀ μG x)).1
  exact hΩ.projection_respects_measure (sheetQuotientHaar A v₀ μG x)

theorem sheetProjection_measurePreserving (A : SArithmeticData F)
    (v₀ : InfinitePlace F) (μG : Measure A.G) [μG.IsHaarMeasure]
    (x : PositiveAxis) (Ω : Set (Sheet A x))
    (hΩ : IsFundamentalDomain A.Gamma1 Ω (sheetHaar A v₀ μG x)) :
    MeasurePreserving (sheetProjection A x)
      ((sheetHaar A v₀ μG x).restrict Ω) (sheetQuotientHaar A v₀ μG x) := by
  exact ⟨measurable_quotient_mk' (s := MulAction.orbitRel A.Gamma1 (Sheet A x)), (sheetQuotientHaar_eq A v₀ μG x Ω hΩ).symm⟩

def q (A : SArithmeticData F) (a : Fˣ) : PositiveAxis :=
  ⟨A.norm (A.diagonal a), norm_positive A (A.diagonal a)⟩

def sheetMul (A : SArithmeticData F) (a : Fˣ) (x : PositiveAxis) :
    Sheet A x ≃ₜ Sheet A (q A a * x) where
  toFun y := ⟨A.diagonal a * y.val, by
    change A.norm (A.diagonal a * y.val) = A.norm (A.diagonal a) * x.val
    rw [norm_mul', y.property]⟩
  invFun v := ⟨(A.diagonal a)⁻¹ * v.val, by
    rw [norm_mul', norm_inv', v.property]
    change (A.norm (A.diagonal a))⁻¹ * (A.norm (A.diagonal a) * x.val) = x.val
    simp [← mul_assoc, ne_of_gt (norm_positive A (A.diagonal a))]⟩
  left_inv := by
    intro y
    exact Subtype.ext (inv_mul_cancel_left _ _)
  right_inv := by
    intro v
    exact Subtype.ext (mul_inv_cancel_left _ _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val

def sheetDiv (A : SArithmeticData F) (a : Fˣ) (x : PositiveAxis) :
    Sheet A x ≃ₜ Sheet A (q A a / x) where
  toFun y := ⟨A.diagonal a / y.val, by
    change A.norm (A.diagonal a / y.val) = A.norm (A.diagonal a) / x.val
    rw [norm_div', y.property]⟩
  invFun v := ⟨A.diagonal a / v.val, by
    rw [norm_div', v.property]
    change A.norm (A.diagonal a) / (A.norm (A.diagonal a) / x.val) = x.val
    field_simp [ne_of_gt (norm_positive A (A.diagonal a))]⟩
  left_inv := by
    intro y
    exact Subtype.ext (div_div_cancel _ _)
  right_inv := by
    intro v
    exact Subtype.ext (div_div_cancel _ _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.div' continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.div' continuous_subtype_val

theorem sheetDiv_val (A : SArithmeticData F) (a : Fˣ) (x : PositiveAxis)
    (y : Sheet A x) : (sheetDiv A a x y).val = A.diagonal a / y.val := rfl

theorem sheetMul_measurePreserving (A : SArithmeticData F)
    (v₀ : InfinitePlace F) (μG : Measure A.G) [μG.IsHaarMeasure]
    (a : Fˣ) (x : PositiveAxis) :
    MeasurePreserving (sheetMul A a x)
      (sheetHaar A v₀ μG x) (sheetHaar A v₀ μG (q A a * x)) := by
  let e := sheetTranslation A v₀ x
  let e' := sheetTranslation A v₀ (q A a * x)
  let c : A.G1 := ⟨(normSection A v₀ (q A a * x))⁻¹ *
      A.diagonal a * normSection A v₀ x, by
    change A.norm _ = 1
    rw [norm_mul', norm_mul', norm_inv', norm_normSection, norm_normSection]
    change (A.norm (A.diagonal a) * x.val)⁻¹ * A.norm (A.diagonal a) * x.val = 1
    field_simp [ne_of_gt (norm_positive A (A.diagonal a)), ne_of_gt x.property]⟩
  have he : (sheetMul A a x) ∘ e = e' ∘ (fun z : A.G1 => c * z) := by
    funext z
    apply Subtype.ext
    change A.diagonal a * (normSection A v₀ x * z.val) =
      normSection A v₀ (q A a * x) * (c.val * z.val)
    dsimp [c]
    simp [mul_assoc]
  refine ⟨(sheetMul A a x).measurable, ?_⟩
  change Measure.map (sheetMul A a x) (Measure.map e (kernelHaar A v₀ μG)) =
    Measure.map e' (kernelHaar A v₀ μG)
  rw [Measure.map_map (sheetMul A a x).measurable e.measurable, he,
    ← Measure.map_map e'.measurable (continuous_const_mul c).measurable,
    (measurePreserving_mul_left (kernelHaar A v₀ μG) c).map_eq]

theorem sheetDiv_measurePreserving (A : SArithmeticData F)
    (v₀ : InfinitePlace F) (μG : Measure A.G) [μG.IsHaarMeasure]
    (a : Fˣ) (x : PositiveAxis) :
    MeasurePreserving (sheetDiv A a x)
      (sheetHaar A v₀ μG x) (sheetHaar A v₀ μG (q A a / x)) := by
  let e := sheetTranslation A v₀ x
  let e' := sheetTranslation A v₀ (q A a / x)
  let c : A.G1 := ⟨(normSection A v₀ (q A a / x))⁻¹ *
      (A.diagonal a / normSection A v₀ x), by
    change A.norm _ = 1
    rw [norm_mul', norm_inv', norm_normSection, norm_div', norm_normSection]
    change (A.norm (A.diagonal a) / x.val)⁻¹ * (A.norm (A.diagonal a) / x.val) = 1
    exact inv_mul_cancel₀ (div_ne_zero (ne_of_gt (norm_positive A (A.diagonal a)))
      (ne_of_gt x.property))⟩
  have he : (sheetDiv A a x) ∘ e = e' ∘ (fun z : A.G1 => c / z) := by
    funext z
    apply Subtype.ext
    change A.diagonal a / (normSection A v₀ x * z.val) =
      normSection A v₀ (q A a / x) * (c.val / z.val)
    dsimp [c]
    simp only [div_eq_mul_inv, mul_inv_rev]
    rw [mul_assoc, mul_inv_cancel_left]
    ac_rfl
  refine ⟨(sheetDiv A a x).measurable, ?_⟩
  change Measure.map (sheetDiv A a x) (Measure.map e (kernelHaar A v₀ μG)) =
    Measure.map e' (kernelHaar A v₀ μG)
  have hp := Measure.measurePreserving_div_left (kernelHaar A v₀ μG) c
  rw [Measure.map_map (sheetDiv A a x).measurable e.measurable, he,
    ← Measure.map_map e'.measurable hp.measurable, hp.map_eq]

private theorem integral_sheet_unfold (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (x : PositiveAxis)
    (Ω : Set (Sheet A x))
    (hΩ : IsFundamentalDomain A.Gamma1 Ω (sheetHaar A v₀ μG x))
    (g : Sheet A x → ℂ) (hg : Integrable g (sheetHaar A v₀ μG x)) :
    Summable (fun γ : A.Gamma1 => ∫ y in Ω, g (γ • y) ∂sheetHaar A v₀ μG x) ∧
    (∑' γ : A.Gamma1, ∫ y in Ω, g (γ • y) ∂sheetHaar A v₀ μG x) =
      ∫ y, g y ∂sheetHaar A v₀ μG x := by
  have hs : Integrable g (Measure.sum (fun γ : A.Gamma1 =>
      (sheetHaar A v₀ μG x).restrict (γ • Ω))) := by
    rw [hΩ.sum_restrict_of_ac (Measure.AbsolutelyContinuous.refl _)]
    exact hg
  constructor
  · have hsum := (hasSum_integral_measure hs).summable
    apply hsum.congr
    intro γ
    exact (measurePreserving_smul γ (sheetHaar A v₀ μG x)).setIntegral_image_emb
      (measurableEmbedding_const_smul γ) g Ω
  · exact (hΩ.integral_eq_tsum'' g hg).symm

theorem integral_mul_unfold (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (a : Fˣ) (x : PositiveAxis)
    (Ω : Set (Sheet A x))
    (hΩ : IsFundamentalDomain A.Gamma1 Ω (sheetHaar A v₀ μG x))
    (f : A.G → ℂ)
    (hf : Integrable (fun v : Sheet A (q A a * x) => f v.val)
      (sheetHaar A v₀ μG (q A a * x))) :
    Summable (fun γ : A.Gamma1 =>
      ∫ y in Ω, f (γ.val.val * A.diagonal a * y.val) ∂sheetHaar A v₀ μG x) ∧
    (∑' γ : A.Gamma1,
      ∫ y in Ω, f (γ.val.val * A.diagonal a * y.val) ∂sheetHaar A v₀ μG x) =
      ∫ v : Sheet A (q A a * x), f v.val ∂sheetHaar A v₀ μG (q A a * x) := by
  let g : Sheet A x → ℂ := fun y => f (sheetMul A a x y).val
  have hp := sheetMul_measurePreserving A v₀ μG a x
  have hg : Integrable g (sheetHaar A v₀ μG x) := by
    exact (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  obtain ⟨hs, he⟩ := integral_sheet_unfold A v₀ μG x Ω hΩ g hg
  have heq (γ : A.Gamma1) (y : Sheet A x) :
      g (γ • y) = f (γ.val.val * A.diagonal a * y.val) := by
    dsimp [g]
    congr 1
    change A.diagonal a * (γ.val.val * y.val) = _
    ac_rfl
  simp_rw [heq] at hs he
  exact ⟨hs, he.trans (hp.integral_comp (sheetMul A a x).measurableEmbedding (fun v => f v.val))⟩

theorem integral_div_unfold (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (a : Fˣ) (x : PositiveAxis)
    (Ω : Set (Sheet A x))
    (hΩ : IsFundamentalDomain A.Gamma1 Ω (sheetHaar A v₀ μG x))
    (f : A.G → ℂ)
    (hf : Integrable (fun v : Sheet A (q A a / x) => f v.val)
      (sheetHaar A v₀ μG (q A a / x))) :
    Summable (fun γ : A.Gamma1 =>
      ∫ y in Ω, f (γ.val.val * A.diagonal a / y.val) ∂sheetHaar A v₀ μG x) ∧
    (∑' γ : A.Gamma1,
      ∫ y in Ω, f (γ.val.val * A.diagonal a / y.val) ∂sheetHaar A v₀ μG x) =
      ∫ v : Sheet A (q A a / x), f v.val ∂sheetHaar A v₀ μG (q A a / x) := by
  let g : Sheet A x → ℂ := fun y => f (sheetDiv A a x y).val
  have hp := sheetDiv_measurePreserving A v₀ μG a x
  have hg : Integrable g (sheetHaar A v₀ μG x) := by
    exact (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  obtain ⟨hs, he⟩ := integral_sheet_unfold A v₀ μG x Ω hΩ g hg
  have heq (γ : A.Gamma1) (y : Sheet A x) :
      g (γ⁻¹ • y) = f (γ.val.val * A.diagonal a / y.val) := by
    dsimp [g]
    congr 1
    change A.diagonal a / (γ.val.val⁻¹ * y.val) = _
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ac_rfl
  have hs' := hs.comp_injective (Equiv.inv A.Gamma1).injective
  have he' := ((Equiv.inv A.Gamma1).tsum_eq
    (fun γ => ∫ y in Ω, g (γ • y) ∂sheetHaar A v₀ μG x)).trans he
  simp only [Function.comp_def, Equiv.inv_apply] at hs'
  simp only [Equiv.inv_apply] at he'
  simp_rw [heq] at hs' he'
  exact ⟨hs', he'.trans (hp.integral_comp (sheetDiv A a x).measurableEmbedding (fun v => f v.val))⟩

end
end DedekindZetaZeroFree.ThetaSheetExactUnfolding

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.FundamentalDomainIntegrals
section






noncomputable section
namespace DedekindZetaZeroFree.MomentSources
open NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped Topology
variable {F : Type} [Field F] [NumberField F]

structure PregroupingDomain (A : SArithmeticData F) where
  carrier : Set A.G1
  measurable : MeasurableSet carrier
  compact_closure : IsCompact (closure carrier)
  tiling : ∀ y : A.G1, ∃! γ : A.Gamma1, γ.val * y ∈ carrier

theorem pregroupingDomain_exists (A : SArithmeticData F) : Nonempty (PregroupingDomain A) := by
  obtain ⟨K, D, _, _, hD, hDc, _, ht⟩ := A.exists_multiplicative_quotient_balanced_tiling
  have hD' : MeasurableSet D := by
    convert hD using 1 <;> exact (BorelSpace.measurable_eq (α := A.G1))
  exact ⟨⟨D, hD', hDc, ht⟩⟩

def pregroupingDomain (A : SArithmeticData F) : PregroupingDomain A :=
  Classical.choice (pregroupingDomain_exists A)

def pregroupingSheet (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (l : PositiveAxis) : Set (Sheet A l) :=
  sheetTranslation A v₀ l '' (pregroupingDomain A).carrier

theorem pregroupingSheet_measurable (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (l : PositiveAxis) : MeasurableSet (pregroupingSheet A v₀ l) :=
  (sheetTranslation A v₀ l).measurableEmbedding.measurableSet_image.mpr
    (pregroupingDomain A).measurable

theorem pregroupingSheet_tiling (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (l : PositiveAxis) : ∀ y : Sheet A l, ∃! γ : A.Gamma1,
      γ • y ∈ pregroupingSheet A v₀ l := by
  let e := sheetTranslation A v₀ l
  have he (γ : A.Gamma1) (z : A.G1) : e (γ.val * z) = γ • e z := by
    apply Subtype.ext
    change normSection A v₀ l * (γ.val.val * z.val) =
      γ.val.val * (normSection A v₀ l * z.val)
    ac_rfl
  intro y
  obtain ⟨γ, hγ, hu⟩ := (pregroupingDomain A).tiling (e.symm y)
  have hm (δ : A.Gamma1) : δ • y ∈ pregroupingSheet A v₀ l ↔
      δ.val * e.symm y ∈ (pregroupingDomain A).carrier := by
    rw [← e.apply_symm_apply y, ← he]
    simpa only [pregroupingSheet, e.symm_apply_apply] using
      (e.injective.mem_set_image (s := (pregroupingDomain A).carrier)
        (a := δ.val * e.symm y))
  exact ⟨γ, (hm γ).mpr hγ, fun δ hδ => hu δ ((hm δ).mp hδ)⟩

theorem pregroupingSheet_fundamental (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (l : PositiveAxis) :
    IsFundamentalDomain A.Gamma1 (pregroupingSheet A v₀ l) (sheetHaar A v₀ μG l) :=
  IsFundamentalDomain.mk' (pregroupingSheet_measurable A v₀ l).nullMeasurableSet
    (pregroupingSheet_tiling A v₀ l)

def pregroupingSheetHaar (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (l : PositiveAxis) : Measure (Sheet A l) :=
  (sheetHaar A v₀ μG l).restrict (pregroupingSheet A v₀ l)

theorem pregroupingSheetHaar_eq_map (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (l : PositiveAxis) :
    pregroupingSheetHaar A v₀ μG l =
      Measure.map (sheetTranslation A v₀ l)
        ((kernelHaar A v₀ μG).restrict (pregroupingDomain A).carrier) := by
  rw [pregroupingSheetHaar, sheetHaar, pregroupingSheet,
    (sheetTranslation A v₀ l).measurableEmbedding.restrict_map,
    (sheetTranslation A v₀ l).injective.preimage_image]

theorem pregroupingSheet_projection (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (l : PositiveAxis) :
    MeasurePreserving (sheetProjection A l) (pregroupingSheetHaar A v₀ μG l)
      (sheetQuotientHaar A v₀ μG l) :=
  sheetProjection_measurePreserving A v₀ μG l _ (pregroupingSheet_fundamental A v₀ μG l)

theorem pregroupingSheet_integral (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (μG : Measure A.G) [μG.IsHaarMeasure] (l : PositiveAxis)
    (f : SheetQuotient A l → ℂ) (hf : Integrable f (sheetQuotientHaar A v₀ μG l)) :
    (∫ z, f z ∂sheetQuotientHaar A v₀ μG l) =
      ∫ y, f (sheetProjection A l y) ∂pregroupingSheetHaar A v₀ μG l := by
  have hm := (pregroupingSheet_projection A v₀ μG l).map_eq
  rw [← hm]
  apply integral_map measurable_quotient_mk''.aemeasurable
  change AEStronglyMeasurable f (Measure.map (sheetProjection A l) (pregroupingSheetHaar A v₀ μG l))
  rw [hm]
  exact hf.aestronglyMeasurable

end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.AdelicQuotients.CompactCoreAndFiniteVolume
section









section

noncomputable section
open MeasureTheory
open scoped Classical NumberField Topology ENNReal
namespace DedekindZetaZeroFree.KPMsGreenFlux.TruncatedL2Geometry
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

theorem endSet_isOpen (j : Cusps A) (Y : ℝ) : IsOpen (endSet A j Y) := by
  have hmap : IsOpenMap (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)) := by
    have heq : KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) =
        A.components ∘ Sigma.mk j.1 := by
      funext x
      exact (A.components_formula j.1 x).symm
    rw [heq]
    exact A.components.isOpenMap.comp isOpenMap_sigmaMk
  exact hmap _ (KPFiniteAdelicCuspEnds.component_open_end F _ _ _)

theorem cuspEnds_isOpen (Y : ℝ) : IsOpen (KPMsFixedHaarDisintegration.cuspEnds A Y) := by
  apply isOpen_iUnion
  intro j
  exact endSet_isOpen A j Y

theorem quotientCore_compl_eq_preimage
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ) (Y : ℝ) :
    (quotientCore A P Y)ᶜ = (P.projection U) ⁻¹'
      KPMsFixedHaarDisintegration.cuspEnds A Y := by
  ext x
  simp only [quotientCore, Set.mem_compl_iff, Set.mem_setOf_eq,
    KPMsFixedHaarDisintegration.cuspEnds, Set.mem_preimage, Set.mem_iUnion]
  simp only [not_forall, not_not]
  rfl

end DedekindZetaZeroFree.KPMsGreenFlux.TruncatedL2Geometry

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical NumberField Topology ENNReal
namespace DedekindZetaZeroFree.KPMsGreenFlux.TruncatedL2Geometry
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

theorem quotientCore_compact_measurable_finite
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) :
    IsCompact (quotientCore A P Y) ∧ MeasurableSet (quotientCore A P Y) ∧
      R.quotientHaar (quotientCore A P Y) < ⊤ := by
  letI : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  have he : quotientCore A P Y = (P.projection U) ⁻¹'
      (KPMsFixedHaarDisintegration.cuspEnds A Y)ᶜ := by
    rw [Set.preimage_compl, ← quotientCore_compl_eq_preimage A P Y, compl_compl]
  have hc := KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry.spherical_core_isCompact A Y hY
  have hk : IsCompact (quotientCore A P Y) := by
    rw [he]
    exact KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry.spherical_projection_compact_preimage P U _ hc
  refine ⟨hk, ?_, ?_⟩
  · rw [he]
    exact (cuspEnds_isOpen A Y).isClosed_compl.measurableSet.preimage (P.continuous U).measurable
  · exact lt_top_iff_ne_top.mpr
      (KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry.quotientHaar_compact_ne_top R _ hk)

end DedekindZetaZeroFree.KPMsGreenFlux.TruncatedL2Geometry

end

end

end
