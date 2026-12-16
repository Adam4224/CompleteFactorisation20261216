-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0326
public import DZ436.P0316
public import DZ436.P0323
public import DZ436.P0309
public import DZ436.P0317
public import DZ436.P0248
public import DZ436.P0244
public import DZ436.P0245
public import DZ436.P0299
public import DZ436.P0332
public import DZ436.P0331
public import DZ436.P0287
public import DZ436.P0260

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.CompactPolynomialApproximation
section







section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped Matrix.Norms.Elementwise

theorem principalSeries_compact_continuous_fiberInvariant (s : ℝ)
    (f : PrincipalSeries s) :
    Continuous (compactRestriction s f) ∧
      ∀ k t : ComplexSU2, compactSphereCoordinate k = compactSphereCoordinate t →
        f (complexSU2Embedding k) = f (complexSU2Embedding t) := by
  constructor
  · have hf := ((principalSeries_mem_iff s f).mp f.property).2.continuousOn
    have hm : Continuous (fun k : ComplexSU2 =>
        (complexSU2Embedding k : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtype_val
    have hc := hf.comp_continuous hm (fun k =>
      Matrix.GeneralLinearGroup.det_ne_zero (complexSU2Embedding k))
    have he : ∀ k : ComplexSU2,
        matrixFunction f (complexSU2Embedding k : Matrix (Fin 2) (Fin 2) ℂ) =
          compactRestriction s f k := by
      intro k
      rw [matrixFunction, dif_pos (Matrix.GeneralLinearGroup.det_ne_zero
        (complexSU2Embedding k))]
      change f _ = f (complexSU2Embedding k)
      congr 1
    simpa only [Function.comp_def, he] using hc
  · intro k t h
    apply ComplexFractionalInverse.compactRestriction_hopf_fiber s f k t
    apply Subtype.ext
    change WithLp.toLp 2 (fun i => (compactSphereCoordinate k i).re) =
      WithLp.toLp 2 (fun i => (compactSphereCoordinate t i).re)
    rw [h]

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues Filter

lemma coord_cont : Continuous compactSphereCoordinate := by
  have h0 : Continuous (fun k : ComplexSU2 => (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) :=
    (continuous_apply 0).comp ((continuous_apply 1).comp continuous_subtype_val)
  have h1 : Continuous (fun k : ComplexSU2 => (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) :=
    (continuous_apply 1).comp ((continuous_apply 1).comp continuous_subtype_val)
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun k : ComplexSU2 => ((2 * ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
      star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).re : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_re.comp (h0.mul h1.star)))
  · change Continuous (fun k : ComplexSU2 => ((2 * ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
      star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1)).im : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_im.comp (h0.mul h1.star)))
  · change Continuous (fun k : ComplexSU2 => ((‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 -
      ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp ((h0.norm.pow 2).sub (h1.norm.pow 2))

private lemma coord_star (k : ComplexSU2) (i : Fin 3) :
    star (compactSphereCoordinate k i) = compactSphereCoordinate k i := by
  fin_cases i <;> simp [compactSphereCoordinate]

noncomputable abbrev S := Set.range compactSphereCoordinate

noncomputable def q : C(ComplexSU2, S) :=
  ⟨fun k => ⟨compactSphereCoordinate k, ⟨k, rfl⟩⟩, coord_cont.subtype_mk _⟩

noncomputable def v (i : Fin 3) : C(S, ℂ) :=
  ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩

noncomputable def ev : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] C(S, ℂ) := MvPolynomial.aeval v

private lemma ev_apply (p : MvPolynomial (Fin 3) ℂ) (x : S) :
    ev p x = MvPolynomial.eval x.val p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p r hp hr => simpa only [map_add, ContinuousMap.add_apply] using congrArg₂ (· + ·) hp hr
  | mul_X p i hp => simpa only [map_mul, ContinuousMap.mul_apply, ev, MvPolynomial.aeval_X, v, ContinuousMap.coe_mk, MvPolynomial.eval_mul, MvPolynomial.eval_X] using congrArg (· * x.val i) hp

lemma star_ev (p : MvPolynomial (Fin 3) ℂ) :
    ∃ r : MvPolynomial (Fin 3) ℂ, ev r = star (ev p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C (star a), by ext x; simp [ev]⟩
  | add p r hp hr =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨r', hr'⟩ := hr
    exact ⟨p' + r', by simp [hp', hr']⟩
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    refine ⟨p' * MvPolynomial.X i, ?_⟩
    simp only [map_mul, hp']
    have hv : star (ev (MvPolynomial.X i)) = ev (MvPolynomial.X i) := by
      ext x
      obtain ⟨k, hk⟩ := x.property
      simpa [ev_apply, ← hk] using coord_star k i
    rw [star_mul, hv, mul_comm]

noncomputable def A : StarSubalgebra ℂ C(S, ℂ) where
  toSubalgebra := ev.range
  star_mem' := by
    rintro f ⟨p, rfl⟩
    exact star_ev p

private lemma sep : A.SeparatesPoints := by
  intro x y hxy
  have h : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨ev (MvPolynomial.X i), ?_, ?_⟩
  · exact ⟨ev (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩
  · simpa [ev_apply] using hi

theorem compact_polynomial_approximation (F : ComplexSU2 → ℂ)
    (hF : Continuous F)
    (hfiber : ∀ k t : ComplexSU2,
      compactSphereCoordinate k = compactSphereCoordinate t → F k = F t) :
    ∃ p : ℕ → MvPolynomial (Fin 3) ℂ,
      TendstoUniformly (fun n => polynomialCompactRestriction (p n)) F atTop := by
  classical
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp
    (isCompact_range coord_cont)
  have hq : Function.Surjective q := by
    rintro ⟨x, k, rfl⟩
    exact ⟨k, rfl⟩
  have hquot : Topology.IsQuotientMap q :=
    Topology.IsQuotientMap.of_surjective_continuous hq q.continuous
  have hfac : Function.FactorsThrough F q := by
    intro k t h
    exact hfiber k t (congrArg Subtype.val h)
  let f : C(S, ℂ) := hquot.lift ⟨F, hF⟩ hfac
  have hdesc : ∀ k, f (q k) = F k := by
    intro k
    exact congrArg (fun g : C(ComplexSU2, ℂ) => g k) (hquot.lift_comp ⟨F, hF⟩ hfac)
  have hmem : f ∈ closure (A : Set C(S, ℂ)) := by
    have ht := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
    change f ∈ (A.topologicalClosure : Set C(S, ℂ))
    rw [ht]
    trivial
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have hp : ∀ n, ∃ p : MvPolynomial (Fin 3) ℂ, ev p = g n := hg
  choose p hp using hp
  refine ⟨p, ?_⟩
  have hu := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim).comp (fun k => q k)
  have hleft : (fun n k => g n (q k)) = (fun n => polynomialCompactRestriction (p n)) := by
    funext n k
    rw [← hp n, ev_apply]
    rfl
  have hright : (fun k => f (q k)) = F := funext hdesc
  simpa only [Function.comp_def, hleft, hright] using hu

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues MeasureTheory Filter
open scoped Topology

private lemma entry_continuous (i j : Fin 2) :
    Continuous (fun k : ComplexSU2 => (k : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private lemma compactSphereCoordinate_continuous :
    Continuous (compactSphereCoordinate : ComplexSU2 → Fin 3 → ℂ) := by
  rw [continuous_pi_iff]
  intro i
  have h : Continuous (fun k : ComplexSU2 =>
      (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1)) :=
    (entry_continuous 1 0).mul (entry_continuous 1 1).star
  fin_cases i
  · simp only [compactSphereCoordinate, Matrix.cons_val_zero]
    exact RCLike.continuous_ofReal.comp ((Complex.continuous_re.comp h).const_mul 2)
  · simp only [compactSphereCoordinate, Matrix.cons_val_one, Matrix.head_cons]
    exact RCLike.continuous_ofReal.comp ((Complex.continuous_im.comp h).const_mul 2)
  · simp only [compactSphereCoordinate, Matrix.cons_val_two, Matrix.tail_cons]
    exact RCLike.continuous_ofReal.comp
      (((entry_continuous 1 0).norm.pow 2).sub ((entry_continuous 1 1).norm.pow 2))

private lemma polynomialCompactRestriction_continuous (q : MvPolynomial (Fin 3) ℂ) :
    Continuous (polynomialCompactRestriction q) := by
  simp only [polynomialCompactRestriction, LinearMap.coe_mk, AddHom.coe_mk]
  exact (MvPolynomial.continuous_eval q).comp compactSphereCoordinate_continuous

private lemma su2HarmonicCharacter_continuous' (ℓ : ℕ) :
    Continuous (su2HarmonicCharacter ℓ) := by
  have htrace : ∀ n : ℕ, Continuous (fun k : ComplexSU2 =>
      KPCompactHarmonic.symmetricPowerTrace n
        ⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
          (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa [KPCompactHarmonic.symmetricPowerTrace] using
        (continuous_const : Continuous (fun _ : ComplexSU2 => (1 : ℂ)))
    | one => simp only [KPCompactHarmonic.symmetricPowerTrace]; fun_prop
    | more n hn hn1 =>
        simp only [KPCompactHarmonic.symmetricPowerTrace]
        exact ((by fun_prop : Continuous (fun k : ComplexSU2 =>
            Matrix.trace (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn1).sub
          ((by fun_prop : Continuous (fun k : ComplexSU2 =>
            Matrix.det (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn)
  unfold su2HarmonicCharacter KPCompactHarmonic.rankOneCharacter
  simp only [(Matrix.mem_specialUnitaryGroup_iff.mp (Subtype.prop _)).2, one_pow, div_one]
  exact htrace (2 * ℓ)

theorem character_convolution_tendsto_of_uniform (μ : Measure ComplexSU2)
    (hfinite : IsFiniteMeasure μ) (ℓ : ℕ) (F : ComplexSU2 → ℂ)
    (hF : Continuous F) (p : ℕ → MvPolynomial (Fin 3) ℂ)
    (hp : TendstoUniformly (fun n => polynomialCompactRestriction (p n)) F atTop)
    (k : ComplexSU2) :
    Tendsto (fun n => ∫ t : ComplexSU2,
      star (su2HarmonicCharacter ℓ t) *
        polynomialCompactRestriction (p n) (k * t) ∂μ) atTop
      (𝓝 (∫ t : ComplexSU2,
        star (su2HarmonicCharacter ℓ t) * F (k * t) ∂μ)) := by
  classical
  letI : IsFiniteMeasure μ := hfinite
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  have hmul : Continuous (fun t : ComplexSU2 => k * t) := by fun_prop
  have hcomp := hp.comp (fun t : ComplexSU2 => k * t)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖F x‖ ≤ M := by
    have hbdd : Bornology.IsBounded (Set.range F) := (isCompact_range hF).isBounded
    obtain ⟨M, hM⟩ := hbdd.exists_norm_le
    exact ⟨M, fun x => hM (F x) ⟨x, rfl⟩⟩
  obtain ⟨Mc, hMc⟩ : ∃ M, ∀ x, ‖su2HarmonicCharacter ℓ x‖ ≤ M := by
    have hbdd : Bornology.IsBounded (Set.range fun x : ComplexSU2 =>
        su2HarmonicCharacter ℓ x) :=
      (isCompact_range (su2HarmonicCharacter_continuous' ℓ)).isBounded
    obtain ⟨M, hM⟩ := hbdd.exists_norm_le
    exact ⟨M, fun x => hM (su2HarmonicCharacter ℓ x) ⟨x, rfl⟩⟩
  have hMc0 : 0 ≤ Mc := (norm_nonneg _).trans (hMc (1 : ComplexSU2))
  refine tendsto_integral_filter_of_norm_le_const ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have hcont : Continuous (fun t : ComplexSU2 =>
        star (su2HarmonicCharacter ℓ t) *
          polynomialCompactRestriction (p n) (k * t)) :=
      ((su2HarmonicCharacter_continuous' ℓ).star).mul
        ((polynomialCompactRestriction_continuous (p n)).comp hmul)
    exact hcont.aestronglyMeasurable
  · refine ⟨Mc * (M + 1), ?_⟩
    filter_upwards [Metric.tendstoUniformly_iff.mp hcomp 1 one_pos] with n hn
    refine Eventually.of_forall fun t => ?_
    have hpoly : ‖polynomialCompactRestriction (p n) (k * t)‖ ≤ M + 1 := by
      have h1 : ‖polynomialCompactRestriction (p n) (k * t) - F (k * t)‖ < 1 := by
        rw [← dist_eq_norm, dist_comm]
        exact hn t
      calc ‖polynomialCompactRestriction (p n) (k * t)‖
          = ‖(polynomialCompactRestriction (p n) (k * t) - F (k * t)) + F (k * t)‖ := by
            ring_nf
        _ ≤ ‖polynomialCompactRestriction (p n) (k * t) - F (k * t)‖ + ‖F (k * t)‖ :=
            norm_add_le _ _
        _ ≤ 1 + M := by linarith [h1.le, hM (k * t)]
        _ = M + 1 := by ring
    rw [norm_mul, norm_star]
    exact mul_le_mul (hMc t) hpoly (norm_nonneg _) hMc0
  · refine Eventually.of_forall fun t => ?_
    exact Filter.Tendsto.const_mul (star (su2HarmonicCharacter ℓ t)) (hcomp.tendsto_at t)

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues

theorem harmonicCompactRestriction_isClosed (ℓ : ℕ) :
    IsClosed (↑((harmonicPolynomials ℓ).map polynomialCompactRestriction) :
      Set (ComplexSU2 → ℂ)) := by
  haveI : Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℂ ℓ)
  haveI : FiniteDimensional ℂ (harmonicPolynomials ℓ) :=
    Submodule.finiteDimensional_of_le (show harmonicPolynomials ℓ ≤
      MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ from inf_le_left)
  exact Submodule.closed_of_finiteDimensional _

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open MeasureTheory

theorem characterAverage_compact_polynomial (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (ℓ : ℕ) (f : PrincipalSeries s) :
    ∃ p : MvPolynomial (Fin 3) ℂ, p ∈ harmonicPolynomials ℓ ∧
      ∀ k : ComplexSU2,
        polynomialCompactRestriction p k =
          characterAverage s μ ℓ f (complexSU2Embedding k) := by
  classical
  letI : IsProbabilityMeasure μ := hprob
  obtain ⟨hcont, hfiber⟩ :=
    CompactPolynomial.principalSeries_compact_continuous_fiberInvariant s f
  obtain ⟨q, hq⟩ := CompactPolynomial.compact_polynomial_approximation
    (compactRestriction s f) hcont hfiber
  choose p hp hrestriction using
    (fun n => CompactPolynomial.polynomial_character_convolution_realization
      μ hhaar hprob ℓ (q n))
  have hlimit : Filter.Tendsto (fun n => polynomialCompactRestriction (p n))
      Filter.atTop (nhds (fun k => characterAverage s μ ℓ f
        (complexSU2Embedding k))) := by
    apply tendsto_pi_nhds.mpr
    intro k
    have h := CompactPolynomial.character_convolution_tendsto_of_uniform
      μ (inferInstance : IsFiniteMeasure μ) ℓ (compactRestriction s f)
      hcont q hq k
    have hscaled := h.const_mul (((2 * ℓ + 1 : ℕ) : ℂ))
    simpa only [hrestriction, characterAverage_formula, compactRestriction,
      LinearMap.coe_mk, AddHom.coe_mk, map_mul] using hscaled
  have hmem : (fun k => characterAverage s μ ℓ f (complexSU2Embedding k)) ∈
      (harmonicPolynomials ℓ).map polynomialCompactRestriction :=
    (CompactPolynomial.harmonicCompactRestriction_isClosed ℓ).mem_of_tendsto
      hlimit (Filter.Eventually.of_forall (fun n =>
        Submodule.mem_map.mpr ⟨p n, hp n, rfl⟩))
  obtain ⟨r, hr, heq⟩ := Submodule.mem_map.mp hmem
  exact ⟨r, hr, fun k => congrFun heq k⟩

end DedekindZetaZeroFree.KPCplxHarmonicExtraction

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.HarmonicCharacterExpansion
section








section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartRemainder

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open scoped BigOperators Topology

private lemma infinityChart_lowerUnipotent_zero_eq_one : lowerUnipotent 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]

private lemma principalSeries_identityEvaluation_norm_le_chartSeminorm_zero (s : ℝ) (f : PrincipalSeries s) :
    ‖f 1‖ ≤ chartSeminorm s 0 f := by
  have hc : Continuous (fun u : ℂ => ‖infinityCoordinate f u‖) :=
    f.property.2.2.continuous.norm
  have hb := (isCompact_closedBall (0 : ℂ) 1).image hc
  have hh : ‖infinityCoordinate f 0‖ ≤
      sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1) := by
    apply le_csSup hb.bddAbove
    exact ⟨0, by simp, rfl⟩
  change ‖f 1‖ ≤ chartSeminormValue s 0 f
  simpa only [chartSeminormValue, norm_iteratedFDeriv_zero, infinityCoordinate,
    infinityChart_lowerUnipotent_zero_eq_one] using hh.trans (le_max_right
      (sSup ((fun x : ℂ => ‖openCoordinate f x‖) '' Metric.closedBall 0 1))
      (sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1)))

private lemma principalSeries_scalarEvaluation_continuous_of_chartSeminorms (s : ℝ) (g : ComplexGL2) :
    Continuous (fun f : PrincipalSeries s => f g) := by
  let e : PrincipalSeries s →ₗ[ℂ] ℂ :=
    { toFun := fun f => f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Continuous e := by
    apply WithSeminorms.continuous_normedSpace_rng ℂ
      (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩) e
    refine ⟨{0}, 1, ?_⟩
    intro f
    simpa [e] using principalSeries_identityEvaluation_norm_le_chartSeminorm_zero s f
  have h := hc.comp ((pi_continuous s).comp
    (continuous_const.prodMk continuous_id : Continuous (fun f : PrincipalSeries s =>
      (Matrix.ProjGenLinGroup.mk g, f))))
  have he : (fun f : PrincipalSeries s => e (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk g) f)) =
      (fun f : PrincipalSeries s => f g) := by
    funext f
    change f (1 * g) = f g
    rw [one_mul]
  exact he ▸ h

theorem chart_remainder_of_summable_of_compact_tendsto (s : ℝ)
    (f : PrincipalSeries s) (a : ℕ → PrincipalSeries s)
    (hsum : ∀ n : ℕ, Summable (fun ℓ => chartSeminorm s n (a ℓ)))
    (hcompact : ∀ k : ComplexSU2,
      Filter.Tendsto (fun N => (∑ ℓ ∈ Finset.range N, a ℓ) (complexSU2Embedding k))
        Filter.atTop (nhds (f (complexSU2Embedding k)))) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in Filter.atTop,
      chartSeminorm s n ((∑ ℓ ∈ Finset.range N, a ℓ) - f) < ε := by
  classical
  letI : IsUniformAddGroup (PrincipalSeries s) := isUniformAddGroup_of_addCommGroup
  letI : CompleteSpace (PrincipalSeries s) := principalSeries_complete s
  have hp : WithSeminorms (chartSeminorm s) := ⟨rfl⟩
  have hsum_le (i : ℕ) (t : Finset ℕ) :
      chartSeminorm s i (∑ j ∈ t, a j) ≤ ∑ j ∈ t, chartSeminorm s i (a j) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ht =>
        simp only [Finset.sum_insert hj]
        exact (map_add_le_add (chartSeminorm s i) (a j) (∑ k ∈ t, a k)).trans
          (add_le_add le_rfl ht)
  have ha : Summable a := by
    apply summable_iff_cauchySeq_finset.mpr
    apply cauchySeq_finset_iff_sum_vanishing.mpr
    intro e he
    obtain ⟨⟨I, ε⟩, hε, hIe⟩ := hp.hasBasis_zero_ball.mem_iff.mp he
    have htail : ∀ i : ℕ, ∃ S : Finset ℕ, ∀ t : Finset ℕ, Disjoint t S →
        ‖∑ j ∈ t, chartSeminorm s i (a j)‖ < ε :=
      fun i => summable_iff_vanishing_norm.mp (hsum i) ε hε
    choose S hS using htail
    refine ⟨I.biUnion S, fun t ht => hIe ?_⟩
    rw [Seminorm.mem_ball_zero]
    apply Seminorm.finset_sup_apply_lt hε
    intro i hi
    exact (hsum_le i t).trans_lt ((le_abs_self _).trans_lt
      (hS i t ((Finset.disjoint_biUnion_right t I S).mp ht i hi)))
  have ht := ha.hasSum.tendsto_sum_nat
  have heq : (∑' j, a j) = f := by
    apply KPCplxIntertwinerEigenvalues.compactRestriction_injective s
    funext k
    exact tendsto_nhds_unique
      ((principalSeries_scalarEvaluation_continuous_of_chartSeminorms s (complexSU2Embedding k)).tendsto _ |>.comp ht)
      (hcompact k)
  rw [heq] at ht
  exact (hp.tendsto_nhds _ _).mp ht n

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartRemainder

end

section

namespace DedekindZetaZeroFree.KPCplxInverseTopology

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped BigOperators

open KPCplxCharacterHaar KPCplxHarmonicExtraction MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

theorem raw_average_section (s : ℝ) (μ : Measure ComplexSU2)
    (hprob : IsProbabilityMeasure μ) (ℓ : ℕ) (f : PrincipalSeries s) :
    characterAverage s μ ℓ f ∈ principalSeriesSubmodule s := by
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  refine ⟨?_, ?_, ?_⟩
  · intro a d b g
    unfold characterAverage
    simp_rw [mul_assoc]
    have hcov : ∀ k : ComplexSU2,
        f (upperTriangular a d b * (g * complexSU2Embedding k)) =
          (inductionWeight s a d : ℂ) * f (g * complexSU2Embedding k) :=
      fun k => f.property.1 a d b _
    simp_rw [hcov]
    rw [show (fun k : ComplexSU2 => star (su2HarmonicCharacter ℓ k) *
        ((inductionWeight s a d : ℂ) * f (g * complexSU2Embedding k))) =
        (fun k => (inductionWeight s a d : ℂ) *
          (star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k))) by
      funext k; ring, integral_const_mul]
    ring
  all_goals
    have hsmooth (g : ℂ → ComplexGL2)
        (hg : ContDiff ℝ (⊤ : ℕ∞) (fun z => (g z : Matrix (Fin 2) (Fin 2) ℂ))) :
        ContDiff ℝ (⊤ : ℕ∞) (fun z => characterAverage s μ ℓ f (g z)) := by
      obtain ⟨hs, hj⟩ := ChartDerivativeBounds.translated_chart_smooth_jets s f g hg
      obtain ⟨C, hC, hb⟩ := ChartDerivativeBounds.compact_weighted_integral_jet_bound
        μ hprob (fun z k => f (g z * complexSU2Embedding k)) hs hj
        (Metric.closedBall 0 1) (isCompact_closedBall 0 1) 0
      obtain ⟨hc, hn⟩ := ChartDerivativeBounds.su2_character_continuous_norm_bound ℓ
      have hi := (hb (fun k => star (su2HarmonicCharacter ℓ k))
        ((2 * ℓ + 1 : ℕ) : ℝ) hc.star (by positivity)
        (fun k => by simpa only [norm_star] using hn k)).1
      exact contDiff_const.mul hi
  · apply hsmooth (fun z => weyl * upperUnipotent z)
    unfold upperUnipotent
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ =>
      (weyl : Matrix (Fin 2) (Fin 2) ℂ) * !![1, z; 0, 1])
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  · apply hsmooth lowerUnipotent
    unfold lowerUnipotent
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ =>
      (!![1, 0; z, 1] : Matrix (Fin 2) (Fin 2) ℂ))
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

noncomputable def averageSection (s : ℝ) (μ : Measure ComplexSU2)
    (hprob : IsProbabilityMeasure μ) (ℓ : ℕ) (f : PrincipalSeries s) : PrincipalSeries s :=
  ⟨characterAverage s μ ℓ f, raw_average_section s μ hprob ℓ f⟩

private theorem average_summable (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ) (f : PrincipalSeries s) :
    Summable (fun ℓ => averageSection s μ hprob ℓ f) := by
  classical
  let a := fun ℓ => averageSection s μ hprob ℓ f
  letI : IsUniformAddGroup (PrincipalSeries s) := isUniformAddGroup_of_addCommGroup
  letI : CompleteSpace (PrincipalSeries s) := principalSeries_complete s
  have hp : WithSeminorms (chartSeminorm s) := ⟨rfl⟩
  have hsum := ChartRemainder.characterAverage_chartSeminorm_summable
    s μ hhaar hprob f a (fun _ _ => rfl)
  have hsum_le (i : ℕ) (t : Finset ℕ) :
      chartSeminorm s i (∑ j ∈ t, a j) ≤ ∑ j ∈ t, chartSeminorm s i (a j) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ht =>
      simp only [Finset.sum_insert hj]
      exact (map_add_le_add (chartSeminorm s i) _ _).trans (add_le_add le_rfl ht)
  apply summable_iff_cauchySeq_finset.mpr
  apply cauchySeq_finset_iff_sum_vanishing.mpr
  intro e he
  obtain ⟨⟨I, ε⟩, hε, hIe⟩ := hp.hasBasis_zero_ball.mem_iff.mp he
  have htail : ∀ i : ℕ, ∃ S : Finset ℕ, ∀ t : Finset ℕ, Disjoint t S →
      ‖∑ j ∈ t, chartSeminorm s i (a j)‖ < ε :=
    fun i => summable_iff_vanishing_norm.mp (hsum i) ε hε
  choose S hS using htail
  refine ⟨I.biUnion S, fun t ht => hIe ?_⟩
  rw [Seminorm.mem_ball_zero]
  apply Seminorm.finset_sup_apply_lt hε
  intro i hi
  exact (hsum_le i t).trans_lt ((le_abs_self _).trans_lt
    (hS i t ((Finset.disjoint_biUnion_right t I S).mp ht i hi)))

noncomputable def evalOne (s : ℝ) : PrincipalSeries s →L[ℂ] ℂ := by
  let e : PrincipalSeries s →ₗ[ℂ] ℂ :=
    { toFun := fun f => f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨e, ?_⟩
  apply WithSeminorms.continuous_normedSpace_rng ℂ
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩) e
  refine ⟨{0}, 1, ?_⟩
  intro f
  have hc : Continuous (fun u : ℂ => ‖infinityCoordinate f u‖) :=
    f.property.2.2.continuous.norm
  have hh : ‖infinityCoordinate f 0‖ ≤
      sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1) := by
    apply le_csSup ((isCompact_closedBall (0 : ℂ) 1).image hc).bddAbove
    exact ⟨0, by simp, rfl⟩
  have hz : lowerUnipotent 0 = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]
  simp only [Finset.sup_singleton, one_smul]
  change ‖f 1‖ ≤ chartSeminormValue s 0 f
  simpa only [chartSeminormValue,
    norm_iteratedFDeriv_zero, infinityCoordinate, hz] using
    hh.trans (le_max_right
      (sSup ((fun x : ℂ => ‖openCoordinate f x‖) '' Metric.closedBall 0 1))
      (sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1)))

theorem embedding_continuous : Continuous complexSU2Embedding := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · have he (k : ComplexSU2) :
        (↑(complexSU2Embedding k)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
          star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← map_inv]
      rfl
    simp_rw [he]
    exact continuous_subtype_val.star

theorem eval_continuous (s : ℝ) (g : ComplexGL2) :
    Continuous (fun f : PrincipalSeries s => f g) := by
  have hc := (evalOne s).continuous.comp ((pi_continuous s).comp
    (continuous_const.prodMk continuous_id : Continuous (fun f : PrincipalSeries s =>
      (Matrix.ProjGenLinGroup.mk g, f))))
  convert hc using 1
  funext f
  dsimp only [Function.comp_def, evalOne]
  change f g = f (1 * g)
  rw [one_mul]

theorem average_eval_continuous (s : ℝ) (μ : Measure ComplexSU2)
    (hprob : IsProbabilityMeasure μ) (ℓ : ℕ) (g : ComplexGL2) :
    Continuous (fun f : PrincipalSeries s => characterAverage s μ ℓ f g) := by
  letI : IsProbabilityMeasure μ := hprob
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  have hj : Continuous (fun p : PrincipalSeries s × ComplexSU2 =>
      p.1 (g * complexSU2Embedding p.2)) := by
    have hproj : Continuous (Matrix.ProjGenLinGroup.mk : ComplexGL2 → ComplexPGL2) :=
      continuous_coinduced_rng
    have h := (evalOne s).continuous.comp ((pi_continuous s).comp
      ((hproj.comp ((continuous_const : Continuous (fun _ : PrincipalSeries s × ComplexSU2 => g)).mul
        (embedding_continuous.comp continuous_snd))).prodMk continuous_fst))
    convert h using 1
    funext p
    dsimp only [Function.comp_def, evalOne]
    change p.1 (g * complexSU2Embedding p.2) = p.1 (1 * (g * complexSU2Embedding p.2))
    rw [one_mul]
  obtain ⟨hc, _⟩ := ChartDerivativeBounds.su2_character_continuous_norm_bound ℓ
  have hi : Continuous (fun f : PrincipalSeries s => ∫ k : ComplexSU2,
      star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k) ∂μ) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
    · exact ((hc.comp continuous_snd).star.mul hj).continuousOn
    · intro p x hp hx
      exact (hx (Set.mem_univ x)).elim
  exact continuous_const.mul hi

noncomputable def averageEval (s : ℝ) (μ : Measure ComplexSU2)
    (hprob : IsProbabilityMeasure μ) (ℓ : ℕ) (g : ComplexGL2) :
    PrincipalSeries s →L[ℂ] ℂ := by
  letI : IsProbabilityMeasure μ := hprob
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  let L : PrincipalSeries s →ₗ[ℂ] ℂ :=
    { toFun := fun f => characterAverage s μ ℓ f g
      map_add' := by
        intro f h
        unfold characterAverage
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        rw [integral_add]
        · ring
        all_goals
          apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
          obtain ⟨hc, _⟩ := ChartDerivativeBounds.su2_character_continuous_norm_bound ℓ
          apply hc.star.mul
          have horbit (v : PrincipalSeries s) : Continuous (fun k : ComplexSU2 =>
              v (g * complexSU2Embedding k)) := by
            have h := (pi_continuous s).comp
              (((continuous_coinduced_rng : Continuous (Matrix.ProjGenLinGroup.mk :
                ComplexGL2 → ComplexPGL2)).comp
                ((continuous_const : Continuous (fun _ : ComplexSU2 => g)).mul embedding_continuous)).prodMk
                (continuous_const : Continuous (fun _ : ComplexSU2 => v)))
            have hi := (evalOne s).continuous.comp h
            convert hi using 1
            funext k
            dsimp only [Function.comp_def, evalOne]
            change v (g * complexSU2Embedding k) = v (1 * (g * complexSU2Embedding k))
            rw [one_mul]
          exact horbit _
      map_smul' := by
        intro c f
        unfold characterAverage
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        simp_rw [show ∀ k : ComplexSU2, star (su2HarmonicCharacter ℓ k) *
          (c * f (g * complexSU2Embedding k)) = c *
            (star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k)) by
          intro k; ring]
        rw [integral_const_mul]
        ring }
  exact ⟨L, average_eval_continuous s μ hprob ℓ g⟩

noncomputable def evaluation (s : ℝ) (g : ComplexGL2) :
    PrincipalSeries s →L[ℂ] ℂ :=
  ⟨{ toFun := fun f => f g, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }, eval_continuous s g⟩

private theorem average_on_harmonic (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (j : ℕ) (f : PrincipalSeries s) (hf : f ∈ harmonicKType s j)
    (ℓ : ℕ) (k : ComplexSU2) :
    characterAverage s μ ℓ f (complexSU2Embedding k) =
      if ℓ = j then f (complexSU2Embedding k) else 0 := by
  obtain ⟨p, hp, he⟩ := Submodule.mem_map.mp hf
  have hv (t : ComplexSU2) : f (complexSU2Embedding t) = polynomialCompactRestriction p t :=
    (congrFun he t).symm
  unfold characterAverage
  simp_rw [← map_mul, hv]
  by_cases hℓ : ℓ = j
  · subst ℓ
    rw [if_pos rfl]
    exact CompactPolynomial.harmonic_character_projection_diagonal μ hhaar hprob j p hp k
  · rw [if_neg hℓ]
    rw [CompactPolynomial.harmonic_character_projection_off_diagonal
      μ hhaar hprob ℓ j (Ne.symm hℓ) p hp k, mul_zero]

private theorem average_tsum_eq (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ) (f : PrincipalSeries s) :
    (∑' ℓ, averageSection s μ hprob ℓ f) = f := by
  classical
  letI : IsUniformAddGroup (PrincipalSeries s) := isUniformAddGroup_of_addCommGroup
  letI := principalSeries_metrizable s
  letI := principalSeries_complete s
  letI : ContinuousSMul ℂ (PrincipalSeries s) :=
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩).continuousSMul
  letI : BarrelledSpace ℂ (PrincipalSeries s) := by
    letI := IsUniformAddGroup.uniformity_countably_generated (α := PrincipalSeries s)
    infer_instance
  apply compactRestriction_injective s
  funext k
  let P : ℕ → PrincipalSeries s →L[ℂ] ℂ :=
    fun N => ∑ ℓ ∈ Finset.range N, averageEval s μ hprob ℓ (complexSU2Embedding k)
  let F : PrincipalSeries s → ℂ :=
    fun v => (∑' ℓ, averageSection s μ hprob ℓ v) (complexSU2Embedding k)
  have hlim : Filter.Tendsto (fun N v => P N v) Filter.atTop (nhds F) := by
    apply tendsto_pi_nhds.mpr
    intro v
    have h := ((evaluation s (complexSU2Embedding k)).continuous.tendsto _).comp
      ((average_summable s μ hhaar hprob v).hasSum.tendsto_sum_nat)
    have he (N : ℕ) : P N v =
        (∑ ℓ ∈ Finset.range N, averageSection s μ hprob ℓ v) (complexSU2Embedding k) := by
      simp only [P, ContinuousLinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
      rfl
    simp only [he]
    exact h
  let T : PrincipalSeries s →L[ℂ] ℂ := continuousLinearMapOfTendsto P hlim
  have hT (v : PrincipalSeries s) : T v = F v := rfl
  let E := evaluation s (complexSU2Embedding k)
  let U := (T - E).ker
  have hclosed : IsClosed (U : Set (PrincipalSeries s)) := (T - E).isClosed_ker
  have hall : ∀ j, harmonicKType s j ≤ U := by
    intro j v hv
    have hevent : (fun N => P N v) =ᶠ[Filter.atTop] (fun _ => v (complexSU2Embedding k)) := by
      filter_upwards [Filter.eventually_gt_atTop j] with N hN
      dsimp only [P]
      simp only [ContinuousLinearMap.sum_apply]
      change (∑ ℓ ∈ Finset.range N, characterAverage s μ ℓ v (complexSU2Embedding k)) = _
      simp_rw [average_on_harmonic s μ hhaar hprob j v hv]
      simp [Finset.mem_range, hN]
    have heq : F v = v (complexSU2Embedding k) :=
      tendsto_nhds_unique ((tendsto_pi_nhds.mp hlim) v)
        (tendsto_const_nhds.congr' hevent.symm)
    change (T - E) v = 0
    rw [ContinuousLinearMap.sub_apply, hT, heq]
    exact sub_self _
  have htop := KPCplxActualImageProof.closed_harmonic_exhaustion s U hclosed hall
  have hmem : f ∈ U := by rw [htop]; trivial
  have hTf : T f = E f := sub_eq_zero.mp hmem
  exact (hT f).symm.trans hTf

theorem harmonic_finiteSum_approximation (s : ℝ) (f : PrincipalSeries s) :
    ∃ a : ℕ → PrincipalSeries s,
      (∀ ℓ, a ℓ ∈ harmonicKType s ℓ) ∧
      Filter.Tendsto (fun N => ∑ ℓ ∈ Finset.range N, a ℓ)
        Filter.atTop (nhds f) := by
  classical
  obtain ⟨μ, hhaar, hprob⟩ := exists_su2_probability_haar
  refine ⟨fun ℓ => averageSection s μ hprob ℓ f, ?_, ?_⟩
  · intro ℓ
    obtain ⟨p, hp, he⟩ := characterAverage_compact_polynomial s μ hhaar hprob ℓ f
    exact Submodule.mem_map.mpr ⟨p, hp, funext he⟩
  · have h := (average_summable s μ hhaar hprob f).hasSum.tendsto_sum_nat
    rw [average_tsum_eq s μ hhaar hprob f] at h
    exact h

end DedekindZetaZeroFree.KPCplxInverseTopology

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartRemainder
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues MeasureTheory
open scoped BigOperators Topology

private lemma lowerUnipotent_zero_eq_identity : lowerUnipotent 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]

private lemma principalSeries_identity_eval_norm_le_chartSeminorm_zero (s : ℝ) (f : PrincipalSeries s) :
    ‖f 1‖ ≤ chartSeminorm s 0 f := by
  have hc : Continuous (fun u : ℂ => ‖infinityCoordinate f u‖) :=
    f.property.2.2.continuous.norm
  have hb := (isCompact_closedBall (0 : ℂ) 1).image hc
  have hh : ‖infinityCoordinate f 0‖ ≤
      sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1) := by
    apply le_csSup hb.bddAbove
    exact ⟨0, by simp, rfl⟩
  change ‖f 1‖ ≤ chartSeminormValue s 0 f
  simpa only [chartSeminormValue, norm_iteratedFDeriv_zero, infinityCoordinate,
    lowerUnipotent_zero_eq_identity] using hh.trans (le_max_right
      (sSup ((fun x : ℂ => ‖openCoordinate f x‖) '' Metric.closedBall 0 1))
      (sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1)))

private lemma eval_one_continuous (s : ℝ) :
    Continuous (fun f : PrincipalSeries s => f 1) := by
  let e : PrincipalSeries s →ₗ[ℂ] ℂ :=
    { toFun := fun f => f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply WithSeminorms.continuous_normedSpace_rng ℂ
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩) e
  refine ⟨{0}, 1, ?_⟩
  intro f
  simpa [e] using principalSeries_identity_eval_norm_le_chartSeminorm_zero s f

private lemma principalSeries_complexGL2_evaluation_continuous (s : ℝ) (g : ComplexGL2) :
    Continuous (fun f : PrincipalSeries s => f g) := by
  have h := (eval_one_continuous s).comp ((pi_continuous s).comp
    (continuous_const.prodMk continuous_id : Continuous (fun f : PrincipalSeries s =>
      (Matrix.ProjGenLinGroup.mk g, f))))
  have he : (fun f : PrincipalSeries s => KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk g) f 1) =
      (fun f : PrincipalSeries s => f g) := by
    funext f
    change f (1 * g) = f g
    rw [one_mul]
  exact he ▸ h

private lemma embedding_continuous : Continuous complexSU2Embedding := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · have he (k : ComplexSU2) :
        (↑(complexSU2Embedding k)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
          star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← map_inv]
      rfl
    simp_rw [he]
    exact continuous_subtype_val.star

private lemma character_continuous (ℓ : ℕ) : Continuous (su2HarmonicCharacter ℓ) := by
  have htrace : ∀ n : ℕ, Continuous (fun k : ComplexSU2 =>
      KPCompactHarmonic.symmetricPowerTrace n
        ⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
          (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa [KPCompactHarmonic.symmetricPowerTrace] using
        (continuous_const : Continuous (fun _ : ComplexSU2 => (1 : ℂ)))
    | one => simp only [KPCompactHarmonic.symmetricPowerTrace]; fun_prop
    | more n hn hn1 =>
        simp only [KPCompactHarmonic.symmetricPowerTrace]
        exact ((by fun_prop : Continuous (fun k : ComplexSU2 =>
            Matrix.trace (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn1).sub
          ((by fun_prop : Continuous (fun k : ComplexSU2 =>
            Matrix.det (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn)
  unfold su2HarmonicCharacter KPCompactHarmonic.rankOneCharacter
  simp only [(Matrix.mem_specialUnitaryGroup_iff.mp (Subtype.prop _)).2, one_pow, div_one]
  exact htrace (2 * ℓ)

private lemma average_continuous (s : ℝ) (μ : Measure ComplexSU2)
    (hprob : IsProbabilityMeasure μ) (ℓ : ℕ) (g : ComplexGL2) :
    Continuous (fun f : PrincipalSeries s => characterAverage s μ ℓ f g) := by
  letI : IsProbabilityMeasure μ := hprob
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  have hj : Continuous (fun p : PrincipalSeries s × ComplexSU2 =>
      p.1 (g * complexSU2Embedding p.2)) := by
    have hproj : Continuous (Matrix.ProjGenLinGroup.mk : ComplexGL2 → ComplexPGL2) :=
      continuous_coinduced_rng
    have h := (eval_one_continuous s).comp ((pi_continuous s).comp
      ((hproj.comp ((continuous_const : Continuous (fun _ : PrincipalSeries s × ComplexSU2 => g)).mul
          (embedding_continuous.comp continuous_snd))).prodMk
        continuous_fst))
    have he : (fun p : PrincipalSeries s × ComplexSU2 =>
        KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (g * complexSU2Embedding p.2)) p.1 1) =
        (fun p : PrincipalSeries s × ComplexSU2 => p.1 (g * complexSU2Embedding p.2)) := by
      funext p
      change p.1 (1 * (g * complexSU2Embedding p.2)) = _
      rw [one_mul]
    exact he ▸ h
  have hi : Continuous (fun f : PrincipalSeries s => ∫ t : ComplexSU2,
      star (su2HarmonicCharacter ℓ t) * f (g * complexSU2Embedding t) ∂μ) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
    · exact (((character_continuous ℓ).comp continuous_snd).star.mul hj).continuousOn
    · intro p x hp hx
      exact (hx (Set.mem_univ x)).elim
  exact continuous_const.mul hi

private lemma average_partialSum_harmonic (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (b : ℕ → PrincipalSeries s) (hb : ∀ ℓ, b ℓ ∈ harmonicKType s ℓ)
    (ℓ N : ℕ) (k : ComplexSU2) :
    characterAverage s μ ℓ (∑ j ∈ Finset.range N, b j) (complexSU2Embedding k) =
      if ℓ < N then b ℓ (complexSU2Embedding k) else 0 := by
  classical
  have hpol : ∀ j, ∃ p : MvPolynomial (Fin 3) ℂ,
      p ∈ harmonicPolynomials j ∧ polynomialCompactRestriction p = compactRestriction s (b j) := by
    intro j
    exact Submodule.mem_map.mp (hb j)
  choose p hp heq using hpol
  have hv (j : ℕ) (t : ComplexSU2) :
      b j (complexSU2Embedding t) = polynomialCompactRestriction (p j) t :=
    (congrFun (heq j) t).symm
  unfold characterAverage
  simp only [Submodule.coe_sum, Finset.sum_apply]
  simp_rw [← map_mul, hv]
  rw [CompactPolynomial.harmonic_character_projection μ hhaar hprob ℓ
    (Finset.range N) p (fun j _ => hp j) k]
  simp only [Finset.mem_range, ← hv]

theorem characterAverage_compact_partialSums_tendsto (s : ℝ)
    (μ : Measure ComplexSU2) (hhaar : μ.IsHaarMeasure)
    (hprob : IsProbabilityMeasure μ) (f : PrincipalSeries s)
    (a : ℕ → PrincipalSeries s)
    (ha : ∀ ℓ g, a ℓ g = characterAverage s μ ℓ f g) :
    ∀ k : ComplexSU2,
      Filter.Tendsto (fun N => (∑ ℓ ∈ Finset.range N, a ℓ) (complexSU2Embedding k))
        Filter.atTop (nhds (f (complexSU2Embedding k))) := by
  classical
  obtain ⟨b, hb, hlim⟩ := KPCplxInverseTopology.harmonic_finiteSum_approximation s f
  have hcoef (ℓ : ℕ) (k : ComplexSU2) :
      characterAverage s μ ℓ f (complexSU2Embedding k) = b ℓ (complexSU2Embedding k) := by
    have ht := ((average_continuous s μ hprob ℓ (complexSU2Embedding k)).tendsto f).comp hlim
    have hevent : (fun N => characterAverage s μ ℓ (∑ j ∈ Finset.range N, b j)
        (complexSU2Embedding k)) =ᶠ[Filter.atTop] (fun _ => b ℓ (complexSU2Embedding k)) := by
      filter_upwards [Filter.eventually_gt_atTop ℓ] with N hN
      rw [average_partialSum_harmonic s μ hhaar hprob b hb ℓ N k, if_pos hN]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hevent.symm)
  have hab : a = b := by
    funext ℓ
    apply compactRestriction_injective s
    funext k
    exact (ha ℓ _).trans (hcoef ℓ k)
  rw [hab]
  intro k
  exact ((principalSeries_complexGL2_evaluation_continuous s (complexSU2Embedding k)).tendsto f).comp hlim

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartRemainder

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open MeasureTheory
open scoped BigOperators Topology

theorem characterAverage_chart_remainder (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : PrincipalSeries s) (a : ℕ → PrincipalSeries s)
    (ha : ∀ ℓ g, a ℓ g = characterAverage s μ ℓ f g) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in Filter.atTop,
      chartSeminorm s n ((∑ ℓ ∈ Finset.range N, a ℓ) - f) < ε := by
  exact ChartRemainder.chart_remainder_of_summable_of_compact_tendsto s f a
    (ChartRemainder.characterAverage_chartSeminorm_summable s μ hhaar hprob f a ha)
    (ChartRemainder.characterAverage_compact_partialSums_tendsto s μ hhaar hprob f a ha) n

end DedekindZetaZeroFree.KPCplxHarmonicExtraction

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open MeasureTheory Set
open scoped BigOperators Topology Matrix.Norms.Elementwise

theorem su2HarmonicCharacter_continuous (ℓ : ℕ) : Continuous (su2HarmonicCharacter ℓ) := by
  have htrace : ∀ n : ℕ, Continuous (fun k : ComplexSU2 =>
      KPCompactHarmonic.symmetricPowerTrace n
        ⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
          (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa [KPCompactHarmonic.symmetricPowerTrace] using
        (continuous_const : Continuous (fun _ : ComplexSU2 => (1 : ℂ)))
    | one => simp only [KPCompactHarmonic.symmetricPowerTrace]; fun_prop
    | more n hn hn1 =>
        simp only [KPCompactHarmonic.symmetricPowerTrace]
        exact ((by fun_prop : Continuous (fun k : ComplexSU2 => Matrix.trace (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn1).sub
          ((by fun_prop : Continuous (fun k : ComplexSU2 => Matrix.det (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn)
  unfold su2HarmonicCharacter KPCompactHarmonic.rankOneCharacter
  simp only [(Matrix.mem_specialUnitaryGroup_iff.mp (Subtype.prop _)).2, one_pow, div_one]
  exact htrace (2 * ℓ)
private theorem matrixFunction_eval (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f (g : Matrix (Fin 2) (Fin 2) ℂ) = f g := by
  rw [matrixFunction, dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  apply Units.ext
  rfl

theorem principalSeries_su2_orbit_continuous (s : ℝ) (f : PrincipalSeries s) (g : ComplexGL2) :
    Continuous (fun k : ComplexSU2 => f (g * complexSU2Embedding k)) := by
  have hf := ((principalSeries_mem_iff s f).mp f.property).2.continuousOn
  have hm : Continuous (fun k : ComplexSU2 =>
      ((g * complexSU2Embedding k : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp only [Matrix.GeneralLinearGroup.coe_mul]
    change Continuous (fun k : ComplexSU2 =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ))
    fun_prop
  have hc := hf.comp_continuous hm (fun k =>
    Matrix.GeneralLinearGroup.det_ne_zero (g * complexSU2Embedding k))
  simpa only [Function.comp_def, matrixFunction_eval] using hc

theorem characterAverage_integrable (s : ℝ) (μ : Measure ComplexSU2)
    (hprob : IsProbabilityMeasure μ) (ℓ : ℕ) (f : PrincipalSeries s) (g : ComplexGL2) :
    Integrable (fun k : ComplexSU2 =>
      star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k)) μ := by
  letI : IsProbabilityMeasure μ := hprob
  have hcompact : IsCompact (ComplexSU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have heq : Set.range (fun k : ComplexSU2 => (k : Matrix (Fin 2) (Fin 2) ℂ)) =
        (ComplexSU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := Subtype.range_coe
    rw [← heq]
    exact complexSU2_isCompact
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp hcompact
  exact ((su2HarmonicCharacter_continuous ℓ).star.mul (principalSeries_su2_orbit_continuous s f g)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma lower_zero : lowerUnipotent 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]

private lemma eval_one_bound (s : ℝ) (f : PrincipalSeries s) : ‖f 1‖ ≤ chartSeminorm s 0 f := by
  have hc : Continuous (fun u : ℂ => ‖infinityCoordinate f u‖) := f.property.2.2.continuous.norm
  have hb := (isCompact_closedBall (0 : ℂ) 1).image hc
  have hh : ‖infinityCoordinate f 0‖ ≤ sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1) := by
    apply le_csSup hb.bddAbove
    exact ⟨0, by simp, rfl⟩
  change ‖f 1‖ ≤ chartSeminormValue s 0 f
  simpa only [chartSeminormValue, norm_iteratedFDeriv_zero, infinityCoordinate, lower_zero] using hh.trans (le_max_right
    (sSup ((fun x : ℂ => ‖openCoordinate f x‖) '' Metric.closedBall 0 1))
    (sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1)))

private lemma eval_one_cont (s : ℝ) : Continuous (fun f : PrincipalSeries s => f 1) := by
  let e : PrincipalSeries s →ₗ[ℂ] ℂ :=
    { toFun := fun f => f 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply WithSeminorms.continuous_normedSpace_rng ℂ (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩) e
  refine ⟨{0}, 1, ?_⟩
  intro f
  simpa [e] using eval_one_bound s f

theorem principalSeries_evaluation_continuous (s : ℝ) (g : ComplexGL2) :
    Continuous (fun f : PrincipalSeries s => f g) := by
  have h := (eval_one_cont s).comp ((pi_continuous s).comp
    (continuous_const.prodMk continuous_id : Continuous (fun f : PrincipalSeries s => (Matrix.ProjGenLinGroup.mk g, f))))
  have he : (fun f : PrincipalSeries s =>
      KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk g) f 1) = (fun f : PrincipalSeries s => f g) := by
    funext f
    change f (1 * g) = f g
    rw [one_mul]
  exact he ▸ h

private lemma su2_embed_cont : Continuous complexSU2Embedding := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · have he (k : ComplexSU2) : (↑(complexSU2Embedding k)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hk : complexSU2Embedding k⁻¹ = (complexSU2Embedding k)⁻¹ := map_inv _ _
      rw [← hk]
      rfl
    simp_rw [he]
    exact continuous_subtype_val.star

theorem principalSeries_su2_section_orbit_continuous (s : ℝ) (f : PrincipalSeries s) :
    Continuous (fun k : ComplexSU2 => KPCplxPrincipalSeriesCharts.rightTranslate s (complexSU2Embedding k) f) := by
  have hproj : Continuous (Matrix.ProjGenLinGroup.mk : ComplexGL2 → ComplexPGL2) :=
    continuous_coinduced_rng
  exact (pi_continuous s).comp ((hproj.comp su2_embed_cont).prodMk continuous_const)

theorem principalSeries_compact_barycenter_exists (s : ℝ) (μ : Measure ComplexSU2)
    (hprob : IsProbabilityMeasure μ) (F : ComplexSU2 → PrincipalSeries s)
    (hc : Continuous F) (hint : ∀ g, Integrable (fun k => F k g) μ) :
    ∃ v : PrincipalSeries s, v ∈ closure (convexHull ℝ (Set.range F)) ∧
      ∀ g, v g = ∫ k, F k g ∂μ := by
  classical
  letI : IsProbabilityMeasure μ := hprob
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  letI : IsUniformAddGroup (PrincipalSeries s) := isUniformAddGroup_of_addCommGroup
  letI : T2Space (PrincipalSeries s) := principalSeries_t2 s
  letI : CompleteSpace (PrincipalSeries s) := principalSeries_complete s
  letI : ContinuousSMul ℂ (PrincipalSeries s) :=
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩).continuousSMul
  letI : ContinuousSMul ℝ (PrincipalSeries s) := ⟨by
    have h := (continuous_smul : Continuous (fun p : ℂ × PrincipalSeries s => p.1 • p.2)).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)
    exact h⟩
  letI : LocallyConvexSpace ℝ (PrincipalSeries s) := principalSeries_locallyConvex s
  let C := closure (convexHull ℝ (Set.range F))
  have hCc : IsCompact C := ((isCompact_range hc).totallyBounded.convexHull.closure).isCompact_of_isComplete isClosed_closure.isComplete
  have hCv : Convex ℝ C := (convex_convexHull ℝ (Set.range F)).closure
  have hCF (k : ComplexSU2) : F k ∈ C := subset_closure (subset_convexHull ℝ _ ⟨k, rfl⟩)
  have hfin (u : Finset ComplexGL2) :
      (C ∩ ⋂ g ∈ u, {w : PrincipalSeries s | w g = ∫ k, F k g ∂μ}).Nonempty := by
    let E : PrincipalSeries s →ₗ[ℝ] (u → ℂ) :=
      { toFun := fun w g => w g.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hec : Continuous E := continuous_pi fun g => principalSeries_evaluation_continuous s g.val
    have hei : Integrable (fun k => E (F k)) μ := integrable_pi_iff.mpr (fun g => hint g.val)
    have hex : (∫ k, E (F k) ∂μ) ∈ E '' C :=
      (hCv.linear_image E).integral_mem (hCc.image hec).isClosed
        (Filter.Eventually.of_forall fun k => ⟨F k, hCF k, rfl⟩) hei
    obtain ⟨w, hwC, hw⟩ := hex
    refine ⟨w, hwC, ?_⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro g hg
    have hg' := congrFun hw ⟨g, hg⟩
    have hi := (ContinuousLinearMap.proj (R := ℝ) (i := (⟨g, hg⟩ : u))).integral_comp_comm hei
    change w g = (∫ k, E (F k) ∂μ) ⟨g, hg⟩ at hg'
    exact hg'.trans hi.symm
  obtain ⟨w, hwC, hw⟩ := hCc.inter_iInter_nonempty
    (fun g => {w : PrincipalSeries s | w g = ∫ k, F k g ∂μ})
    (fun g => isClosed_eq (principalSeries_evaluation_continuous s g) continuous_const) hfin
  exact ⟨w, hwC, fun g => Set.mem_iInter.mp hw g⟩

theorem characterAverage_section_exists (s : ℝ) (μ : Measure ComplexSU2)
    (hprob : IsProbabilityMeasure μ) (ℓ : ℕ) (f : PrincipalSeries s) :
    ∃ v : PrincipalSeries s, ∀ g, v g = characterAverage s μ ℓ f g := by
  let D : ℂ := ((2 * ℓ + 1 : ℕ) : ℂ)
  let F : ComplexSU2 → PrincipalSeries s := fun k =>
    (D * star (su2HarmonicCharacter ℓ k)) • KPCplxPrincipalSeriesCharts.rightTranslate s (complexSU2Embedding k) f
  letI : ContinuousSMul ℂ (PrincipalSeries s) :=
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩).continuousSMul
  have hc : Continuous F :=
    (continuous_const.mul (su2HarmonicCharacter_continuous ℓ).star).smul
      (principalSeries_su2_section_orbit_continuous s f)
  have hF (k : ComplexSU2) (g : ComplexGL2) :
      F k g = D * (star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k)) := by
    change (D * star (su2HarmonicCharacter ℓ k)) * f (g * complexSU2Embedding k) = _
    exact mul_assoc _ _ _
  have hint : ∀ g, Integrable (fun k => F k g) μ := by
    intro g
    simp_rw [hF]
    exact (characterAverage_integrable s μ hprob ℓ f g).const_mul D
  obtain ⟨v, _, hv⟩ := principalSeries_compact_barycenter_exists s μ hprob F hc hint
  refine ⟨v, fun g => ?_⟩
  rw [hv g]
  simp_rw [hF]
  exact integral_const_mul D _

theorem character_average_harmonic_expansion (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : PrincipalSeries s) :
    ∃ a : ℕ → PrincipalSeries s,
      (∀ ℓ g, Integrable (fun k : ComplexSU2 =>
        star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k)) μ) ∧
      (∀ ℓ g, a ℓ g = characterAverage s μ ℓ f g) ∧
      (∀ ℓ, a ℓ ∈ harmonicKType s ℓ) ∧
      Filter.Tendsto (fun N => ∑ ℓ ∈ Finset.range N, a ℓ)
        Filter.atTop (nhds f) := by
  classical
  choose a ha using fun ℓ => characterAverage_section_exists s μ hprob ℓ f
  refine ⟨a, fun ℓ g => characterAverage_integrable s μ hprob ℓ f g,
    ha, ?_, ?_⟩
  · intro ℓ
    obtain ⟨p, hp, hpk⟩ := characterAverage_compact_polynomial s μ hhaar hprob ℓ f
    change compactRestriction s (a ℓ) ∈
      (harmonicPolynomials ℓ).map polynomialCompactRestriction
    refine ⟨p, hp, ?_⟩
    ext k
    exact (hpk k).trans ((ha ℓ (complexSU2Embedding k)).symm)
  · apply (WithSeminorms.tendsto_nhds
      (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩)
      (fun N => ∑ ℓ ∈ Finset.range N, a ℓ) f).mpr
    intro n ε hε
    exact characterAverage_chart_remainder s μ hhaar hprob f a ha n ε hε

end DedekindZetaZeroFree.KPCplxHarmonicExtraction

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.HarmonicPropagationAndOrbitDifferentiation
section









section

namespace DedekindZetaZeroFree.KPCplxHarmonicPropagation

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

theorem harmonic_le_of_nonzero_vector (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s)) (hinv : IsKInvariant s U)
    (n : ℕ) (v : PrincipalSeries s)
    (hvU : v ∈ U) (hvtype : v ∈ harmonicKType s n) (hv : v ≠ 0) :
    harmonicKType s n ≤ U := by
  have hWinv : IsKInvariant s (U ⊓ harmonicKType s n) := by
    intro k f hf
    exact ⟨hinv k f hf.1, (harmonicKType_multiplicity_one s n).1 k f hf.2⟩
  have hmem : v ∈ U ⊓ harmonicKType s n := ⟨hvU, hvtype⟩
  have hW : U ⊓ harmonicKType s n = harmonicKType s n := by
    rcases (harmonicKType_multiplicity_one s n).2.2.1 (U ⊓ harmonicKType s n)
      inf_le_right hWinv with h | h
    · exact absurd (by rw [h] at hmem; exact hmem) (by simpa using hv)
    · exact h
  rw [← hW]
  exact inf_le_left

end DedekindZetaZeroFree.KPCplxHarmonicPropagation

end

section

namespace DedekindZetaZeroFree.KPCplxLoweringHarmonicDecomposition

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open MvPolynomial
open scoped BigOperators
open ComplexFractionalInverse.FiniteFischerRaw

private theorem partials_commute (i j : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  ext d
  simp only [coeff_pderiv]
  by_cases hij : i = j
  · subst j; rfl
  · simp [Finsupp.single_apply, hij, Ne.symm hij, add_comm, add_left_comm, add_assoc,
      mul_comm, mul_left_comm]

private theorem harmonic_partial_mem (n : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials (n + 1)) (i : Fin 3) :
    pderiv i p ∈ harmonicPolynomials n := by
  refine ⟨by simpa using hp.1.pderiv (i := i), ?_⟩
  change polynomialLaplacian (pderiv i p) = 0
  have hc : polynomialLaplacian (pderiv i p) = pderiv i (polynomialLaplacian p) := by
    change (∑ j : Fin 3, pderiv j (pderiv j (pderiv i p))) =
      pderiv i (∑ j : Fin 3, pderiv j (pderiv j p))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [partials_commute j i, partials_commute j i]
  rw [hc, show polynomialLaplacian p = 0 from hp.2, map_zero]

private theorem laplacian_coordinate_mul (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (X i * p) = X i * polynomialLaplacian p + 2 * pderiv i p := by
  classical
  change (∑ j : Fin 3, pderiv j (pderiv j (X i * p))) = _
  have hc (j : Fin 3) : pderiv j (pderiv j (X i)) = (0 : MvPolynomial (Fin 3) ℂ) := by
    by_cases h : i = j <;> simp [pderiv_X, Pi.single_apply, h]
  simp only [pderiv_mul, map_add, hc, zero_mul, zero_add]
  change _ = X i * (∑ j : Fin 3, pderiv j (pderiv j p)) + _
  simp only [Finset.mul_sum]
  have he (j : Fin 3) :
      pderiv j (X i) * pderiv j p +
        (pderiv j (X i) * pderiv j p + X i * pderiv j (pderiv j p)) =
      X i * pderiv j (pderiv j p) + if j = i then 2 * pderiv i p else 0 := by
    by_cases h : j = i
    · subst j; simp; ring
    · simp [pderiv_X, Pi.single_apply, h, Ne.symm h]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

noncomputable def harmonicRaise (n : ℕ) (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  X i * p - (2 * (n : ℂ) + 1)⁻¹ •
    (ComplexFractionalInverse.FiniteFischerRaw.radiusQuadratic * pderiv i p)

private theorem harmonicRaise_succ_mem (n : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials (n + 1)) (i : Fin 3) :
    harmonicRaise (n + 1) i p ∈ harmonicPolynomials (n + 2) := by
  open ComplexFractionalInverse.FiniteFischerRaw in
  have hpartial := harmonic_partial_mem n p hp i
  have hr : radiusQuadratic.IsHomogeneous 2 := by
    apply IsHomogeneous.sum
    intro j hj
    exact isHomogeneous_X_pow j 2
  refine ⟨?_, ?_⟩
  · change (X i * p - (2 * ((n + 1 : ℕ) : ℂ) + 1)⁻¹ •
        (radiusQuadratic * pderiv i p)).IsHomogeneous (n + 2)
    apply IsHomogeneous.sub
    · convert (isHomogeneous_X ℂ i).mul hp.1 using 1 <;> omega
    · apply (homogeneousSubmodule (Fin 3) ℂ (n + 2)).smul_mem
      simpa [add_comm] using hr.mul hpartial.1
  · change polynomialLaplacian (harmonicRaise (n + 1) i p) = 0
    have hrad := laplacian_radius_pow hpartial.1 1
    simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero] at hrad
    have hzero : polynomialLaplacian (pderiv i p) = 0 := hpartial.2
    rw [hzero, mul_zero, zero_add] at hrad
    have hc : (2 * ((n + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
      norm_cast
    dsimp only [harmonicRaise]
    rw [map_sub, map_smul, laplacian_coordinate_mul, show polynomialLaplacian p = 0 from hp.2,
      mul_zero, zero_add, hrad]
    simp only [Nat.cast_add, Nat.cast_one, smul_smul, one_mul, mul_one]
    have he : (2 * ((n : ℂ) + 1) + 1)⁻¹ * (2 * (2 * (n : ℂ) + 2 + 1)) = 2 := by
      have hc' : 2 * ((n : ℂ) + 1) + 1 ≠ 0 := by simpa using hc
      field_simp
    rw [he]
    simp [smul_eq_C_mul, map_ofNat]

private theorem compact_radius (k : KPCplxCharacterHaar.ComplexSU2) :
    MvPolynomial.eval (compactSphereCoordinate k) radiusQuadratic = 1 := by
  let m : Matrix (Fin 2) (Fin 2) ℂ := k
  have hu : m * star m = 1 := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have hr := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) hu
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply_eq] at hr
  simp only [Complex.star_def, Complex.mul_conj', Complex.add_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hr
  have hprod : (m 1 0 * star (m 1 1)).re ^ 2 +
      (m 1 0 * star (m 1 1)).im ^ 2 = ‖m 1 0‖ ^ 2 * ‖m 1 1‖ ^ 2 := by
    calc
      _ = Complex.normSq (m 1 0 * star (m 1 1)) := by
        simp only [Complex.normSq_apply, sq]
      _ = _ := by rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_star]
  simp only [radiusQuadratic, Fin.sum_univ_three, map_add, map_pow, MvPolynomial.eval_X,
    compactSphereCoordinate, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  change ((2 * (m 1 0 * star (m 1 1)).re : ℝ) : ℂ)^2 +
    ((2 * (m 1 0 * star (m 1 1)).im : ℝ) : ℂ)^2 +
    ((‖m 1 0‖^2 - ‖m 1 1‖^2 : ℝ) : ℂ)^2 = 1
  norm_cast
  nlinarith [hprod, sq_nonneg (‖m 1 0‖^2 + ‖m 1 1‖^2 - 1)]

theorem conformal_gradient_harmonic_decomposition (s : ℝ) (n : ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials (n + 1))
    (i : Fin 3) (D : PrincipalSeries s)
    (hD : compactRestriction s D = polynomialCompactRestriction
      (pderiv i p - ((((n + 1 : ℕ) : ℂ)) + 1 + 2 * (s : ℂ)) • (X i * p))) :
    ∃ a b : PrincipalSeries s,
      a ∈ harmonicKType s (n + 2) ∧
      b ∈ harmonicKType s n ∧
      D = a + b ∧
      compactRestriction s b =
        (((((n + 1 : ℕ) : ℂ)) - 2 * (s : ℂ)) /
          (2 * (((n + 1 : ℕ) : ℂ)) + 1)) •
          polynomialCompactRestriction (pderiv i p) := by
  classical
  let c : ℂ := ((((n + 1 : ℕ) : ℂ)) - 2 * (s : ℂ)) /
    (2 * (((n + 1 : ℕ) : ℂ)) + 1)
  let α : ℂ := (((n + 1 : ℕ) : ℂ)) + 1 + 2 * (s : ℂ)
  have hpartial := harmonic_partial_mem n p hp i
  have hrange : polynomialCompactRestriction (pderiv i p) ∈
      (compactRestriction s).range := by
    apply (show (harmonicPolynomials n).map polynomialCompactRestriction ≤
      (compactRestriction s).range from
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactHarmonics_extend s n)
    exact Submodule.mem_map.mpr ⟨pderiv i p, hpartial, rfl⟩
  obtain ⟨q, hq⟩ := hrange
  have hc : (2 * ((n + 1 : ℕ) : ℂ) + 1) ≠ 0 := by norm_cast
  have hprofile : compactRestriction s (D - c • q) =
      polynomialCompactRestriction ((-α) • harmonicRaise (n + 1) i p) := by
    rw [map_sub, map_smul, hD, hq]
    ext k
    simp only [polynomialCompactRestriction, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, harmonicRaise, map_sub, map_smul,
      map_mul, eval_X, compact_radius, one_mul]
    dsimp only [c, α]
    have hc' : ((n + 1 : ℕ) : ℂ) * 2 + 1 ≠ 0 := by simpa [mul_comm] using hc
    field_simp [hc']
    <;> ring
  refine ⟨D - c • q, c • q, ?_, ?_, ?_, ?_⟩
  · change compactRestriction s (D - c • q) ∈
      (harmonicPolynomials (n + 2)).map polynomialCompactRestriction
    exact Submodule.mem_map.mpr ⟨(-α) • harmonicRaise (n + 1) i p,
      (harmonicPolynomials (n + 2)).smul_mem (-α) (harmonicRaise_succ_mem n p hp i),
      hprofile.symm⟩
  · change compactRestriction s (c • q) ∈
      (harmonicPolynomials n).map polynomialCompactRestriction
    rw [map_smul, hq]
    exact (Submodule.map polynomialCompactRestriction (harmonicPolynomials n)).smul_mem c
      (Submodule.mem_map.mpr ⟨pderiv i p, hpartial, rfl⟩)
  · exact (sub_add_cancel D (c • q)).symm
  · rw [map_smul, hq]

end DedekindZetaZeroFree.KPCplxLoweringHarmonicDecomposition

end

section

namespace DedekindZetaZeroFree.KPCplxLoweringOrbitDifferentiation

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxHarmonicPropagation.RaisingTopology
open scoped Topology Matrix.Norms.Elementwise

private lemma matrixFunction_coe (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f (g : Matrix (Fin 2) (Fin 2) ℂ) = f g := by
  unfold matrixFunction
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  apply Units.ext
  rfl

private lemma contDiff_upperUnipotent :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ => (upperUnipotent x : Matrix (Fin 2) (Fin 2) ℂ)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ => !![1, x; 0, 1])
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | exact contDiff_const | exact contDiff_id

lemma contDiff_weyl_upperUnipotent :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℂ => (weyl * upperUnipotent x : Matrix (Fin 2) (Fin 2) ℂ)) := by
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x : ℂ => (weyl : Matrix (Fin 2) (Fin 2) ℂ) *
      (upperUnipotent x : Matrix (Fin 2) (Fin 2) ℂ))
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro l _
  exact contDiff_const.mul (contDiff_pi.mp (contDiff_pi.mp contDiff_upperUnipotent l) j)

lemma contDiff_lowerUnipotent :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ => (lowerUnipotent x : Matrix (Fin 2) (Fin 2) ℂ)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ => !![1, 0; x, 1])
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | exact contDiff_const | exact contDiff_id

lemma smoothOrbit_curve (s : ℝ) (f : PrincipalSeries s)
    (q : ℂ → ComplexGL2)
    (hq : ContDiff ℝ (⊤ : ℕ∞) (fun x => (q x : Matrix (Fin 2) (Fin 2) ℂ)))
    (γ : ℝ → ComplexGL2)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => (γ t : Matrix (Fin 2) (Fin 2) ℂ))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => f (q p.2 * γ p.1)) := by
  have hf := ((principalSeries_mem_iff s f).mp f.property).2
  have hm : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ => (q p.2 * γ p.1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ =>
      (q p.2 : Matrix (Fin 2) (Fin 2) ℂ) * (γ p.1 : Matrix (Fin 2) (Fin 2) ℂ))
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    apply ContDiff.sum
    intro l _
    exact (contDiff_pi.mp (contDiff_pi.mp (hq.comp contDiff_snd) i) l).mul
      (contDiff_pi.mp (contDiff_pi.mp (hγ.comp contDiff_fst) l) j)
  have h := hf.comp_contDiff hm (fun p => by
    change (q p.2 * γ p.1 : ComplexGL2).val.det ≠ 0
    exact (Matrix.GeneralLinearGroup.det (q p.2 * γ p.1)).ne_zero)
  simpa only [Function.comp_def, ← Matrix.GeneralLinearGroup.coe_mul, matrixFunction_coe] using h

noncomputable def orbitDerivativeSection (s : ℝ) (γ : ℝ → ComplexGL2)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => (γ t : Matrix (Fin 2) (Fin 2) ℂ)))
    (f : PrincipalSeries s) : PrincipalSeries s :=
  ⟨fun g => deriv (fun t : ℝ => f (g * γ t)) 0, by
    refine ⟨?_, ?_, ?_⟩
    · intro a d b g
      show deriv (fun t : ℝ => f (upperTriangular a d b * g * γ t)) 0 =
        (inductionWeight s a d : ℂ) * deriv (fun t : ℝ => f (g * γ t)) 0
      have hfun : (fun t : ℝ => f (upperTriangular a d b * g * γ t)) =
          (fun t : ℝ => (inductionWeight s a d : ℂ) * f (g * γ t)) := by
        funext t
        rw [mul_assoc]
        exact f.property.1 a d b (g * γ t)
      rw [hfun, deriv_const_mul_field]
    · have hs := smoothOrbit_curve s f (fun x => weyl * upperUnipotent x)
        contDiff_weyl_upperUnipotent γ hγ
      have hd := SmoothQuotient.slice_smooth
        (SmoothQuotient.partialT (fun p : ℝ × ℂ => f ((weyl * upperUnipotent p.2) * γ p.1)))
        (SmoothQuotient.partialT_smooth _ hs) 0
      change ContDiff ℝ (⊤ : ℕ∞)
        (fun x : ℂ => deriv (fun t : ℝ => f ((weyl * upperUnipotent x) * γ t)) 0)
      simpa only [SmoothQuotient.partialT, fderiv_apply_one_eq_deriv] using hd
    · have hs := smoothOrbit_curve s f lowerUnipotent contDiff_lowerUnipotent γ hγ
      have hd := SmoothQuotient.slice_smooth
        (SmoothQuotient.partialT (fun p : ℝ × ℂ => f (lowerUnipotent p.2 * γ p.1)))
        (SmoothQuotient.partialT_smooth _ hs) 0
      change ContDiff ℝ (⊤ : ℕ∞)
        (fun x : ℂ => deriv (fun t : ℝ => f (lowerUnipotent x * γ t)) 0)
      simpa only [SmoothQuotient.partialT, fderiv_apply_one_eq_deriv] using hd⟩

private lemma contDiff_orbit_scalar (s : ℝ) (γ : ℝ → ComplexGL2)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => (γ t : Matrix (Fin 2) (Fin 2) ℂ)))
    (f : PrincipalSeries s) (g : ComplexGL2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => f (g * γ t)) := by
  have hf := ((principalSeries_mem_iff s f).mp f.property).2
  have hm : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => (g * γ t : Matrix (Fin 2) (Fin 2) ℂ)) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (γ t : Matrix (Fin 2) (Fin 2) ℂ))
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    apply ContDiff.sum
    intro l _
    exact contDiff_const.mul (contDiff_pi.mp (contDiff_pi.mp hγ l) j)
  have h := hf.comp_contDiff hm (fun t => by
    change (g * γ t : ComplexGL2).val.det ≠ 0
    exact (Matrix.GeneralLinearGroup.det (g * γ t)).ne_zero)
  simpa only [Function.comp_def, ← Matrix.GeneralLinearGroup.coe_mul, matrixFunction_coe] using h

private lemma orbitDerivativeSection_hasDerivAt (s : ℝ) (γ : ℝ → ComplexGL2)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => (γ t : Matrix (Fin 2) (Fin 2) ℂ)))
    (f : PrincipalSeries s) (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => f (g * γ t)) (orbitDerivativeSection s γ hγ f g) 0 :=
  (contDiff_orbit_scalar s γ hγ f g).differentiable (by simp) 0 |>.hasDerivAt

set_option maxHeartbeats 1500000 in
private theorem orbit_quotient_tendsto (s : ℝ) (γ : ℝ → ComplexGL2)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => (γ t : Matrix (Fin 2) (Fin 2) ℂ)))
    (hzero : γ 0 = 1) (u D : PrincipalSeries s)
    (hd : ∀ g : ComplexGL2, HasDerivAt (fun t : ℝ => u (g * γ t)) (D g) 0) :
    Filter.Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (KPCplxPrincipalSeriesCharts.rightTranslate s (γ t) u - u))
      (𝓝[≠] (0 : ℝ)) (𝓝 D) := by
  let F : ℝ × ℂ → ℂ := fun p => u (weyl * upperUnipotent p.2 * γ p.1)
  let H : ℝ × ℂ → ℂ := fun p => u (lowerUnipotent p.2 * γ p.1)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    smoothOrbit_curve s u (fun x => weyl * upperUnipotent x) contDiff_weyl_upperUnipotent γ hγ
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    smoothOrbit_curve s u lowerUnipotent contDiff_lowerUnipotent γ hγ
  have hPF : (fun x => SmoothQuotient.partialT F (0, x)) = openCoordinate D := by
    funext x
    exact (SmoothQuotient.partialT_deriv F hF 0 x).unique (hd (weyl * upperUnipotent x))
  have hPH : (fun x => SmoothQuotient.partialT H (0, x)) = infinityCoordinate D := by
    funext x
    exact (SmoothQuotient.partialT_deriv H hH 0 x).unique (hd (lowerUnipotent x))
  have hzero' : ∀ x, F (0, x) = openCoordinate u x ∧ H (0, x) = infinityCoordinate u x := by
    intro x
    simp [F, H, hzero, openCoordinate, infinityCoordinate]
  have ht : WithSeminorms (chartSeminorm s) := ⟨rfl⟩
  rw [ht.tendsto_nhds]
  intro n ε hε
  have hS : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
  have hf := SmoothQuotient.sup_jet_error_tendsto F hF n _ hS hne
  have hh := SmoothQuotient.sup_jet_error_tendsto H hH n _ hS hne
  simp only [show ∀ x, SmoothQuotient.partialT F (0, x) = openCoordinate D x
    from fun x => congrFun hPF x] at hf
  simp only [show ∀ x, SmoothQuotient.partialT H (0, x) = infinityCoordinate D x
    from fun x => congrFun hPH x] at hh
  have heF (t : ℝ) :
      openCoordinate ((t : ℂ)⁻¹ • (KPCplxPrincipalSeriesCharts.rightTranslate s (γ t) u - u) - D) =
      fun x => t⁻¹ • (F (t, x) - F (0, x)) - openCoordinate D x := by
    funext x
    simp only [openCoordinate, Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply,
      Pi.smul_apply]
    rw [(hzero' x).1]
    simp [F, KPCplxPrincipalSeriesCharts.rightTranslate, openCoordinate, Complex.real_smul, Complex.ofReal_inv]
  have heH (t : ℝ) :
      infinityCoordinate ((t : ℂ)⁻¹ • (KPCplxPrincipalSeriesCharts.rightTranslate s (γ t) u - u) - D) =
      fun x => t⁻¹ • (H (t, x) - H (0, x)) - infinityCoordinate D x := by
    funext x
    simp only [infinityCoordinate, Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply,
      Pi.smul_apply]
    rw [(hzero' x).2]
    simp [H, KPCplxPrincipalSeriesCharts.rightTranslate, infinityCoordinate, Complex.real_smul, Complex.ofReal_inv]
  have hlim : Filter.Tendsto (fun t : ℝ => chartSeminorm s n
      ((t : ℂ)⁻¹ • (KPCplxPrincipalSeriesCharts.rightTranslate s (γ t) u - u) - D))
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    change Filter.Tendsto (fun t => max (sSup ((fun x => ‖iteratedFDeriv ℝ n (openCoordinate _) x‖)
      '' Metric.closedBall (0 : ℂ) 1)) (sSup ((fun x => ‖iteratedFDeriv ℝ n (infinityCoordinate _) x‖)
      '' Metric.closedBall (0 : ℂ) 1))) _ _
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, heF, heH]
    convert hf.max hh using 1 <;> simp
  exact (tendsto_order.mp hlim).2 ε hε

theorem smooth_matrix_orbit_derivative (s : ℝ) (γ : ℝ → ComplexGL2)
    (hγ : ContDiff ℝ (⊤ : ℕ∞)
      (fun t => (γ t : Matrix (Fin 2) (Fin 2) ℂ)))
    (hzero : γ 0 = 1) (f : PrincipalSeries s) :
    ∃ D : PrincipalSeries s,
      Filter.Tendsto
        (fun t : ℝ => (t : ℂ)⁻¹ • (KPCplxPrincipalSeriesCharts.rightTranslate s (γ t) f - f))
        (𝓝[≠] (0 : ℝ)) (𝓝 D) ∧
      ∀ g : ComplexGL2,
        HasDerivAt (fun t : ℝ => f (g * γ t)) (D g) 0 := by
  refine ⟨orbitDerivativeSection s γ hγ f, ?_, ?_⟩
  · exact orbit_quotient_tendsto s γ hγ hzero f (orbitDerivativeSection s γ hγ f)
      (orbitDerivativeSection_hasDerivAt s γ hγ f)
  · exact orbitDerivativeSection_hasDerivAt s γ hγ f

end DedekindZetaZeroFree.KPCplxLoweringOrbitDifferentiation

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicPropagation

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped Topology

theorem lowering_harmonic_disjoint (s : ℝ) (m n : ℕ) (hmn : m ≠ n) :
    Disjoint (harmonicKType s m) (harmonicKType s n) := by
  have hm := harmonicKType_multiplicity_one s m
  have hn := harmonicKType_multiplicity_one s n
  have hi : IsKInvariant s (harmonicKType s m ⊓ harmonicKType s n) :=
    fun k f hf => ⟨hm.1 k f hf.1, hn.1 k f hf.2⟩
  apply disjoint_iff.mpr
  rcases hm.2.2.1 _ inf_le_left hi with hbot | heq
  · exact hbot
  · have hle : harmonicKType s m ≤ harmonicKType s n := by
      rw [← heq]
      exact inf_le_right
    rcases hn.2.2.1 _ hle hm.1 with hbot | heq'
    · have hd : Module.finrank ℂ (harmonicKType s m) = 0 := by rw [hbot]; simp
      rw [hm.2.1] at hd
      omega
    · have hd : 2 * m + 1 = 2 * n + 1 := by
        rw [← hm.2.1, heq', hn.2.1]
      omega

private theorem lowering_pi_sub (s : ℝ) (g : ComplexPGL2)
    (f h : PrincipalSeries s) : KPCplxPrincipalSeriesCharts.pi s g (f - h) = KPCplxPrincipalSeriesCharts.pi s g f - KPCplxPrincipalSeriesCharts.pi s g h := by
  induction g using Quotient.inductionOn with
  | h g =>
    change KPCplxPrincipalSeriesCharts.rightTranslate s g (f - h) = KPCplxPrincipalSeriesCharts.rightTranslate s g f - KPCplxPrincipalSeriesCharts.rightTranslate s g h
    rfl

private theorem lowering_sum_projection (s : ℝ) (A B W : Submodule ℂ (PrincipalSeries s))
    (hd : Disjoint A B) (hW : W ≤ A ⊔ B) :
    ∃ P : W →ₗ[ℂ] B, ∀ w : W, (w : PrincipalSeries s) - P w ∈ A := by
  classical
  have hex (w : W) : ∃ b : B, (w : PrincipalSeries s) - b ∈ A := by
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp (hW w.property)
    refine ⟨⟨b, hb⟩, ?_⟩
    rw [← he]
    simpa using ha
  let p (w : W) : B := (hex w).choose
  have hp (w : W) : (w : PrincipalSeries s) - p w ∈ A := (hex w).choose_spec
  have huniq (w : W) (b : B) (hb : (w : PrincipalSeries s) - b ∈ A) : p w = b := by
    apply Subtype.ext
    have hA : (p w : PrincipalSeries s) - b ∈ A := by
      simpa only [sub_sub_sub_cancel_left] using A.sub_mem hb (hp w)
    have hB := B.sub_mem (p w).property b.property
    have hm : (p w : PrincipalSeries s) - b ∈ A ⊓ B := ⟨hA, hB⟩
    rw [disjoint_iff.mp hd] at hm
    have hz : (p w : PrincipalSeries s) - b = 0 := by simpa using hm
    exact sub_eq_zero.mp hz
  refine ⟨{ toFun := p, map_add' := ?_, map_smul' := ?_ }, hp⟩
  · intro x y
    apply huniq
    change (x : PrincipalSeries s) + y - ((p x : PrincipalSeries s) + p y) ∈ A
    simpa only [add_sub_add_comm] using A.add_mem (hp x) (hp y)
  · intro c x
    apply huniq
    change c • (x : PrincipalSeries s) - c • (p x : PrincipalSeries s) ∈ A
    simpa only [smul_sub] using A.smul_mem c (hp x)

set_option backward.isDefEq.respectTransparency false in

theorem lowering_two_harmonic_components_mem (s : ℝ) (m n : ℕ) (hmn : m ≠ n)
    (U : Submodule ℂ (PrincipalSeries s)) (hU : IsKInvariant s U)
    (a b : PrincipalSeries s) (ha : a ∈ harmonicKType s m)
    (hb : b ∈ harmonicKType s n) (hab : a + b ∈ U) : b ∈ U := by
  classical
  let A := harmonicKType s m
  let B := harmonicKType s n
  have hA := harmonicKType_multiplicity_one s m
  have hB := harmonicKType_multiplicity_one s n
  have hd : Disjoint A B := lowering_harmonic_disjoint s m n hmn
  have hUA : IsKInvariant s (U ⊓ A) := fun k f hf => ⟨hU k f hf.1, hA.1 k f hf.2⟩
  rcases hA.2.2.1 (U ⊓ A) inf_le_right hUA with hzero | hfull
  · by_cases hbzero : b = 0
    · simpa [hbzero] using U.zero_mem
    let W := U ⊓ (A ⊔ B)
    obtain ⟨P, hP⟩ := lowering_sum_projection s A B W hd inf_le_right
    have huniq (w : W) (v : B) (hv : (w : PrincipalSeries s) - v ∈ A) : P w = v := by
      apply Subtype.ext
      have hhA : (P w : PrincipalSeries s) - v ∈ A := by
        simpa only [sub_sub_sub_cancel_left] using A.sub_mem hv (hP w)
      have hm : (P w : PrincipalSeries s) - v ∈ A ⊓ B :=
        ⟨hhA, B.sub_mem (P w).property v.property⟩
      rw [disjoint_iff.mp hd] at hm
      have he : (P w : PrincipalSeries s) - v = 0 := by simpa using hm
      exact sub_eq_zero.mp he
    have hWinv : IsKInvariant s W := by
      intro k f hf
      refine ⟨hU k f hf.1, ?_⟩
      obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hf.2
      rw [← he]
      have hepi : KPCplxPrincipalSeriesCharts.pi s k (a + b) = KPCplxPrincipalSeriesCharts.pi s k a + KPCplxPrincipalSeriesCharts.pi s k b := by
        induction (k : ComplexPGL2) using Quotient.inductionOn with
        | h g =>
          change KPCplxPrincipalSeriesCharts.rightTranslate s g (a + b) = KPCplxPrincipalSeriesCharts.rightTranslate s g a + KPCplxPrincipalSeriesCharts.rightTranslate s g b
          rfl
      rw [hepi]
      exact (A ⊔ B).add_mem (Submodule.mem_sup_left (hA.1 k a ha))
        (Submodule.mem_sup_right (hB.1 k b hb))
    have hequiv (k : compactSubgroup) (w : W) :
        P ⟨KPCplxPrincipalSeriesCharts.pi s k w, hWinv k w w.property⟩ =
          ⟨KPCplxPrincipalSeriesCharts.pi s k (P w), hB.1 k (P w) (P w).property⟩ := by
      apply huniq
      change KPCplxPrincipalSeriesCharts.pi s k w - KPCplxPrincipalSeriesCharts.pi s k (P w) ∈ A
      rw [← lowering_pi_sub]
      exact hA.1 k _ (hP w)
    let L : W →ₗ[ℂ] PrincipalSeries s := B.subtype.comp P
    have hLin : Function.Injective L := by
      intro x y hxy
      have hpEq : P x = P y := Subtype.ext hxy
      have hhA : (x : PrincipalSeries s) - y ∈ A := by
        have hh := A.sub_mem (hP x) (hP y)
        rw [hpEq] at hh
        simpa only [sub_sub_sub_cancel_right] using hh
      have hhUA : (x : PrincipalSeries s) - y ∈ U ⊓ A :=
        ⟨U.sub_mem x.property.1 y.property.1, hhA⟩
      rw [hzero] at hhUA
      have he : (x : PrincipalSeries s) - y = 0 := by simpa using hhUA
      exact Subtype.ext (sub_eq_zero.mp he)
    have hRinv : IsKInvariant s L.range := by
      intro k f hf
      obtain ⟨w, rfl⟩ := hf
      refine ⟨⟨KPCplxPrincipalSeriesCharts.pi s k w, hWinv k w w.property⟩, ?_⟩
      exact congrArg (fun v : B => (v : PrincipalSeries s)) (hequiv k w)
    have hRle : L.range ≤ B := by
      rintro f ⟨w, rfl⟩
      exact (P w).property
    have hw : a + b ∈ W := ⟨hab, Submodule.mem_sup.mpr ⟨a, ha, b, hb, rfl⟩⟩
    have hPb : P ⟨a + b, hw⟩ = ⟨b, hb⟩ := by
      apply huniq
      simpa using ha
    have hRne : L.range ≠ ⊥ := by
      intro hbot
      have hbR : b ∈ L.range := ⟨⟨a + b, hw⟩,
        congrArg (fun v : B => (v : PrincipalSeries s)) hPb⟩
      rw [hbot] at hbR
      exact hbzero (by simpa using hbR)
    have hReq : L.range = B := (hB.2.2.1 L.range hRle hRinv).resolve_left hRne
    have hWE : KEquivalent s W B := by
      let e : W ≃ₗ[ℂ] B := (LinearEquiv.ofInjective L hLin).trans
        (LinearEquiv.ofEq _ _ hReq)
      refine ⟨e, ?_⟩
      intro k u v huv
      have hv : v = ⟨KPCplxPrincipalSeriesCharts.pi s k u, hWinv k u u.property⟩ := Subtype.ext huv
      subst v
      exact congrArg (fun v : B => (v : PrincipalSeries s)) (hequiv k u)
    have hWeq : W = B := hB.2.2.2 W hWinv hWE
    have hbW : b ∈ W := by rw [hWeq]; exact hb
    exact hbW.1
  · have haU : a ∈ U := by
      have : a ∈ U ⊓ A := by rw [hfull]; exact ha
      exact this.1
    simpa only [add_sub_cancel_left] using U.sub_mem hab haU

open MvPolynomial
open scoped BigOperators

private theorem partials_commute_lowering (i j : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  ext d
  simp only [coeff_pderiv]
  by_cases hij : i = j
  · subst j; rfl
  · simp [Finsupp.single_apply, hij, Ne.symm hij, add_comm, add_left_comm, add_assoc,
      mul_comm, mul_left_comm]

private theorem partial_mem_lowering (n : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials (n + 1)) (i : Fin 3) :
    pderiv i p ∈ harmonicPolynomials n := by
  refine ⟨by simpa using hp.1.pderiv (i := i), ?_⟩
  change polynomialLaplacian (pderiv i p) = 0
  have hc : polynomialLaplacian (pderiv i p) = pderiv i (polynomialLaplacian p) := by
    change (∑ j : Fin 3, pderiv j (pderiv j (pderiv i p))) =
      pderiv i (∑ j : Fin 3, pderiv j (pderiv j p))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [partials_commute_lowering j i, partials_commute_lowering j i]
  rw [hc, show polynomialLaplacian p = 0 from hp.2, map_zero]

 theorem compact_polynomial_ne_zero_lowering (n : ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (hp : p.IsHomogeneous n) (hne : p ≠ 0) :
    polynomialCompactRestriction p ≠ 0 := by
  intro h
  apply hne
  apply ComplexFractionalInverse.homogeneous_sphere_eq_zero hp
  intro x
  obtain ⟨k, rfl⟩ := ComplexFractionalInverse.hopf_surjective x
  have hk := congrFun h k
  change MvPolynomial.eval (compactSphereCoordinate k) p = 0 at hk
  convert hk using 1
  unfold ComplexFractionalInverse.polynomialSphere ComplexFractionalInverse.hopf
    ComplexFractionalInverse.hopfVector
  congr 2
  funext i
  fin_cases i <;> simp [compactSphereCoordinate, ← Complex.ofReal_pow]

theorem nonzero_adjacent_lowering_of_component (s : ℝ) (n : ℕ)
    (hcoeff : ((((n + 1 : ℕ) : ℂ) - 2 * (s : ℂ)) /
      (2 * ((n + 1 : ℕ) : ℂ) + 1)) ≠ 0)
    (U : Submodule ℂ (PrincipalSeries s))
    (hn : harmonicKType s (n + 1) ≤ U)
    (hcomponent : ∀ (f : PrincipalSeries s) (p : MvPolynomial (Fin 3) ℂ),
      f ∈ U → p ∈ harmonicPolynomials (n + 1) →
      compactRestriction s f = polynomialCompactRestriction p → ∀ i : Fin 3,
      ∃ v : PrincipalSeries s, v ∈ U ∧ compactRestriction s v =
        ((((n + 1 : ℕ) : ℂ) - 2 * (s : ℂ)) /
          (2 * ((n + 1 : ℕ) : ℂ) + 1)) • polynomialCompactRestriction (pderiv i p)) :
    ∃ v : PrincipalSeries s, v ∈ U ∧ v ∈ harmonicKType s n ∧ v ≠ 0 := by
  have hdim : 0 < Module.finrank ℂ (harmonicKType s (n + 1)) := by
    rw [(harmonicKType_multiplicity_one s (n + 1)).2.1]
    omega
  haveI : Nontrivial (harmonicKType s (n + 1)) :=
    Module.nontrivial_of_finrank_pos hdim
  obtain ⟨f, hf⟩ := exists_ne (0 : harmonicKType s (n + 1))
  have hfne : (f : PrincipalSeries s) ≠ 0 := by
    intro h
    apply hf
    exact Subtype.ext h
  obtain ⟨p, hp, he⟩ := f.property
  have hpne : p ≠ 0 := by
    intro h
    subst p
    rw [map_zero] at he
    apply hfne
    apply compactRestriction_injective s
    simpa using he.symm
  have hpartial : ∃ i : Fin 3, pderiv i p ≠ 0 := by
    by_contra h
    push Not at h
    have he := hp.1.sum_X_mul_pderiv
    simp only [h, mul_zero, Finset.sum_const_zero] at he
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have he' : (n + 1 : ℂ) • p = 0 := by
      simpa only [← Nat.cast_add_one (R := ℂ), Nat.cast_smul_eq_nsmul] using he.symm
    exact hpne ((smul_eq_zero.mp he').resolve_left hn)
  obtain ⟨i, hi⟩ := hpartial
  obtain ⟨v, hvU, hv⟩ := hcomponent f p (hn f.property) hp he.symm i
  have hpi := partial_mem_lowering n p hp i
  refine ⟨v, hvU, ?_, ?_⟩
  · change compactRestriction s v ∈ (harmonicPolynomials n).map polynomialCompactRestriction
    rw [hv]
    exact Submodule.smul_mem _ _ ⟨pderiv i p, hpi, rfl⟩
  · intro hzero
    rw [hzero, map_zero] at hv
    have hcompact : polynomialCompactRestriction (pderiv i p) ≠ 0 :=
      compact_polynomial_ne_zero_lowering n _ hpi.1 hi
    exact hcompact ((smul_eq_zero.mp hv.symm).resolve_left hcoeff)

theorem nonzero_adjacent_lowering (s : ℝ) (n : ℕ)
    (hcoeff : ((((n + 1 : ℕ) : ℂ) - 2 * (s : ℂ)) /
      (2 * ((n + 1 : ℕ) : ℂ) + 1)) ≠ 0)
    (U : Submodule ℂ (PrincipalSeries s))
    (hclosed : IsClosed (U : Set (PrincipalSeries s)))
    (hinv : ∀ (g : ComplexPGL2) (f : PrincipalSeries s), f ∈ U → KPCplxPrincipalSeriesCharts.pi s g f ∈ U)
    (hn : harmonicKType s (n + 1) ≤ U) :
    ∃ v : PrincipalSeries s, v ∈ U ∧ v ∈ harmonicKType s n ∧ v ≠ 0 := by
  apply nonzero_adjacent_lowering_of_component s n hcoeff U hn
  intro f p hf hp he i
  obtain ⟨γ, hγ, hzero, hboost⟩ :=
    KPCplxLoweringCoordinateBoost.exists_coordinate_boost i
  obtain ⟨D, hlimit, hderiv⟩ :=
    KPCplxLoweringOrbitDifferentiation.smooth_matrix_orbit_derivative s γ hγ hzero f
  have hDU : D ∈ U := hclosed.mem_of_tendsto hlimit
    (Filter.Eventually.of_forall (fun t => U.smul_mem _
      (U.sub_mem (by
        simpa only [pi_mk] using hinv (Matrix.ProjGenLinGroup.mk (γ t)) f hf) hf)))
  have hprofile : compactRestriction s D = polynomialCompactRestriction
      (pderiv i p - ((((n + 1 : ℕ) : ℂ)) + 1 + 2 * (s : ℂ)) • (X i * p)) := by
    ext k
    exact (hderiv (complexSU2Embedding k)).unique (hboost s (n + 1) p f hp.1 he k)
  obtain ⟨a, b, ha, hb, hD, hbprofile⟩ :=
    KPCplxLoweringHarmonicDecomposition.conformal_gradient_harmonic_decomposition
      s n p hp i D hprofile
  have hbU : b ∈ U := lowering_two_harmonic_components_mem s (n + 2) n
    (by omega) U (fun k v hv => hinv k v hv) a b ha hb (by rwa [← hD])
  exact ⟨b, hbU, hbprofile⟩

end DedekindZetaZeroFree.KPCplxHarmonicPropagation

end

section

namespace DedekindZetaZeroFree.KPCplxActualImageProof

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped Topology

open KPCplxIntertwinerEigenvalues MvPolynomial
open scoped BigOperators

theorem exceptional_boost_coefficients_ne_zero (s : ℝ)
    (hs : s = KPCplxPrincipalSeriesCharts.positiveParameter ∨
      s = KPCplxPrincipalSeriesCharts.negativeParameter) (n : ℕ) :
    ((n : ℂ) + 1 + 2 * (s : ℂ)) ≠ 0 ∧
      (((n + 1 : ℕ) : ℂ) - 2 * (s : ℂ)) / (2 * ((n + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr : (n : ℝ) + 1 + 2 * s ≠ 0 ∧ (n : ℝ) + 1 - 2 * s ≠ 0 := by
    rcases hs with rfl | rfl <;>
      dsimp only [KPCplxPrincipalSeriesCharts.positiveParameter,
        KPCplxPrincipalSeriesCharts.negativeParameter] <;>
      constructor <;> linarith
  constructor
  · exact_mod_cast hr.1
  · apply div_ne_zero
    · exact_mod_cast hr.2
    · norm_cast

theorem harmonic_propagation_of_adjacent (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s))
    (hraise : ∀ n : ℕ, harmonicKType s n ≤ U → harmonicKType s (n + 1) ≤ U)
    (hlower : ∀ n : ℕ, harmonicKType s (n + 1) ≤ U → harmonicKType s n ≤ U)
    (ℓ : ℕ) (hℓ : harmonicKType s ℓ ≤ U) :
    ∀ m : ℕ, harmonicKType s m ≤ U := by
  have hdown : ∀ n : ℕ, harmonicKType s n ≤ U → harmonicKType s 0 ≤ U := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun hn => ih (hlower n hn)
  have hzero := hdown ℓ hℓ
  intro m
  induction m with
  | zero => exact hzero
  | succ n ih => exact hraise n ih

theorem exceptional_harmonic_propagation (s : ℝ)
    (hs : s = positiveParameter ∨ s = negativeParameter)
    (U : Submodule ℂ (PrincipalSeries s))
    (hclosed : IsClosed (U : Set (PrincipalSeries s)))
    (hinv : ∀ (g : ComplexPGL2) (f : PrincipalSeries s), f ∈ U → KPCplxPrincipalSeriesCharts.pi s g f ∈ U)
    (ℓ : ℕ) (hℓ : harmonicKType s ℓ ≤ U) :
    ∀ m : ℕ, harmonicKType s m ≤ U := by
  have hK : IsKInvariant s U := fun k f hf => hinv k f hf
  have hraise : ∀ n : ℕ, harmonicKType s n ≤ U → harmonicKType s (n + 1) ≤ U := by
    intro n hn
    obtain ⟨v, hvU, hvtype, hv⟩ :=
      KPCplxHarmonicPropagation.nonzero_adjacent_raising s n
        (exceptional_boost_coefficients_ne_zero s hs n).1 U hclosed hinv hn
    exact KPCplxHarmonicPropagation.harmonic_le_of_nonzero_vector
      s U hK (n + 1) v hvU hvtype hv
  have hlower : ∀ n : ℕ, harmonicKType s (n + 1) ≤ U → harmonicKType s n ≤ U := by
    intro n hn
    obtain ⟨v, hvU, hvtype, hv⟩ :=
      KPCplxHarmonicPropagation.nonzero_adjacent_lowering s n
        (exceptional_boost_coefficients_ne_zero s hs n).2 U hclosed hinv hn
    exact KPCplxHarmonicPropagation.harmonic_le_of_nonzero_vector
      s U hK n v hvU hvtype hv
  exact harmonic_propagation_of_adjacent s U hraise hlower ℓ hℓ

end DedekindZetaZeroFree.KPCplxActualImageProof

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicPropagation

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped Topology

theorem orbit_limit_eq_of_pointwise_derivative (s : ℝ)
    (γ : ℝ → ComplexPGL2) (hγ : γ 0 = 1) (f D v : PrincipalSeries s)
    (hlimit : Filter.Tendsto
      (fun t : ℝ => (t : ℂ)⁻¹ • (KPCplxPrincipalSeriesCharts.pi s (γ t) f - f))
      (𝓝[≠] (0 : ℝ)) (𝓝 D))
    (hv : ∀ g : ComplexGL2,
      HasDerivAt (fun t : ℝ => KPCplxPrincipalSeriesCharts.pi s (γ t) f g) (v g) 0) : D = v := by
  apply Subtype.ext
  funext g
  have hD := (KPCplxHarmonicExtraction.principalSeries_evaluation_continuous s g
    |>.tendsto D).comp hlimit
  have hscalar := (hv g).tendsto_slope_zero
  simp only [zero_add] at hscalar
  have heq : (fun t : ℝ => (t : ℂ)⁻¹ * (KPCplxPrincipalSeriesCharts.pi s (γ t) f g - f g)) =
      (fun t : ℝ => t⁻¹ • (KPCplxPrincipalSeriesCharts.pi s (γ t) f g - KPCplxPrincipalSeriesCharts.pi s (γ 0) f g)) := by
    funext t
    rw [hγ, pi_one]
    simp only [Complex.real_smul, Complex.ofReal_inv]
  change Filter.Tendsto
    (fun t : ℝ => (t : ℂ)⁻¹ * (KPCplxPrincipalSeriesCharts.pi s (γ t) f g - f g))
    (𝓝[≠] (0 : ℝ)) (𝓝 (D g)) at hD
  rw [heq] at hD
  exact tendsto_nhds_unique hD hscalar

open MvPolynomial
open scoped BigOperators

end DedekindZetaZeroFree.KPCplxHarmonicPropagation

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.OrdinarySectionCoinvariants
section






noncomputable section

set_option maxHeartbeats 2000000

set_option maxRecDepth 4096

set_option synthInstance.maxHeartbeats 2000000

namespace DedekindZetaZeroFree.KPKirillovSectionOrdinaryVanishing

open scoped NumberField TensorProduct

open NumberField IsDedekindDomain

open KPKirillovGenuineSectionCharts

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (RingOfIntegers F))
  (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
  (ψ : Multiplicative (K F w) →* ℂˣ)

noncomputable instance sectionAddCommGroup
    (E : Type*) [AddCommGroup E] [Module ℂ E] :
    AddCommGroup (Sections F ζ hζ w m ψ E) := by
  letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  letI : AddCommGroup (EqSections (H F ζ hζ w)
      (coefficientRepresentation F ζ hζ w ψ E) 1) := Submodule.addCommGroup _
  letI : AddCommGroup (SmoothInd (H F ζ hζ w)
      (coefficientRepresentation F ζ hζ w ψ E) 1) := Submodule.addCommGroup _
  exact Submodule.addCommGroup (CompactSmoothInd (H F ζ hζ w)
    (coefficientRepresentation F ζ hζ w ψ E) 1)

end DedekindZetaZeroFree.KPKirillovSectionOrdinaryVanishing

end

section

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 2000000

namespace DedekindZetaZeroFree.KPKirillovSectionOrdinaryVanishing

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain
open KPKirillovGenuineSectionCharts

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (RingOfIntegers F))
  (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
  (ψ : Multiplicative (K F w) →* ℂˣ)

def ordinaryRootAction (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Representation ℂ (Multiplicative (K F w)) (Sections F ζ hζ w m ψ E) where
  toFun b := rightAction F ζ hζ w m hm ψ E (n F ζ hζ w b.toAdd)
  map_one' := by
    have hn : n F ζ hζ w 0 = 1 := by
      apply Subtype.ext
      exact (KPLocalSmoothRepresentation.upperRoot F ζ hζ w).map_one
    simpa only [toAdd_one, hn] using
      (rightAction F ζ hζ w m hm ψ E).map_one
  map_mul' := by
    intro a b
    have hn : n F ζ hζ w (a.toAdd + b.toAdd) =
        n F ζ hζ w a.toAdd * n F ζ hζ w b.toAdd := by
      apply Subtype.ext
      exact (KPLocalSmoothRepresentation.upperRoot F ζ hζ w).map_mul a b
    simpa only [toAdd_mul, hn] using
      (rightAction F ζ hζ w m hm ψ E).map_mul
        (n F ζ hζ w a.toAdd) (n F ζ hζ w b.toAdd)

@[simp] theorem ordinaryRootAction_apply
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (b : K F w) (f : Sections F ζ hζ w m ψ E) :
    ordinaryRootAction F ζ hζ w m hm ψ E (Multiplicative.ofAdd b) f =
      rightAction F ζ hζ w m hm ψ E (n F ζ hζ w b) f := rfl

def ordinaryTensorRootAction (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Representation ℂ (Multiplicative (K F w))
      (Sections F ζ hζ w m ψ ℂ ⊗[ℂ] E) where
  toFun b := TensorProduct.map
    (ordinaryRootAction F ζ hζ w m hm ψ ℂ b) LinearMap.id
  map_one' := by
    apply TensorProduct.ext
    ext f v
    change TensorProduct.map _ _ (f ⊗ₜ[ℂ] v) = f ⊗ₜ[ℂ] v
    simp
  map_mul' := by
    intro a b
    apply TensorProduct.ext
    ext f v
    change TensorProduct.map _ _ (f ⊗ₜ[ℂ] v) =
      TensorProduct.map _ _ (TensorProduct.map _ _ (f ⊗ₜ[ℂ] v))
    simp [Module.End.mul_apply]

def ordinaryRelationSpan (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Submodule ℂ (Sections F ζ hζ w m ψ E) :=
  Submodule.span ℂ (Set.range fun bf : K F w × Sections F ζ hζ w m ψ E =>
    rightAction F ζ hζ w m hm ψ E (n F ζ hζ w bf.1) bf.2 - bf.2)

private theorem root_preserves_patch {E : Type*} [AddCommGroup E] [Module ℂ E]
 (c : LocalChart F ζ hζ w m) (b : K F w)
 (f : PatchSections F ζ hζ w m ψ c E) :
 rightAction F ζ hζ w m hm ψ E (n F ζ hζ w b) f.val ∈
 PatchSections F ζ hζ w m ψ c E := by
 intro p hp
 rw [rightAction_apply]
 apply f.property
 simpa only [map_mul, show slope F ζ hζ w (n F ζ hζ w b) = 1 from
   MonoidHom.mem_ker.mp (n_mem_H F ζ hζ w b), mul_one] using hp
private theorem chart_sub {E : Type*} [AddCommGroup E] [Module ℂ E]
 (c : LocalChart F ζ hζ w m) (f g : Sections F ζ hζ w m ψ E)
 (t : c.ball.domain) :
 chartValue F ζ hζ w m ψ c (f-g) t =
 chartValue F ζ hζ w m ψ c f t - chartValue F ζ hζ w m ψ c g t := rfl
include hm in
private theorem patch_sub_eq (hψ : IsLocallyConstant ψ)
 {E : Type*} [AddCommGroup E] [Module ℂ E]
 (c : LocalChart F ζ hζ w m) (f g : PatchSections F ζ hζ w m ψ c E)
 (h : ∀ t, chartValue F ζ hζ w m ψ c f.val t = chartValue F ζ hζ w m ψ c g.val t) : f=g := by
 apply (patchEquiv F ζ hζ w m hm ψ hψ c E).injective
 apply Subtype.ext
 funext t
 simpa only [patchEquiv_value] using h t
private theorem lc_factor (hψ : IsLocallyConstant ψ)
 (c : LocalChart F ζ hζ w m) (b : K F w) :
 IsLocallyConstant (fun t : c.ball.domain =>
 ((ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ) - 1)⁻¹) := by
 have hc : Continuous (fun t : c.ball.domain =>
   Multiplicative.ofAdd ((t.val : K F w) * b)) := by fun_prop
 exact (hψ.comp_continuous hc).comp (fun x : ℂˣ => ((x : ℂ)-1)⁻¹)
private theorem residual_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
 (a : ℂ) (v : E) (h : a = 1 → v = 0) : v - (a-1) • ((a-1)⁻¹ • v) = 0 := by
 by_cases ha : a = 1
 · simp [ha, h ha]
 · rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr ha), one_smul, sub_self]
include hm in
private theorem patch_mem_aux (hψ : IsLocallyConstant ψ)
 {E : Type*} [AddCommGroup E] [Module ℂ E]
 (c : LocalChart F ζ hζ w m) (s : Finset (K F w))
 (f : PatchSections F ζ hζ w m ψ c E)
 (hf : ∀ t : c.ball.domain, (∀ b ∈ s,
   (ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ) = 1) →
   chartValue F ζ hζ w m ψ c f.val t = 0) :
 f.val ∈ ordinaryRelationSpan F ζ hζ w m hm ψ E := by
 classical
 letI : CompactSpace c.ball.domain := isCompact_iff_compactSpace.mp c.ball.compact_domain
 induction s using Finset.induction_on generalizing f with
 | empty =>
   have he : f = 0 := patch_sub_eq F ζ hζ w m hm ψ hψ c f 0 (by
     intro t
     exact hf t (by simp))
   simpa only [he, Submodule.coe_zero] using
     (ordinaryRelationSpan F ζ hζ w m hm ψ E).zero_mem
 | @insert b s hb ih =>
   let fv := patchEquiv F ζ hζ w m hm ψ hψ c E f
   let gv : CompactFunctions c.ball.domain E :=
     ⟨fun t => ((ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ)-1)⁻¹ • fv.val t,
       ⟨(lc_factor F ζ hζ w m ψ hψ c b).comp₂ fv.property.1 (fun a v => a • v),
        HasCompactSupport.of_compactSpace _⟩⟩
   let g := (patchEquiv F ζ hζ w m hm ψ hψ c E).symm gv
   let d : PatchSections F ζ hζ w m ψ c E :=
     ⟨rightAction F ζ hζ w m hm ψ E (n F ζ hζ w b) g.val - g.val,
       (PatchSections F ζ hζ w m ψ c E).sub_mem
         (root_preserves_patch F ζ hζ w m hm ψ c b g) g.property⟩
   have hd : d.val ∈ ordinaryRelationSpan F ζ hζ w m hm ψ E :=
     Submodule.subset_span ⟨(b, g.val), rfl⟩
   have hg (t : c.ball.domain) : chartValue F ζ hζ w m ψ c g.val t =
       ((ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ)-1)⁻¹ •
         chartValue F ζ hζ w m ψ c f.val t := by
     rw [← patchEquiv_value F ζ hζ w m hm ψ hψ c g t]
     change (patchEquiv F ζ hζ w m hm ψ hψ c E
       ((patchEquiv F ζ hζ w m hm ψ hψ c E).symm gv)).val t = _
     rw [LinearEquiv.apply_symm_apply]
     exact congrArg (fun x => ((ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ)-1)⁻¹ • x)
       (patchEquiv_value F ζ hζ w m hm ψ hψ c f t)
   have hdt (t : c.ball.domain) : chartValue F ζ hζ w m ψ c d.val t =
     ((ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ)-1) •
       (((ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ)-1)⁻¹ •
       chartValue F ζ hζ w m ψ c f.val t) := by
     change chartValue F ζ hζ w m ψ c
       (rightAction F ζ hζ w m hm ψ E (n F ζ hζ w b) g.val - g.val) t = _
     rw [chart_sub, chartValue_right_root]
     rw [show (ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ) •
       chartValue F ζ hζ w m ψ c g.val t - chartValue F ζ hζ w m ψ c g.val t =
       ((ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ)-1) •
       chartValue F ζ hζ w m ψ c g.val t by rw [sub_smul, one_smul], hg]
   have hr : (f-d).val ∈ ordinaryRelationSpan F ζ hζ w m hm ψ E := by
     apply ih
     intro t ht
     change chartValue F ζ hζ w m ψ c (f.val-d.val) t = 0
     rw [chart_sub, hdt]
     apply residual_zero
     intro ha
     apply hf t
     intro a ha'
     rcases Finset.mem_insert.mp ha' with rfl | ha'
     · exact ha
     · exact ht a ha'
   simpa only [Submodule.coe_sub, sub_add_cancel] using
     (ordinaryRelationSpan F ζ hζ w m hm ψ E).add_mem hr hd
include hm in
private theorem patch_mem (hψ : IsLocallyConstant ψ) (hψne : ψ ≠ 1)
 {E : Type*} [AddCommGroup E] [Module ℂ E]
 (c : LocalChart F ζ hζ w m) (f : PatchSections F ζ hζ w m ψ c E) :
 f.val ∈ ordinaryRelationSpan F ζ hζ w m hm ψ E := by
 classical
 have hx : ∃ x : K F w, (ψ (Multiplicative.ofAdd x) : ℂ) ≠ 1 := by
   by_contra! h
   apply hψne
   apply MonoidHom.ext
   intro x
   apply Units.ext
   exact h x.toAdd
 let U : K F w → Set c.ball.domain := fun b =>
   {t | (ψ (Multiplicative.ofAdd ((t.val : K F w) * b)) : ℂ) ≠ 1}
 have hU (b : K F w) : IsOpen (U b) := by
   have hc : Continuous (fun t : c.ball.domain =>
     Multiplicative.ofAdd ((t.val : K F w) * b)) := by fun_prop
   exact (hψ.comp_continuous hc).comp (fun x : ℂˣ => (x : ℂ)) {1}ᶜ
 have hcover : Set.univ ⊆ ⋃ b, U b := by
   intro t _
   rcases hx with ⟨x, hx⟩
   refine Set.mem_iUnion.mpr ⟨x / (t.val : K F w), ?_⟩
   change (ψ (Multiplicative.ofAdd ((t.val : K F w) * (x / (t.val : K F w)))) : ℂ) ≠ 1
   simpa only [mul_div_cancel₀ _ t.val.ne_zero] using hx
 letI : CompactSpace c.ball.domain := isCompact_iff_compactSpace.mp c.ball.compact_domain
 obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
 apply patch_mem_aux F ζ hζ w m hm ψ hψ c s f
 intro t ht
 obtain ⟨b, hb, hbt⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ t))
 exact False.elim (hbt (ht b hb))

include hm in

theorem section_mem_ordinaryRelationSpan
    (hψ : IsLocallyConstant ψ) (hψne : ψ ≠ 1)
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : Sections F ζ hζ w m ψ E) :
    f ∈ ordinaryRelationSpan F ζ hζ w m hm ψ E := by
  obtain ⟨r, c, v, hv⟩ := finite_patch_decomposition F ζ hζ w m hm ψ hψ f
  rw [hv]
  exact Submodule.sum_mem _ (fun i hi => patch_mem F ζ hζ w m hm ψ hψ hψne (c i) (v i))

include hm in

theorem ordinaryRelationSpan_eq_top
    (hψ : IsLocallyConstant ψ) (hψne : ψ ≠ 1)
    (E : Type*) [AddCommGroup E] [Module ℂ E] :
    ordinaryRelationSpan F ζ hζ w m hm ψ E = ⊤ := by
  ext f
  simpa only [Submodule.mem_top, iff_true] using
    section_mem_ordinaryRelationSpan F ζ hζ w m hm ψ hψ hψne f

theorem ordinary_section_coinvariants_vanish
    (hψ : IsLocallyConstant ψ) (hψne : ψ ≠ 1)
    (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Subsingleton (Representation.Coinvariants
      (ordinaryRootAction F ζ hζ w m hm ψ E)) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  change Representation.Coinvariants.ker (ordinaryRootAction F ζ hζ w m hm ψ E) = ⊤
  rw [← ordinaryRelationSpan_eq_top F ζ hζ w m hm ψ hψ hψne E]
  unfold Representation.Coinvariants.ker ordinaryRelationSpan
  congr 1

end DedekindZetaZeroFree.KPKirillovSectionOrdinaryVanishing

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.ComplexIntertwinerImageAndHarmonicExtraction
section







section

namespace DedekindZetaZeroFree.KPCplxActualImageProof

open scoped NNReal

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped NNReal

private theorem chart_topology (s : ℝ) : WithSeminorms (chartSeminorm s) := ⟨rfl⟩

theorem standardIntertwiner_isInducing_of_chart_bounds (β : ℂˣ)
    (hbound : ∀ n : ℕ, ∃ (orders : Finset ℕ) (C : ℝ≥0),
      chartSeminorm positiveParameter n ≤
        (C • orders.sup (chartSeminorm negativeParameter)).comp
          (standardIntertwiner β).toLinearMap) :
    Topology.IsInducing (standardIntertwiner β) := by
  have hp : WithSeminorms (chartSeminorm positiveParameter) := chart_topology _
  have hq : WithSeminorms (chartSeminorm negativeParameter) := chart_topology _
  let f := (standardIntertwiner β).toLinearMap
  let t : TopologicalSpace (PrincipalSeries positiveParameter) :=
    TopologicalSpace.induced f inferInstance
  have ht : WithSeminorms (topology := t)
      (SeminormFamily.comp (chartSeminorm negativeParameter) f) :=
    f.withSeminorms_induced hq
  have hcont : @Continuous _ _ t (principalSeriesTopology positiveParameter)
      (LinearMap.id : PrincipalSeries positiveParameter →ₗ[ℂ]
        PrincipalSeries positiveParameter) := by
    apply WithSeminorms.continuous_of_isBounded ht hp
    intro n
    obtain ⟨orders, C, hC⟩ := hbound n
    refine ⟨orders, C, ?_⟩
    simpa only [Seminorm.comp_id, Seminorm.smul_comp,
      SeminormFamily.finset_sup_comp] using hC
  letI : TopologicalSpace (PrincipalSeries positiveParameter) :=
    principalSeriesTopology positiveParameter
  have heq : principalSeriesTopology positiveParameter = t := by
    apply le_antisymm
    · exact (standardIntertwiner β).continuous.le_induced
    · exact continuous_id_iff_le.mp hcont
  exact ⟨heq⟩

theorem chartSeminorm_dominated_by_image (β : ℂˣ) (n : ℕ) :
    ∃ s : Finset ℕ, ∃ C : ℝ≥0, C ≠ 0 ∧
      chartSeminorm positiveParameter n ≤
        (C • s.sup (chartSeminorm negativeParameter)).comp
          (standardIntertwiner β).toLinearMap := by
  obtain ⟨orders, C, hC, hb⟩ := ComplexFractionalInverse.actual_chart_inverse_bound β n
  exact ⟨orders, C, hC, hb⟩

theorem standardIntertwiner_isInducing (β : ℂˣ) :
    Topology.IsInducing (standardIntertwiner β) := by
  apply standardIntertwiner_isInducing_of_chart_bounds β
  intro n
  obtain ⟨orders, C, _, hC⟩ := chartSeminorm_dominated_by_image β n
  exact ⟨orders, C, hC⟩

end DedekindZetaZeroFree.KPCplxActualImageProof

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction

open scoped BigOperators

theorem nonzero_term_of_partial_sums_tendsto {E : Type*}
    [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (a : ℕ → E) (f : E) (hne : f ≠ 0)
    (hlim : Filter.Tendsto (fun N => ∑ ℓ ∈ Finset.range N, a ℓ)
      Filter.atTop (nhds f)) :
    ∃ ℓ : ℕ, a ℓ ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : (fun N => ∑ ℓ ∈ Finset.range N, a ℓ) = fun _ => (0 : E) := by
    funext N
    exact Finset.sum_eq_zero fun ℓ _ => h ℓ
  rw [hzero] at hlim
  have h0 : (0 : E) = f := tendsto_nhds_unique tendsto_const_nhds hlim
  exact hne h0.symm

end DedekindZetaZeroFree.KPCplxHarmonicExtraction

end

section

namespace DedekindZetaZeroFree.KPCplxActualImageProof

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

theorem extraction_invariant_inf (s : ℝ)
    (U V : Submodule ℂ (PrincipalSeries s))
    (hU : IsKInvariant s U) (hV : IsKInvariant s V) :
    IsKInvariant s (U ⊓ V) := by
  intro k f hf
  exact ⟨hU k f hf.1, hV k f hf.2⟩

theorem extraction_harmonic_le_of_inf_ne_bot (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s)) (hinv : IsKInvariant s U)
    (ℓ : ℕ) (hne : U ⊓ harmonicKType s ℓ ≠ ⊥) :
    harmonicKType s ℓ ≤ U := by
  have htype := harmonicKType_multiplicity_one s ℓ
  have hinter := extraction_invariant_inf s U (harmonicKType s ℓ) hinv htype.1
  have heq := (htype.2.2.1 (U ⊓ harmonicKType s ℓ) inf_le_right hinter).resolve_left hne
  rw [← heq]
  exact inf_le_left

theorem extraction_compact_orbit_span_le (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s)) (hinv : IsKInvariant s U)
    (f : PrincipalSeries s) (hf : f ∈ U) :
    Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f)) ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact hinv k f hf

theorem extraction_closed_compact_orbit_closure_mem (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s))
    (hclosed : IsClosed (U : Set (PrincipalSeries s)))
    (hinv : IsKInvariant s U) (f : PrincipalSeries s) (hf : f ∈ U)
    (v : PrincipalSeries s)
    (hv : v ∈ closure ((Submodule.span ℂ
      (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))) : Set (PrincipalSeries s))) :
    v ∈ U := by
  exact (closure_minimal (extraction_compact_orbit_span_le s U hinv f hf) hclosed) hv

theorem extraction_harmonic_le_of_orbit_closure (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s))
    (hclosed : IsClosed (U : Set (PrincipalSeries s)))
    (hinv : IsKInvariant s U) (f : PrincipalSeries s) (hf : f ∈ U)
    (ℓ : ℕ) (v : PrincipalSeries s) (hne : v ≠ 0)
    (hvtype : v ∈ harmonicKType s ℓ)
    (hvorbit : v ∈ closure ((Submodule.span ℂ
      (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))) : Set (PrincipalSeries s))) :
    harmonicKType s ℓ ≤ U := by
  apply extraction_harmonic_le_of_inf_ne_bot s U hinv ℓ
  intro heq
  have hvU := extraction_closed_compact_orbit_closure_mem s U hclosed hinv f hf v hvorbit
  have hvmem : v ∈ U ⊓ harmonicKType s ℓ := ⟨hvU, hvtype⟩
  rw [heq] at hvmem
  exact hne (by simpa using hvmem)

theorem closed_invariant_harmonic_extraction (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s))
    (hclosed : IsClosed (U : Set (PrincipalSeries s)))
    (hinv : IsKInvariant s U) (hne : U ≠ ⊥) :
    ∃ ℓ : ℕ, harmonicKType s ℓ ≤ U := by
  letI : T2Space (PrincipalSeries s) := principalSeries_t2 s
  obtain ⟨f, hfU, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨μ, hhaar, hprob⟩ :=
    KPCplxHarmonicExtraction.exists_su2_probability_haar
  obtain ⟨a, hint, havg, htype, hlim⟩ :=
    KPCplxHarmonicExtraction.character_average_harmonic_expansion s μ hhaar hprob f
  obtain ⟨ℓ, hneℓ⟩ :=
    KPCplxHarmonicExtraction.nonzero_term_of_partial_sums_tendsto a f hf hlim
  refine ⟨ℓ, extraction_harmonic_le_of_orbit_closure s U hclosed hinv
    f hfU ℓ (a ℓ) hneℓ (htype ℓ) ?_⟩
  exact KPCplxHarmonicExtraction.character_average_mem_orbit_closure
    s μ hhaar hprob ℓ f (a ℓ) (hint ℓ) (havg ℓ)

end DedekindZetaZeroFree.KPCplxActualImageProof

end

section

namespace DedekindZetaZeroFree.KPCplxActualImageProof

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

private theorem eq_bot_of_closed_invariant_ne_top
    (U : Submodule ℂ (PrincipalSeries positiveParameter))
    (hclosed : IsClosed (U : Set (PrincipalSeries positiveParameter)))
    (hinv : ∀ (g : ComplexPGL2) (f : PrincipalSeries positiveParameter),
      f ∈ U → KPCplxPrincipalSeriesCharts.pi positiveParameter g f ∈ U)
    (hne : U ≠ ⊤) : U = ⊥ := by
  by_cases hbot : U = ⊥
  · exact hbot
  · obtain ⟨ℓ, hℓ⟩ :=
      closed_invariant_harmonic_extraction positiveParameter U hclosed
        (fun k f hf => hinv k f hf) hbot
    exact absurd (closed_harmonic_exhaustion positiveParameter U hclosed
      (exceptional_harmonic_propagation positiveParameter (Or.inl rfl) U hclosed hinv ℓ hℓ)) hne

theorem standardIntertwiner_injective (β : ℂˣ) :
    Function.Injective (standardIntertwiner β) := by
  let U := (standardIntertwiner β).toLinearMap.ker
  have hclosed : IsClosed (U : Set (PrincipalSeries positiveParameter)) := by
    letI := principalSeries_t2 negativeParameter
    exact (standardIntertwiner β).isClosed_ker
  have hinv : ∀ (g : ComplexPGL2) (f : PrincipalSeries positiveParameter),
      f ∈ U → KPCplxPrincipalSeriesCharts.pi positiveParameter g f ∈ U := by
    intro g f hf
    change standardIntertwiner β (KPCplxPrincipalSeriesCharts.pi positiveParameter g f) = 0
    rw [standardIntertwiner_equivariant]
    change standardIntertwiner β f = 0 at hf
    rw [hf]
    induction g using Quotient.inductionOn with
    | _ g =>
      change KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter g 0 = 0
      apply Subtype.ext
      rfl
  have hne : U ≠ ⊤ := by
    intro htop
    have hf : sphericalSection positiveParameter ∈ U := by rw [htop]; trivial
    change standardIntertwiner β (sphericalSection positiveParameter) = 0 at hf
    rw [standardIntertwiner_spherical] at hf
    have hv := congrArg (fun f : PrincipalSeries negativeParameter => (f 1).re) hf
    have hpos := characterScale_pos β
    simp [sphericalSection_one] at hv
    nlinarith
  exact LinearMap.ker_eq_bot.mp (eq_bot_of_closed_invariant_ne_top U hclosed hinv hne)

end DedekindZetaZeroFree.KPCplxActualImageProof

end

section

namespace DedekindZetaZeroFree.KPCplxActualImage

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable def imageSubmodule (β : ℂˣ) : Submodule ℂ (PrincipalSeries negativeParameter) :=
  (standardIntertwiner β).toLinearMap.range

abbrev Theta (β : ℂˣ) := ↥(imageSubmodule β)

theorem mem_imageSubmodule_iff (β : ℂˣ) (h : PrincipalSeries negativeParameter) :
    h ∈ imageSubmodule β ↔ ∃ f : PrincipalSeries positiveParameter,
      standardIntertwiner β f = h := Iff.rfl

theorem imageSubmodule_invariant (β : ℂˣ) (g : ComplexPGL2)
    (h : PrincipalSeries negativeParameter) (hh : h ∈ imageSubmodule β) :
    KPCplxPrincipalSeriesCharts.pi negativeParameter g h ∈ imageSubmodule β := by
  obtain ⟨f, rfl⟩ := hh
  exact ⟨KPCplxPrincipalSeriesCharts.pi positiveParameter g f, standardIntertwiner_equivariant β g f⟩

noncomputable def imageAction (β : ℂˣ) (g : ComplexPGL2) (h : Theta β) : Theta β :=
  ⟨KPCplxPrincipalSeriesCharts.pi negativeParameter g h, imageSubmodule_invariant β g h h.property⟩

@[simp] theorem imageAction_coe (β : ℂˣ) (g : ComplexPGL2) (h : Theta β) :
    (imageAction β g h : PrincipalSeries negativeParameter) = KPCplxPrincipalSeriesCharts.pi negativeParameter g h := rfl

noncomputable def intertwinerToImage (β : ℂˣ)
    (f : PrincipalSeries positiveParameter) : Theta β :=
  ⟨standardIntertwiner β f, ⟨f, rfl⟩⟩

@[simp] theorem intertwinerToImage_coe (β : ℂˣ) (f : PrincipalSeries positiveParameter) :
    (intertwinerToImage β f : PrincipalSeries negativeParameter) = standardIntertwiner β f := rfl

theorem intertwinerToImage_equivariant (β : ℂˣ) (g : ComplexPGL2)
    (f : PrincipalSeries positiveParameter) :
    intertwinerToImage β (KPCplxPrincipalSeriesCharts.pi positiveParameter g f) =
      imageAction β g (intertwinerToImage β f) := by
  apply Subtype.ext
  exact standardIntertwiner_equivariant β g f

theorem standardIntertwiner_topological_image_isomorphism (β : ℂˣ) :
    ∃ e : PrincipalSeries positiveParameter ≃L[ℂ] Theta β,
      (∀ f : PrincipalSeries positiveParameter, e f = intertwinerToImage β f) ∧
      (∀ (g : ComplexPGL2) (f : PrincipalSeries positiveParameter),
        e (KPCplxPrincipalSeriesCharts.pi positiveParameter g f) = imageAction β g (e f)) := by
  let e₀ : PrincipalSeries positiveParameter ≃ₗ[ℂ] Theta β :=
    LinearEquiv.ofInjective (standardIntertwiner β).toLinearMap
      (KPCplxActualImageProof.standardIntertwiner_injective β)
  have hinv : Continuous e₀.symm := by
    apply (KPCplxActualImageProof.standardIntertwiner_isInducing β).continuous_iff.mpr
    have heq : (standardIntertwiner β) ∘ e₀.symm =
        (Subtype.val : Theta β → PrincipalSeries negativeParameter) := by
      funext h
      exact congrArg Subtype.val (e₀.apply_symm_apply h)
    rw [heq]
    exact continuous_subtype_val
  let e : PrincipalSeries positiveParameter ≃L[ℂ] Theta β :=
    { e₀ with
      continuous_toFun := (standardIntertwiner β).continuous.subtype_mk _
      continuous_invFun := hinv }
  have he : ∀ f : PrincipalSeries positiveParameter, e f = intertwinerToImage β f := by
    intro f
    apply Subtype.ext
    rfl
  refine ⟨e, he, ?_⟩
  intro g f
  rw [he, he]
  exact intertwinerToImage_equivariant β g f

theorem imageAction_continuous (β : ℂˣ) :
    Continuous (fun p : ComplexPGL2 × Theta β => imageAction β p.1 p.2) := by
  have hbase : Continuous (fun p : ComplexPGL2 × Theta β =>
      KPCplxPrincipalSeriesCharts.pi negativeParameter p.1 (p.2 : PrincipalSeries negativeParameter)) :=
    (pi_continuous negativeParameter).comp
      (by continuity : Continuous (fun p : ComplexPGL2 × Theta β =>
        (p.1, (p.2 : PrincipalSeries negativeParameter))))
  exact hbase.subtype_mk (fun p => imageSubmodule_invariant β p.1 p.2 p.2.property)

def IsGInvariant (s : ℝ) (U : Submodule ℂ (PrincipalSeries s)) : Prop :=
  ∀ (g : ComplexPGL2) (f : PrincipalSeries s), f ∈ U → KPCplxPrincipalSeriesCharts.pi s g f ∈ U

def IsTopologicallyIrreducible (s : ℝ) : Prop :=
  (∃ f : PrincipalSeries s, f ≠ 0) ∧
    ∀ U : Submodule ℂ (PrincipalSeries s),
      IsClosed (U : Set (PrincipalSeries s)) → IsGInvariant s U → U = ⊥ ∨ U = ⊤

private theorem principalSeries_irreducible_of_exceptional (s : ℝ)
    (hs : s = positiveParameter ∨ s = negativeParameter) :
    IsTopologicallyIrreducible s := by
  refine ⟨⟨sphericalSection s, ?_⟩, ?_⟩
  · intro hzero
    have hone := congrArg (fun f : PrincipalSeries s => f 1) hzero
    simp [sphericalSection_one] at hone
  · intro U hclosed hinv
    by_cases hbot : U = ⊥
    · exact Or.inl hbot
    · obtain ⟨ℓ, hℓ⟩ :=
        KPCplxActualImageProof.closed_invariant_harmonic_extraction s U hclosed
          (fun k f hf => hinv k f hf) hbot
      exact Or.inr (KPCplxActualImageProof.closed_harmonic_exhaustion s U hclosed
        (KPCplxActualImageProof.exceptional_harmonic_propagation s hs U hclosed hinv ℓ hℓ))

theorem exceptional_principalSeries_irreducible :
    IsTopologicallyIrreducible positiveParameter ∧
      IsTopologicallyIrreducible negativeParameter := by
  exact ⟨principalSeries_irreducible_of_exceptional positiveParameter (Or.inl rfl),
    principalSeries_irreducible_of_exceptional negativeParameter (Or.inr rfl)⟩

private theorem imageSubmodule_closed (β : ℂˣ) : IsClosed (imageSubmodule β : Set (PrincipalSeries negativeParameter)) := by
  letI := principalSeries_complete positiveParameter
  letI := principalSeries_t2 negativeParameter
  letI : IsUniformAddGroup (PrincipalSeries positiveParameter) :=
    isUniformAddGroup_of_addCommGroup
  letI : IsUniformAddGroup (PrincipalSeries negativeParameter) :=
    isUniformAddGroup_of_addCommGroup
  letI : IsUniformAddGroup (Theta β) :=
    IsUniformInducing.isUniformAddGroup (Submodule.subtype (imageSubmodule β))
      isUniformEmbedding_subtype_val.isUniformInducing
  obtain ⟨e, _, _⟩ := standardIntertwiner_topological_image_isomorphism β
  have hemb : IsUniformEmbedding (e : PrincipalSeries positiveParameter → Theta β) := by
    exact e.toLinearEquiv.toEquiv.isUniformEmbedding
      (uniformContinuous_addMonoidHom_of_continuous (f := e.toLinearEquiv.toAddEquiv) e.continuous)
      (uniformContinuous_addMonoidHom_of_continuous (f := e.symm.toLinearEquiv.toAddEquiv) e.symm.continuous)
  have h : IsUniformEmbedding (fun x : PrincipalSeries positiveParameter =>
      (e x : PrincipalSeries negativeParameter)) :=
    isUniformEmbedding_subtype_val.comp hemb
  have hcl := h.isUniformInducing.isComplete_range.isClosed
  have hrange : Set.range (fun x : PrincipalSeries positiveParameter =>
      (e x : PrincipalSeries negativeParameter)) = imageSubmodule β := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  rwa [hrange] at hcl
private theorem imageSubmodule_ne_bot (β : ℂˣ) : imageSubmodule β ≠ ⊥ := by
  intro hbot
  have hmem : standardIntertwiner β (sphericalSection positiveParameter) ∈ imageSubmodule β :=
    ⟨sphericalSection positiveParameter, rfl⟩
  rw [hbot, Submodule.mem_bot, standardIntertwiner_spherical] at hmem
  have hv := congrArg (fun f : PrincipalSeries negativeParameter => (f 1).re) hmem
  have hpos := characterScale_pos β
  simp [sphericalSection_one] at hv
  nlinarith

theorem imageSubmodule_eq_top (β : ℂˣ) : imageSubmodule β = ⊤ := by
  rcases exceptional_principalSeries_irreducible.2.2 (imageSubmodule β)
      (imageSubmodule_closed β) (imageSubmodule_invariant β) with h | h
  · exact False.elim (imageSubmodule_ne_bot β h)
  · exact h

theorem image_irreducible (β : ℂˣ) :
    (∃ h : Theta β, h ≠ 0) ∧
      ∀ U : Submodule ℂ (Theta β), IsClosed (U : Set (Theta β)) →
        (∀ (g : ComplexPGL2) (h : Theta β), h ∈ U → imageAction β g h ∈ U) →
          U = ⊥ ∨ U = ⊤ := by
  have hTop : imageSubmodule β = ⊤ := imageSubmodule_eq_top β
  have hsurj : Function.Surjective
      (Subtype.val : Theta β → PrincipalSeries negativeParameter) :=
    fun x => ⟨⟨x, by rw [hTop]; trivial⟩, rfl⟩
  have hemb : Topology.IsEmbedding
      (Subtype.val : Theta β → PrincipalSeries negativeParameter) :=
    Topology.IsEmbedding.subtypeVal
  refine ⟨⟨⟨sphericalSection negativeParameter, by rw [hTop]; trivial⟩, ?_⟩, ?_⟩
  · intro h0
    have h1 := congrArg (fun f : PrincipalSeries negativeParameter => f 1)
      (congrArg Subtype.val h0)
    simp [sphericalSection_one] at h1
  · intro U hUclosed hUinv
    have hIncInj : Function.Injective (Submodule.subtype (imageSubmodule β)) :=
      Subtype.val_injective
    have hclosedval : IsClosedMap
        (Subtype.val : Theta β → PrincipalSeries negativeParameter) :=
      hemb.toIsInducing.isClosedMap (by rw [hTop]; simp)
    have hmapclosed : IsClosed
        ((U.map (Submodule.subtype (imageSubmodule β)) : Submodule ℂ _) :
          Set (PrincipalSeries negativeParameter)) := by
      have hset : (U.map (Submodule.subtype (imageSubmodule β)) :
          Set (PrincipalSeries negativeParameter)) =
          (Subtype.val '' (U : Set (Theta β))) := by
        rw [Submodule.map_coe]
        rfl
      rw [hset]
      exact hclosedval _ hUclosed
    have hinv : IsGInvariant negativeParameter
        (U.map (Submodule.subtype (imageSubmodule β))) := by
      rintro g v ⟨u, hu, rfl⟩
      refine ⟨imageAction β g u, hUinv g u hu, ?_⟩
      show Subtype.val (imageAction β g u) = KPCplxPrincipalSeriesCharts.pi negativeParameter g (Subtype.val u)
      rfl
    rcases exceptional_principalSeries_irreducible.2.2
        (U.map (Submodule.subtype (imageSubmodule β))) hmapclosed hinv with h | h
    · left
      exact Submodule.map_injective_of_injective hIncInj (by rw [h, Submodule.map_bot])
    · right
      exact Submodule.map_injective_of_injective hIncInj
        (by rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj])

noncomputable def orbitOpenCoordinate (s : ℝ) (f : PrincipalSeries s)
    (p : Matrix (Fin 2) (Fin 2) ℂ × ℂ) : ℂ :=
  matrixFunction f ((weyl * upperUnipotent p.2 : ComplexGL2) * p.1)

noncomputable def orbitInfinityCoordinate (s : ℝ) (f : PrincipalSeries s)
    (p : Matrix (Fin 2) (Fin 2) ℂ × ℂ) : ℂ :=
  matrixFunction f ((lowerUnipotent p.2 : ComplexGL2) * p.1)

def HasSmoothOrbit (s : ℝ) (f : PrincipalSeries s) : Prop :=
  ContDiffOn ℝ ∞ (orbitOpenCoordinate s f) {p | p.1.det ≠ 0} ∧
    ContDiffOn ℝ ∞ (orbitInfinityCoordinate s f) {p | p.1.det ≠ 0}

private theorem lowerSmooth : ContDiff ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × ℂ =>
  (lowerUnipotent p.2 : Matrix (Fin 2) (Fin 2) ℂ) * p.1) := by
  change ContDiff ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × ℂ =>
    (fun i j => ((lowerUnipotent p.2 : Matrix (Fin 2) (Fin 2) ℂ) * p.1) i j : Fin 2 → Fin 2 → ℂ))
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
private theorem openSmooth : ContDiff ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × ℂ =>
  ((weyl * upperUnipotent p.2 : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) * p.1) := by
  change ContDiff ℝ ∞ (fun p : Matrix (Fin 2) (Fin 2) ℂ × ℂ =>
    (fun i j => (((weyl * upperUnipotent p.2 : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) * p.1) i j : Fin 2 → Fin 2 → ℂ))
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [weyl, upperUnipotent, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
private theorem lowerMaps (p : Matrix (Fin 2) (Fin 2) ℂ × ℂ)
    (hp : p.1.det ≠ 0) :
    (((lowerUnipotent p.2 : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) * p.1).det ≠ 0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _) hp
private theorem openMaps (p : Matrix (Fin 2) (Fin 2) ℂ × ℂ)
    (hp : p.1.det ≠ 0) :
    ((((weyl * upperUnipotent p.2 : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) * p.1)).det ≠ 0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _) hp
private theorem principalSeries_hasSmoothOrbit (s : ℝ) (f : PrincipalSeries s) :
    HasSmoothOrbit s f := by
  obtain ⟨_, hf⟩ := (principalSeries_mem_iff s f).mp f.property
  constructor
  · exact hf.comp (openSmooth.contDiffOn (s := {p | p.1.det ≠ 0}))
      (fun p hp => openMaps p hp)
  · exact hf.comp (lowerSmooth.contDiffOn (s := {p | p.1.det ≠ 0}))
      (fun p hp => lowerMaps p hp)

theorem exceptional_principalSeries_continuous_smooth :
    (Continuous (fun p : ComplexPGL2 × PrincipalSeries positiveParameter =>
      KPCplxPrincipalSeriesCharts.pi positiveParameter p.1 p.2) ∧
      ∀ f : PrincipalSeries positiveParameter, HasSmoothOrbit positiveParameter f) ∧
    (Continuous (fun p : ComplexPGL2 × PrincipalSeries negativeParameter =>
      KPCplxPrincipalSeriesCharts.pi negativeParameter p.1 p.2) ∧
      ∀ f : PrincipalSeries negativeParameter, HasSmoothOrbit negativeParameter f) := by
  exact ⟨⟨pi_continuous positiveParameter, principalSeries_hasSmoothOrbit positiveParameter⟩,
    ⟨pi_continuous negativeParameter, principalSeries_hasSmoothOrbit negativeParameter⟩⟩

theorem image_smooth (β : ℂˣ) (h : Theta β) :
    HasSmoothOrbit negativeParameter h :=
  (exceptional_principalSeries_continuous_smooth.2.2) h

theorem spherical_image (β : ℂˣ) :
    (intertwinerToImage β (sphericalSection positiveParameter) :
      PrincipalSeries negativeParameter) =
        (3 * characterScale β / 2 : ℂ) • sphericalSection negativeParameter ∧
    ∀ k : compactSubgroup,
      imageAction β k (intertwinerToImage β (sphericalSection positiveParameter)) =
        intertwinerToImage β (sphericalSection positiveParameter) := by
  refine ⟨standardIntertwiner_spherical β, fun k => ?_⟩
  rw [← intertwinerToImage_equivariant β (k : ComplexPGL2)
    (sphericalSection positiveParameter), sphericalSection_fixed]

theorem harmonicKType_source (β : ℂˣ) (ℓ : ℕ)
    (h : PrincipalSeries negativeParameter) (hh : h ∈ harmonicKType negativeParameter ℓ) :
    ∃ f : PrincipalSeries positiveParameter,
      f ∈ harmonicKType positiveParameter ℓ ∧ standardIntertwiner β f = h := by
  have hscalar : (eigenvalue β ℓ : ℂ) ≠ 0 := by
    exact_mod_cast eigenvalue_ne_zero β ℓ
  have hcompact : compactRestriction negativeParameter h ∈
      (harmonicKType positiveParameter ℓ).map (compactRestriction positiveParameter) := by
    rw [(harmonicKType_compact_identification positiveParameter negativeParameter ℓ).2]
    exact ⟨h, hh, rfl⟩
  obtain ⟨f, hf, hfrestr⟩ := hcompact
  refine ⟨(eigenvalue β ℓ : ℂ)⁻¹ • f,
    (harmonicKType positiveParameter ℓ).smul_mem _ hf, ?_⟩
  apply (harmonicKType_compact_identification negativeParameter positiveParameter ℓ).1
  rw [map_smul, map_smul, (standardIntertwiner_harmonic_eigenvalue β ℓ f hf).2,
    smul_smul, inv_mul_cancel₀ hscalar, one_smul, hfrestr]

theorem harmonicKType_le_imageSubmodule (β : ℂˣ) (ℓ : ℕ) :
    harmonicKType negativeParameter ℓ ≤ imageSubmodule β := by
  intro h hh
  obtain ⟨f, _, hf⟩ := harmonicKType_source β ℓ h hh
  exact ⟨f, hf⟩

end DedekindZetaZeroFree.KPCplxActualImage

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ComplexExceptionalFunctional
section






namespace DedekindZetaZeroFree.KPCplxJacquetFunctional

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage MeasureTheory
open scoped Topology

private theorem upperUnipotent_mul (x t : ℂ) :
    upperUnipotent x * upperUnipotent t = upperUnipotent (x + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipotent] <;> ring

private theorem weyl_upperUnipotent_mul (x t : ℂ) :
    weyl * upperUnipotent x * upperUnipotent t = weyl * upperUnipotent (x + t) := by
  rw [mul_assoc, upperUnipotent_mul]

noncomputable def jacquetIntegral (β : ℂˣ)
    (f : PrincipalSeries positiveParameter) : ℂ :=
  ∫ x : ℂ, f (weyl * upperUnipotent x) * (character (β : ℂ) (-x) : ℂ)
    ∂characterHaar β

theorem jacquetIntegral_integrable (β : ℂˣ) (f : PrincipalSeries positiveParameter) :
    Integrable (fun x : ℂ =>
      f (weyl * upperUnipotent x) * (character (β : ℂ) (-x) : ℂ)) (characterHaar β) := by
  have h := (KPCplxIntertwinerEigenvalues.intertwinerIntegral_exists β f).1 1
  simp only [mul_one] at h
  refine h.mul_bdd (c := 1) ?_ ?_
  · have hcont : Continuous (fun x : ℂ => (character (β : ℂ) (-x) : ℂ)) := by
      refine continuous_subtype_val.comp ?_
      show Continuous (fun x : ℂ => Circle.exp (((β : ℂ) * (-x)).re))
      exact Circle.exp.continuous.comp (by fun_prop)
    exact hcont.aestronglyMeasurable
  · filter_upwards with x
    rw [Circle.norm_coe]

noncomputable def jacquetLinearMap (β : ℂˣ) :
    PrincipalSeries positiveParameter →ₗ[ℂ] ℂ where
  toFun := jacquetIntegral β
  map_add' f h := by
    change (∫ x : ℂ, (f (weyl * upperUnipotent x) + h (weyl * upperUnipotent x)) *
      (character (β : ℂ) (-x) : ℂ) ∂characterHaar β) = _
    simp only [add_mul]
    exact integral_add (jacquetIntegral_integrable β f) (jacquetIntegral_integrable β h)
  map_smul' c f := by
    change (∫ x : ℂ, (c * f (weyl * upperUnipotent x)) *
      (character (β : ℂ) (-x) : ℂ) ∂characterHaar β) = c * jacquetIntegral β f
    simp only [mul_assoc]
    exact integral_smul c (fun x : ℂ =>
      f (weyl * upperUnipotent x) * (character (β : ℂ) (-x) : ℂ))

private theorem chart_zero_bound (s : ℝ) (f : PrincipalSeries s) (x : ℂ)
    (hx : ‖x‖ ≤ 1) :
    ‖openCoordinate f x‖ ≤ chartSeminorm s 0 f ∧
      ‖infinityCoordinate f x‖ ≤ chartSeminorm s 0 f := by
  have hmem : x ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hx
  have h1 := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
    (f.property.2.1.continuous.norm.continuousOn)
  have h2 := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
    (f.property.2.2.continuous.norm.continuousOn)
  change _ ≤ max _ _ ∧ _ ≤ max _ _
  simp only [norm_iteratedFDeriv_zero]
  exact ⟨(le_csSup h1 ⟨x, hmem, rfl⟩).trans (le_max_left _ _),
    (le_csSup h2 ⟨x, hmem, rfl⟩).trans (le_max_right _ _)⟩

private theorem decay_bound (f : PrincipalSeries positiveParameter) (x : ℂ) :
    ‖openCoordinate f x‖ ≤ chartSeminorm positiveParameter 0 f *
      Real.rpow 2 (4 / 3 : ℝ) * Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (-(4 / 3 : ℝ)) := by
  let M := chartSeminorm positiveParameter 0 f
  have hM : 0 ≤ M := by positivity
  have hbase : 0 < 1 + ‖x‖ ^ (2 : ℕ) := by positivity
  have hpow : 0 < Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (4 / 3 : ℝ) := Real.rpow_pos_of_pos hbase _
  have hr : Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (-(4 / 3 : ℝ)) = (Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (4 / 3 : ℝ))⁻¹ := by
    exact Real.rpow_neg hbase.le (4 / 3 : ℝ)
  rw [hr]
  apply (le_mul_inv_iff₀ hpow).2
  by_cases hx : ‖x‖ ≤ 1
  · have hval := (chart_zero_bound positiveParameter f x hx).1
    have hb : 1 + ‖x‖ ^ (2 : ℕ) ≤ 2 := by nlinarith [norm_nonneg x]
    have hp := Real.rpow_le_rpow hbase.le hb (show (0 : ℝ) ≤ 4 / 3 by norm_num)
    exact (mul_le_mul_of_nonneg_right hval hpow.le).trans
      (mul_le_mul_of_nonneg_left hp hM)
  · have hxpos : 0 < ‖x‖ := by linarith [norm_nonneg x]
    have hxn : x ≠ 0 := norm_pos_iff.mp hxpos
    have hu : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact (inv_le_one₀ hxpos).2 (le_of_not_ge hx)
    have hval := (chart_zero_bound positiveParameter f (x⁻¹) hu).2
    have htrans := coordinate_transition positiveParameter f (x⁻¹) (inv_ne_zero hxn)
    rw [inv_inv] at htrans
    have hnorm := congrArg norm htrans
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hw : transitionWeight positiveParameter (x⁻¹) = Real.rpow ‖x‖ (8 / 3 : ℝ) := by
      change Real.rpow ‖x⁻¹‖ (-2 * (1 + 2 * positiveParameter)) = _
      rw [norm_inv]
      have he : -2 * (1 + 2 * positiveParameter) = -(8 / 3 : ℝ) := by norm_num [positiveParameter]
      rw [he]
      have hi : Real.rpow ‖x‖⁻¹ (-(8 / 3 : ℝ)) = (Real.rpow ‖x‖ (-(8 / 3 : ℝ)))⁻¹ := Real.inv_rpow (norm_nonneg x) _
      rw [hi, show Real.rpow ‖x‖ (-(8 / 3 : ℝ)) = (Real.rpow ‖x‖ (8 / 3 : ℝ))⁻¹ from Real.rpow_neg (norm_nonneg x) _]
      simp
    rw [hw, abs_of_pos (show 0 < Real.rpow ‖x‖ (8 / 3 : ℝ) from Real.rpow_pos_of_pos hxpos _)] at hnorm
    have hb : 1 + ‖x‖ ^ (2 : ℕ) ≤ 2 * ‖x‖ ^ (2 : ℕ) := by nlinarith [le_of_not_ge hx]
    have hp := Real.rpow_le_rpow hbase.le hb (show (0 : ℝ) ≤ 4 / 3 by norm_num)
    have heq : Real.rpow (2 * ‖x‖ ^ (2 : ℕ)) (4 / 3 : ℝ) =
        Real.rpow 2 (4 / 3 : ℝ) * Real.rpow ‖x‖ (8 / 3 : ℝ) := by
      change (2 * ‖x‖ ^ (2 : ℕ)) ^ (4 / 3 : ℝ) = _
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg _),
        ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      norm_num
    change Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (4 / 3 : ℝ) ≤ Real.rpow (2 * ‖x‖ ^ (2 : ℕ)) (4 / 3 : ℝ) at hp
    rw [heq] at hp
    have hval' : ‖openCoordinate f x‖ * Real.rpow ‖x‖ (8 / 3 : ℝ) ≤ M := by
      rw [mul_comm, ← hnorm]; exact hval
    calc
      _ ≤ ‖openCoordinate f x‖ * (Real.rpow 2 (4 / 3 : ℝ) * Real.rpow ‖x‖ (8 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (‖openCoordinate f x‖ * Real.rpow ‖x‖ (8 / 3 : ℝ)) * Real.rpow 2 (4 / 3 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hval' (Real.rpow_nonneg (by norm_num) _)
private theorem diagonal_one : diagonal (1 : ℂˣ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

private theorem kernel_integrable (β : ℂˣ) :
    Integrable (fun x : ℂ => Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (-(4 / 3 : ℝ))) (characterHaar β) := by
  have h := ((KPCplxIntertwinerEigenvalues.intertwinerIntegral_exists β
    (sphericalSection positiveParameter)).1 1).norm
  simp only [mul_one] at h
  convert h using 1
  funext x
  have he := sphericalSection_positive_open_diagonal x (1 : ℂˣ)
  simp only [diagonal_one, mul_one, Units.val_one, norm_one, show Real.rpow 1 (4 / 3 : ℝ) = 1 from Real.one_rpow _, one_pow, Complex.ofReal_one, one_mul] at he
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (-(4 / 3 : ℝ)) from Real.rpow_nonneg (by positivity) _)]

private theorem jacquet_bound (β : ℂˣ) (f : PrincipalSeries positiveParameter) :
    ‖jacquetLinearMap β f‖ ≤ (Real.rpow 2 (4 / 3 : ℝ) *
      ∫ x : ℂ, Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (-(4 / 3 : ℝ)) ∂characterHaar β) *
      chartSeminorm positiveParameter 0 f := by
  have hb : ∀ x : ℂ, ‖f (weyl * upperUnipotent x) * (character (β : ℂ) (-x) : ℂ)‖ ≤
      chartSeminorm positiveParameter 0 f * Real.rpow 2 (4 / 3 : ℝ) *
      Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (-(4 / 3 : ℝ)) := by
    intro x
    rw [norm_mul, Circle.norm_coe, mul_one]
    exact decay_bound f x
  have h := norm_integral_le_of_norm_le ((kernel_integrable β).const_mul
    (chartSeminorm positiveParameter 0 f * Real.rpow 2 (4 / 3 : ℝ)))
    (Filter.Eventually.of_forall hb)
  change ‖jacquetLinearMap β f‖ ≤ _ at h
  rw [integral_const_mul] at h
  convert h using 1 <;> ring

theorem jacquetLinearMap_continuous (β : ℂˣ) :
    Continuous (jacquetLinearMap β) := by
  let C : ℝ := Real.rpow 2 (4 / 3 : ℝ) *
    ∫ x : ℂ, Real.rpow (1 + ‖x‖ ^ (2 : ℕ)) (-(4 / 3 : ℝ)) ∂characterHaar β
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (integral_nonneg fun x => Real.rpow_nonneg (by positivity) _)
  refine WithSeminorms.continuous_normedSpace_rng ℂ
    (show WithSeminorms (chartSeminorm positiveParameter) from ⟨rfl⟩)
    (jacquetLinearMap β) ⟨{0}, ⟨C, hC⟩, ?_⟩
  intro f
  simp only [Finset.sup_singleton]
  change ‖jacquetLinearMap β f‖ ≤ C * chartSeminorm positiveParameter 0 f
  exact jacquet_bound β f

noncomputable def jacquetFunctional (β : ℂˣ) :
    PrincipalSeries positiveParameter →L[ℂ] ℂ :=
  ⟨jacquetLinearMap β, jacquetLinearMap_continuous β⟩

@[simp] theorem jacquetFunctional_apply (β : ℂˣ) (f : PrincipalSeries positiveParameter) :
    jacquetFunctional β f =
      ∫ x : ℂ, f (weyl * upperUnipotent x) * (character (β : ℂ) (-x) : ℂ)
        ∂characterHaar β := rfl

theorem jacquetFunctional_covariance (β : ℂˣ) (t : ℂ)
    (f : PrincipalSeries positiveParameter) :
    jacquetFunctional β
        (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) =
      (character (β : ℂ) t : ℂ) * jacquetFunctional β f := by
  haveI := characterHaar_isAddHaarMeasure β
  rw [jacquetFunctional_apply, jacquetFunctional_apply]
  have hpt : ∀ x : ℂ, (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f)
        (weyl * upperUnipotent x) = f (weyl * upperUnipotent (x + t)) := by
    intro x
    show f ((weyl * upperUnipotent x) * upperUnipotent t) = f (weyl * upperUnipotent (x + t))
    rw [weyl_upperUnipotent_mul]
  have hA : (∫ x : ℂ, (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f)
        (weyl * upperUnipotent x) * (character (β : ℂ) (-x) : ℂ) ∂characterHaar β)
      = ∫ x : ℂ, f (weyl * upperUnipotent (x + t)) *
          (character (β : ℂ) (-x) : ℂ) ∂characterHaar β := by
    apply integral_congr_ae; filter_upwards with x; rw [hpt]
  rw [hA]
  have hB : (∫ x : ℂ, f (weyl * upperUnipotent (x + t)) *
        (character (β : ℂ) (-x) : ℂ) ∂characterHaar β)
      = ∫ x : ℂ, (character (β : ℂ) t : ℂ) *
          (f (weyl * upperUnipotent (x + t)) *
            (character (β : ℂ) (-(x + t)) : ℂ)) ∂characterHaar β := by
    apply integral_congr_ae
    filter_upwards with x
    have hc : (character (β : ℂ) (-x) : ℂ) =
        (character (β : ℂ) t : ℂ) * (character (β : ℂ) (-(x + t)) : ℂ) := by
      rw [show (-x : ℂ) = t + (-(x + t)) by ring,
        AddChar.map_add_eq_mul (character (β : ℂ)) t (-(x + t)), Circle.coe_mul]
    rw [hc]; ring
  rw [hB, integral_const_mul]
  congr 1
  have h1 : (fun x : ℂ => f (weyl * upperUnipotent (x + t)) *
        (character (β : ℂ) (-(x + t)) : ℂ))
      = fun x : ℂ => (fun u : ℂ => f (weyl * upperUnipotent u) *
        (character (β : ℂ) (-u) : ℂ)) (t + x) := by
    funext x; rw [add_comm t x]
  rw [h1]
  exact integral_add_left_eq_self (fun u : ℂ => f (weyl * upperUnipotent u) *
    (character (β : ℂ) (-u) : ℂ)) t

noncomputable def testBump : ContDiffBump (0 : ℂ) := ⟨1/2, 1, by norm_num, by norm_num⟩
private theorem character_smooth (β : ℂˣ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ => (character (β : ℂ) x : ℂ)) := by
  change ContDiff ℝ _ (fun x : ℂ => (Circle.exp (((β : ℂ) * x).re) : ℂ))
  simp only [Circle.coe_exp]
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  apply Complex.ofRealCLM.contDiff.comp
  exact Complex.reCLM.contDiff.comp (contDiff_const.mul contDiff_id)
noncomputable def testFunction (β : ℂˣ) (x : ℂ) : ℂ :=
  (testBump x : ℂ) * (character (β : ℂ) x : ℂ)
private theorem testFunction_smooth (β : ℂˣ) :
    ContDiff ℝ (⊤ : ℕ∞) (testFunction β) := by
  exact (Complex.ofRealCLM.contDiff.comp testBump.contDiff).mul (character_smooth β)
private theorem testFunction_vanish (β : ℂˣ) (x : ℂ) (hx : 1 ≤ ‖x‖) : testFunction β x = 0 := by
  have hzero : testBump x = 0 := by
    apply testBump.zero_of_le_dist
    simpa [testBump] using hx
  simp [testFunction, hzero]
private theorem testFunction_extends (β : ℂˣ) : ExtendsSmoothly positiveParameter (testFunction β) := by
  refine ⟨testFunction_smooth β, fun u => (transitionWeight positiveParameter u : ℂ) * testFunction β u⁻¹, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro u
    by_cases hu : u = 0
    · subst u
      have hz : (fun u : ℂ => (transitionWeight positiveParameter u : ℂ) * testFunction β u⁻¹) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with u hu
        by_cases h0 : u = 0
        · subst u
          have hz : transitionWeight positiveParameter 0 = 0 := by
            simp only [transitionWeight, norm_zero]
            change Real.rpow 0 (-2 * (1 + 2 * positiveParameter)) = 0
            exact Real.zero_rpow (by norm_num [positiveParameter])
          rw [hz, Complex.ofReal_zero, zero_mul]
        · have hn : ‖u‖ < 1 := by simpa using hu
          have hnpos : 0 < ‖u‖ := norm_pos_iff.mpr h0
          rw [testFunction_vanish β u⁻¹ (by rw [norm_inv]; exact (one_le_inv₀ hnpos).2 hn.le), mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hz
    · have hw : ContDiffAt ℝ (⊤ : ℕ∞) (transitionWeight positiveParameter) u := by
        exact (contDiffAt_norm ℂ hu).rpow_const_of_ne (norm_ne_zero_iff.mpr hu)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp u hw).mul
        ((testFunction_smooth β).contDiffAt.comp u (contDiffAt_inv ℝ hu))
  · intro u hu
    rfl

theorem jacquetFunctional_ne_zero (β : ℂˣ) : jacquetFunctional β ≠ 0 := by
  letI : (characterHaar β).IsAddHaarMeasure := characterHaar_isAddHaarMeasure β
  obtain ⟨f, hf⟩ := (openCoordinate_range positiveParameter (testFunction β)).2
    (testFunction_extends β)
  have he : jacquetFunctional β f = ((∫ x : ℂ, testBump x ∂characterHaar β : ℝ) : ℂ) := by
    rw [jacquetFunctional_apply]
    calc
      _ = ∫ x : ℂ, (testBump x : ℂ) ∂characterHaar β := ?_
      _ = _ := integral_ofReal

    apply integral_congr_ae
    filter_upwards with x
    change openCoordinate f x * (character (β : ℂ) (-x) : ℂ) = _
    rw [hf]
    dsimp [testFunction]
    rw [mul_assoc, AddChar.map_neg_eq_inv, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero _), mul_one]
  have hp := testBump.integral_pos (μ := characterHaar β)
  intro hz
  have hzero : jacquetFunctional β f = 0 := by rw [hz]; rfl
  rw [he] at hzero
  exact hp.ne' (Complex.ofReal_eq_zero.mp hzero)

noncomputable def sourceImageEquiv (β : ℂˣ) :
    PrincipalSeries positiveParameter ≃L[ℂ] Theta β :=
  Classical.choose (standardIntertwiner_topological_image_isomorphism β)

private theorem sourceImageEquiv_apply (β : ℂˣ) (f : PrincipalSeries positiveParameter) :
    sourceImageEquiv β f = intertwinerToImage β f :=
  (Classical.choose_spec (standardIntertwiner_topological_image_isomorphism β)).1 f

noncomputable def thetaJacquetFunctional (β : ℂˣ) : Theta β →L[ℂ] ℂ :=
  (jacquetFunctional β).comp (sourceImageEquiv β).symm.toContinuousLinearMap

@[simp] theorem thetaJacquetFunctional_intertwiner (β : ℂˣ)
    (f : PrincipalSeries positiveParameter) :
    thetaJacquetFunctional β (intertwinerToImage β f) = jacquetFunctional β f := by
  change jacquetFunctional β ((sourceImageEquiv β).symm (intertwinerToImage β f)) = _
  rw [← sourceImageEquiv_apply β f, ContinuousLinearEquiv.symm_apply_apply]

theorem thetaJacquetFunctional_covariance (β : ℂˣ) (t : ℂ) (h : Theta β) :
    thetaJacquetFunctional β
        (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) h) =
      (character (β : ℂ) t : ℂ) * thetaJacquetFunctional β h := by
  obtain ⟨f, hf⟩ := (mem_imageSubmodule_iff β (h : PrincipalSeries negativeParameter)).1 h.property
  have hh : h = intertwinerToImage β f := by
    apply Subtype.ext
    rw [← hf, intertwinerToImage_coe]
  rw [hh, ← intertwinerToImage_equivariant β (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f,
    thetaJacquetFunctional_intertwiner, jacquetFunctional_covariance,
    thetaJacquetFunctional_intertwiner]

theorem thetaJacquetFunctional_ne_zero (β : ℂˣ) : thetaJacquetFunctional β ≠ 0 := by
  intro h
  apply jacquetFunctional_ne_zero β
  ext f
  rw [← thetaJacquetFunctional_intertwiner β f, h]
  simp

theorem jacquetFunctional_spherical_diagonal (β : ℂˣ) (y : ℂˣ) :
    jacquetFunctional β
        (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (diagonal y))
          (sphericalSection positiveParameter)) =
      ∫ x : ℂ,
        ((Real.rpow ‖(y : ℂ)‖ (4 / 3) *
          Real.rpow (‖(y : ℂ)‖ ^ 2 + ‖x‖ ^ 2) (-(4 / 3)) : ℝ) : ℂ) *
            (character (β : ℂ) (-x) : ℂ) ∂characterHaar β := by
  rw [jacquetFunctional_apply]
  apply integral_congr_ae
  filter_upwards with x
  rw [show (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (diagonal y))
        (sphericalSection positiveParameter)) (weyl * upperUnipotent x)
      = sphericalSection positiveParameter (weyl * upperUnipotent x * diagonal y) from rfl]
  rw [sphericalSection_positive_open_diagonal, ← Complex.ofReal_mul]

theorem jacquetFunctional_spherical_diagonal_positive (c : ℝ) (hc : 0 < c)
    (β : ℂˣ) (hβ : (β : ℂ) = (c : ℂ)) (y : ℂˣ) :
    jacquetFunctional β
        (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (diagonal y))
          (sphericalSection positiveParameter)) =
      ∫ x : ℂ,
        ((Real.rpow ‖(y : ℂ)‖ (4 / 3) *
          Real.rpow (‖(y : ℂ)‖ ^ 2 + ‖x‖ ^ 2) (-(4 / 3)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (c : ℂ) * (x.re : ℂ)) ∂characterHaar β := by
  rw [jacquetFunctional_spherical_diagonal β y]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  rw [show (character (β : ℂ) (-x) : ℂ) =
        (Circle.exp (((β : ℂ) * (-x)).re) : ℂ) from rfl, Circle.coe_exp]
  rw [hβ]
  congr 1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
  push_cast
  ring

end DedekindZetaZeroFree.KPCplxJacquetFunctional

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.UpperRoot.SeminormDifferentiation
section






namespace DedekindZetaZeroFree.KPCplxUpperRootSeminormDifferentiation

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open Filter Topology
open scoped Matrix.Norms.Elementwise

theorem upperRoot_open_joint_contDiff (β : ℂˣ) (e : Theta β) (v : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ =>
      orbitOpenCoordinate negativeParameter (e : PrincipalSeries negativeParameter)
        ((upperUnipotent ((p.1 : ℂ) * v) : Matrix (Fin 2) (Fin 2) ℂ), p.2)) := by
  apply contDiffOn_univ.mp
  apply (image_smooth β e).1.comp _ _
  · apply ContDiff.contDiffOn
    apply ContDiff.prodMk _ contDiff_snd
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℂ => (fun i j => (upperUnipotent ((x.1 : ℂ) * v) : Matrix (Fin 2) (Fin 2) ℂ) i j))
    rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
    fin_cases i <;> fin_cases j <;>
      simp [upperUnipotent]
    all_goals try exact contDiff_const
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
  · intro p hp
    exact Matrix.GeneralLinearGroup.det_ne_zero _

theorem upperRoot_infinity_joint_contDiff (β : ℂˣ) (e : Theta β) (v : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ =>
      orbitInfinityCoordinate negativeParameter (e : PrincipalSeries negativeParameter)
        ((upperUnipotent ((p.1 : ℂ) * v) : Matrix (Fin 2) (Fin 2) ℂ), p.2)) := by
  apply contDiffOn_univ.mp
  apply (image_smooth β e).2.comp _ _
  · apply ContDiff.contDiffOn
    apply ContDiff.prodMk _ contDiff_snd
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℂ => (fun i j => (upperUnipotent ((x.1 : ℂ) * v) : Matrix (Fin 2) (Fin 2) ℂ) i j))
    rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
    fin_cases i <;> fin_cases j <;>
      simp [upperUnipotent]
    all_goals try exact contDiff_const
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
  · intro p hp
    exact Matrix.GeneralLinearGroup.det_ne_zero _

theorem joint_spatial_jets {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
      iteratedFDeriv ℝ n (fun x => F (p.1, x)) p.2) := by
  induction n with
  | zero =>
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hF
  | succ n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
        fderiv ℝ (iteratedFDeriv ℝ n (fun x => F (p.1, x))) p.2) := by
      exact (ih.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv
        contDiff_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hd

namespace SmoothQuotient
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
noncomputable def partialT (F : ℝ × E → V) (p : ℝ × E) : V :=
  fderiv ℝ (fun t => F (t,p.2)) p.1 1
lemma partialT_smooth (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (partialT F) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
      fderiv ℝ (fun t => F (t,p.2)) p.1) :=
    (hF.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst (by simp)
  exact h.clm_apply contDiff_const
lemma partialT_deriv (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (t : ℝ) (x : E) :
    HasDerivAt (fun s => F (s,x)) (partialT F (t,x)) t := by
  exact ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt
noncomputable def extSlope (F : ℝ × E → V) (p : ℝ × E) : V :=
  ∫ s : ℝ in 0..1, partialT F (s * p.1, p.2)
lemma extSlope_continuous (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (extSlope F) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (partialT_smooth F hF).continuous.comp
    ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd)
lemma extSlope_zero (F : ℝ × E → V) (x : E) :
    extSlope F (0,x) = partialT F (0,x) := by
  simp [extSlope, intervalIntegral.integral_const]
lemma extSlope_ne (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (t : ℝ) (ht : t ≠ 0) (x : E) :
    extSlope F (t,x) = t⁻¹ • (F (t,x) - F (0,x)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (f := fun s : ℝ => F (s*t,x))
    (f' := fun s : ℝ => t • partialT F (s*t,x))
    (fun s _ => by simpa [Function.comp_def] using
      (partialT_deriv F hF (s*t) x).scomp s ((hasDerivAt_id s).mul_const t))
    (((partialT_smooth F hF).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)).const_smul t |>.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, intervalIntegral.integral_smul_const] at h
  change extSlope F (t,x) = _
  rw [← h, intervalIntegral.integral_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]
  rfl
lemma slope_locally_uniform (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [WeaklyLocallyCompactSpace E] :
    TendstoLocallyUniformlyOn (fun t x => t⁻¹ • (F (t,x) - F (0,x)))
      (fun x => partialT F (0,x)) (𝓝[≠] (0:ℝ)) Set.univ := by
  let G : ℝ → C(E,V) := fun t => ⟨fun x => extSlope F (t,x),
    (extSlope_continuous F hF).comp (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G
    (extSlope_continuous F hF)
  have h : TendstoLocallyUniformlyOn (fun t x => (G t) x) (G 0) (𝓝[≠] (0:ℝ)) Set.univ :=
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      ((hG.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)).tendstoLocallyUniformlyOn
  have heq : (fun t x => (G t) x) =ᶠ[𝓝[≠] (0:ℝ)]
      (fun t x => t⁻¹ • (F (t,x) - F (0,x))) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    funext x
    exact extSlope_ne F hF t ht x
  have h' := h.congr_inseparable (heq.mono (fun t ht x _ => Inseparable.of_eq (congrFun ht x)))
  simpa only [G, ContinuousMap.coe_mk, extSlope_zero] using h'
lemma slice_smooth (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => F (t,x)) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

lemma jets_partialT (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [WeaklyLocallyCompactSpace E] (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => partialT F (0,x)) =
      (fun x => partialT (fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2) (0,x)) := by
  induction n with
  | zero =>
    funext x
    let L := (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hd := L.hasFDerivAt.comp_hasDerivAt 0 (partialT_deriv F hF 0 x)
    simpa [L, partialT, iteratedFDeriv_zero_eq_comp, Function.comp_def] using hd.deriv.symm
  | succ n ih =>
    let J : ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) V :=
      fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2
    have hJ : ContDiff ℝ (⊤ : ℕ∞) J := joint_spatial_jets F hF n
    let K : ℝ × E → E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) V :=
      fun p => fderiv ℝ (fun x => J (p.1,x)) p.2
    have hK : ContDiff ℝ (⊤ : ℕ∞) K :=
      (hJ.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv contDiff_snd (by simp)
    have hlimK := slope_locally_uniform K hK
    have hlimJ := slope_locally_uniform J hJ
    have hd (x : E) : HasFDerivAt (fun x => partialT J (0,x)) (partialT K (0,x)) x := by
      apply hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hlimK
        (fun t x _ => ?_) (fun x _ => hlimJ.tendsto_at (Set.mem_univ x)) (Set.mem_univ x)
      exact (((slice_smooth J hJ t).differentiable (by simp) x).hasFDerivAt.sub
        ((slice_smooth J hJ 0).differentiable (by simp) x).hasFDerivAt).const_smul t⁻¹
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).symm
      (fderiv ℝ (fun x => partialT J (0,x)) x) = _
    rw [(hd x).fderiv]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have ht := L.hasFDerivAt.comp_hasDerivAt 0 (partialT_deriv K hK 0 x)
    change L (partialT K (0,x)) = deriv (fun t => L (K (t,x))) 0
    exact ht.deriv.symm
lemma quotient_jets_uniform (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [WeaklyLocallyCompactSpace E] (n : ℕ) (S : Set E) (hS : IsCompact S) :
    TendstoUniformlyOn (fun t x => iteratedFDeriv ℝ n
      (fun x => t⁻¹ • (F (t,x) - F (0,x))) x)
      (iteratedFDeriv ℝ n (fun x => partialT F (0,x))) (𝓝[≠] (0:ℝ)) S := by
  have h := slope_locally_uniform (fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2)
    (joint_spatial_jets F hF n)
  rw [jets_partialT F hF n]
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).mp
  apply (h.mono (Set.subset_univ S)).congr
  intro t x _
  dsimp only
  symm
  rw [iteratedFDeriv_const_smul_apply' (((slice_smooth F hF t).sub
    (slice_smooth F hF 0)).of_le (by simp)).contDiffAt,
    fun_iteratedFDeriv_sub_apply ((slice_smooth F hF t).of_le (by simp)).contDiffAt
      ((slice_smooth F hF 0).of_le (by simp)).contDiffAt]

lemma sup_jet_error_tendsto (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [WeaklyLocallyCompactSpace E] (n : ℕ) (S : Set E) (hS : IsCompact S) (hne : S.Nonempty) :
    Tendsto (fun t => sSup ((fun x => ‖iteratedFDeriv ℝ n
      (fun x => t⁻¹ • (F (t,x) - F (0,x)) - partialT F (0,x)) x‖) '' S))
      (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
  let Q := fun t x => t⁻¹ • (F (t,x) - F (0,x))
  let P := fun x => partialT F (0,x)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := slice_smooth (partialT F) (partialT_smooth F hF) 0
  have hQ (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Q t) :=
    ((slice_smooth F hF t).sub (slice_smooth F hF 0)).const_smul _
  have hj := quotient_jets_uniform F hF n S hS
  have heq (t : ℝ) (x : E) : iteratedFDeriv ℝ n (fun x => Q t x - P x) x =
      iteratedFDeriv ℝ n (Q t) x - iteratedFDeriv ℝ n P x :=
    iteratedFDeriv_sub_apply ((hQ t).of_le (by simp)).contDiffAt
      (hP.of_le (by simp)).contDiffAt
  have hb (t : ℝ) : BddAbove ((fun x => ‖iteratedFDeriv ℝ n (fun x => Q t x - P x) x‖) '' S) :=
    (hS.image (((hQ t).sub hP).continuous_iteratedFDeriv (by simp)).norm).bddAbove
  apply tendsto_order.2
  constructor
  · intro a ha
    apply Filter.Eventually.of_forall
    intro t
    apply lt_of_lt_of_le ha
    obtain ⟨x,hx⟩ := hne
    exact le_trans (norm_nonneg _) (le_csSup (hb t) ⟨x,hx,rfl⟩)
  · intro b hb'
    have hε : 0 < b / 2 := by linarith
    have hu := (Metric.tendstoUniformlyOn_iff.mp hj) (b / 2) hε
    filter_upwards [hu] with t ht
    apply lt_of_le_of_lt (csSup_le (hne.image _) ?_) (by linarith : b/2 < b)
    rintro _ ⟨x,hx,rfl⟩
    change ‖iteratedFDeriv ℝ n (fun x => Q t x - P x) x‖ ≤ b / 2
    rw [heq]
    exact le_of_lt (by simpa [dist_eq_norm, norm_sub_rev, Q, P] using ht x hx)
end SmoothQuotient

private lemma matrixFunction_gl (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f (g : Matrix (Fin 2) (Fin 2) ℂ) = f g := by
  unfold matrixFunction
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  apply Units.ext
  rfl
private lemma upper_zero : upperUnipotent 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipotent]
private lemma orbit_open_eq (s : ℝ) (f : PrincipalSeries s) (v : ℂ) (t : ℝ) (x : ℂ) :
    orbitOpenCoordinate s f ((upperUnipotent ((t:ℂ)*v) : Matrix (Fin 2) (Fin 2) ℂ),x) =
    f ((weyl * upperUnipotent x) * upperUnipotent ((t:ℂ)*v)) := by
  unfold orbitOpenCoordinate
  change matrixFunction f (((weyl * upperUnipotent x) * upperUnipotent ((t:ℂ)*v) : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) = _
  exact matrixFunction_gl _ _
private lemma orbit_infinity_eq (s : ℝ) (f : PrincipalSeries s) (v : ℂ) (t : ℝ) (x : ℂ) :
    orbitInfinityCoordinate s f ((upperUnipotent ((t:ℂ)*v) : Matrix (Fin 2) (Fin 2) ℂ),x) =
    f (lowerUnipotent x * upperUnipotent ((t:ℂ)*v)) := by
  unfold orbitInfinityCoordinate
  change matrixFunction f ((lowerUnipotent x * upperUnipotent ((t:ℂ)*v) : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) = _
  exact matrixFunction_gl _ _

theorem upperRoot_differenceQuotient_chartSeminorm_of_pointwise
    (β : ℂˣ) (e : Theta β) (v : ℂ)
    (D : PrincipalSeries negativeParameter)
    (hD : ∀ g : ComplexGL2,
      HasDerivAt (fun t : ℝ => (e : PrincipalSeries negativeParameter)
        (g * upperUnipotent ((t : ℂ) * v))) (D g) 0)
    (n : ℕ) :
    Tendsto (fun t : ℝ => chartSeminorm negativeParameter n
      ((((t⁻¹ : ℂ) •
        (imageAction β (Matrix.ProjGenLinGroup.mk
          (upperUnipotent ((t : ℂ) * v))) e - e) : Theta β) :
          PrincipalSeries negativeParameter) - D))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  let F : ℝ × ℂ → ℂ := fun p => orbitOpenCoordinate negativeParameter
    (e : PrincipalSeries negativeParameter) ((upperUnipotent ((p.1:ℂ)*v) : Matrix (Fin 2) (Fin 2) ℂ),p.2)
  let H : ℝ × ℂ → ℂ := fun p => orbitInfinityCoordinate negativeParameter
    (e : PrincipalSeries negativeParameter) ((upperUnipotent ((p.1:ℂ)*v) : Matrix (Fin 2) (Fin 2) ℂ),p.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := upperRoot_open_joint_contDiff β e v
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := upperRoot_infinity_joint_contDiff β e v
  have hFD (x : ℂ) : SmoothQuotient.partialT F (0,x) = openCoordinate D x := by
    have hd := hD (weyl * upperUnipotent x)
    have heq : (fun t : ℝ => F (t,x)) = (fun t : ℝ =>
      (e : PrincipalSeries negativeParameter) ((weyl * upperUnipotent x) * upperUnipotent ((t:ℂ)*v))) := by
      funext t; exact orbit_open_eq _ _ _ _ _
    rw [← heq] at hd
    exact hd.deriv
  have hHD (x : ℂ) : SmoothQuotient.partialT H (0,x) = infinityCoordinate D x := by
    have hd := hD (lowerUnipotent x)
    have heq : (fun t : ℝ => H (t,x)) = (fun t : ℝ =>
      (e : PrincipalSeries negativeParameter) (lowerUnipotent x * upperUnipotent ((t:ℂ)*v))) := by
      funext t; exact orbit_infinity_eq _ _ _ _ _
    rw [← heq] at hd
    exact hd.deriv
  let S := Metric.closedBall (0:ℂ) 1
  have hS : IsCompact S := isCompact_closedBall _ _
  have hne : S.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hf := SmoothQuotient.sup_jet_error_tendsto F hF n S hS hne
  have hh := SmoothQuotient.sup_jet_error_tendsto H hH n S hS hne
  have hmax := hf.max hh
  simp only [max_self] at hmax
  convert hmax using 1
  funext t
  change chartSeminormValue negativeParameter n _ = _
  unfold chartSeminormValue
  congr 2
  · congr 1
    funext x
    congr 2
    funext y
    rw [hFD]
    change (t⁻¹:ℂ) * ((e : PrincipalSeries negativeParameter)
      ((weyl * upperUnipotent y) * upperUnipotent ((t:ℂ)*v)) - (e : PrincipalSeries negativeParameter) (weyl * upperUnipotent y)) - D (weyl * upperUnipotent y) = _
    simp [openCoordinate, F, orbit_open_eq, upper_zero, Complex.real_smul]
  · congr 1
    funext x
    congr 2
    funext y
    rw [hHD]
    change (t⁻¹:ℂ) * ((e : PrincipalSeries negativeParameter)
      (lowerUnipotent y * upperUnipotent ((t:ℂ)*v)) - (e : PrincipalSeries negativeParameter) (lowerUnipotent y)) - D (lowerUnipotent y) = _
    simp [infinityCoordinate, H, orbit_infinity_eq, upper_zero, Complex.real_smul]

end DedekindZetaZeroFree.KPCplxUpperRootSeminormDifferentiation

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ComplexPrincipalSeries.TopologicalImage
section









noncomputable section
open NumberField
open scoped NumberField Classical
namespace DedekindZetaZeroFree.KPReferenceChange.StandardComplexImage
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F) (w : InfinitePlace F)

abbrev Cover := KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 (Sum.inl w)
abbrev Group := KPPGLLocalCover.CubicPGL2 F A.zeta12 A.primitive_zeta12 (Sum.inl w)

def coordinate : KPHilbert.Completion F (Sum.inl w) ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F A.zeta12 A.primitive_zeta12 w)

def frequency : ℂˣ := Units.mk0 ((4 * Real.pi : ℝ) : ℂ) (by
  exact Complex.ofReal_ne_zero.mpr (by positivity))

@[simp] theorem frequency_coe : (frequency : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := rfl

theorem trace_character (x : KPHilbert.Completion F (Sum.inl w)) :
    archTraceCharacter w x = character (frequency : ℂ) (coordinate A w x) := by
  rw [archTraceCharacter_of_isComplex w
    (KPHilbert.infinite_isComplex F A.zeta12 A.primitive_zeta12 w)]
  change Circle.exp (2 * Real.pi * (2 * (coordinate A w x).re)) =
    Circle.exp ((((4 * Real.pi : ℝ) : ℂ) * coordinate A w x).re)
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

def epsilonHom : Cover A w →* rootsOfUnity 3 F where
  toFun g := g.epsilon
  map_one' := rfl
  map_mul' g h := by
    rw [KPLocalCover.mul_epsilon,
      KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]

def rawCentralCharacter : Cover A w →* ℂˣ :=
  (KPSourceConvention.ordinaryGenuineCharacter F A.zeta12 A.primitive_zeta12).comp
    (epsilonHom A w)

 theorem splitScalars_central_kernel :
    KPPGLLocalCover.splitScalarSubgroup F A.zeta12 A.primitive_zeta12 (Sum.inl w) ≤
      (rawCentralCharacter A w).ker := by
  rintro g ⟨z, rfl⟩
  change KPSourceConvention.ordinaryGenuineCharacter F A.zeta12 A.primitive_zeta12
    (KPScalarSplitCentral.scalarHom F A.zeta12 A.primitive_zeta12 (Sum.inl w) z).epsilon = 1
  change KPSourceConvention.ordinaryGenuineCharacter F A.zeta12 A.primitive_zeta12 1 = 1
  exact map_one _

def centralCharacter : Group A w →* ℂˣ :=
  QuotientGroup.lift _ (rawCentralCharacter A w) (splitScalars_central_kernel A w)

@[simp] theorem centralCharacter_quotient (g : Cover A w) :
    centralCharacter A w (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12
      (Sum.inl w) g) =
    KPSourceConvention.ordinaryGenuineCharacter F A.zeta12 A.primitive_zeta12 g.epsilon := rfl

def rawMatrix : Cover A w →* ComplexPGL2 :=
  Matrix.ProjGenLinGroup.mk.comp
    ((Matrix.GeneralLinearGroup.map (coordinate A w).toRingHom).comp
      (KPLocalCover.projection F A.zeta12 A.primitive_zeta12 (Sum.inl w)))

 theorem splitScalars_matrix_kernel :
    KPPGLLocalCover.splitScalarSubgroup F A.zeta12 A.primitive_zeta12 (Sum.inl w) ≤
      (rawMatrix A w).ker := by
  rintro g ⟨z, rfl⟩
  change Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map (coordinate A w).toRingHom
      (KPLocalCover.projection F A.zeta12 A.primitive_zeta12 (Sum.inl w)
        (KPScalarSplitCentral.scalarHom F A.zeta12 A.primitive_zeta12 (Sum.inl w) z))) = 1
  rw [KPScalarSplitCentral.projection_scalarHom]
  rw [Matrix.GeneralLinearGroup.map_scalar, Matrix.ProjGenLinGroup.mk_scalar]

def matrix : Group A w →* ComplexPGL2 :=
  QuotientGroup.lift _ (rawMatrix A w) (splitScalars_matrix_kernel A w)

@[simp] theorem matrix_quotient (g : Cover A w) :
    matrix A w (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w) g) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
        (coordinate A w).toRingHom g.g) := rfl

def action (g : Group A w) (h : Theta frequency) : Theta frequency :=
  (centralCharacter A w g : ℂ) • imageAction frequency (matrix A w g) h

private theorem image_smul (β : ℂˣ) (g : ComplexPGL2) (a : ℂ) (h : Theta β) :
    imageAction β g (a • h) = a • imageAction β g h := by
  induction g using Quotient.inductionOn with
  | _ g =>
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl

@[simp] theorem action_one (h : Theta frequency) : action A w 1 h = h := by
  unfold action
  simp only [map_one, Units.val_one, one_smul]
  apply Subtype.ext
  exact pi_one _ _

theorem action_mul (g h : Group A w) (f : Theta frequency) :
    action A w (g * h) f = action A w g (action A w h f) := by
  unfold action
  rw [map_mul, map_mul, Units.val_mul, image_smul, smul_smul]
  congr 1
  apply Subtype.ext
  exact pi_mul _ _ _ _

def splitMatrix : ComplexGL2 →* Group A w where
  toFun g := KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w)
    (KPLocalCover.sectionMap F A.zeta12 A.primitive_zeta12 (Sum.inl w)
      (Matrix.GeneralLinearGroup.map (coordinate A w).symm.toRingHom g))
  map_one' := by
    change KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w)
      (KPLocalCover.sectionMap F A.zeta12 A.primitive_zeta12 (Sum.inl w)
        ((Matrix.GeneralLinearGroup.map (coordinate A w).symm.toRingHom) 1)) = 1
    rw [map_one]
    exact map_one _
  map_mul' g h := by
    change KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w)
      (KPLocalCover.sectionMap F A.zeta12 A.primitive_zeta12 (Sum.inl w)
        ((Matrix.GeneralLinearGroup.map (coordinate A w).symm.toRingHom) (g * h))) = _
    rw [map_mul, ← map_mul]
    apply congrArg (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w))
    change (KPLocalCover.CubicGL2Raw.mk _ 1 : Cover A w) = KPLocalCover.CubicGL2Raw.mk _ _
    congr 1
    · exact map_mul _ _ _
    · rw [KPLocalChartTopology.complex_sigmaTwo_eq_one]
      simp

@[simp] theorem centralCharacter_splitMatrix (g : ComplexGL2) :
    centralCharacter A w (splitMatrix A w g) = 1 := by
  change KPSourceConvention.ordinaryGenuineCharacter F A.zeta12 A.primitive_zeta12 1 = 1
  exact map_one _

private theorem map_coordinate_inverse (g : ComplexGL2) :
    Matrix.GeneralLinearGroup.map (coordinate A w).toRingHom
      (Matrix.GeneralLinearGroup.map (coordinate A w).symm.toRingHom g) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change coordinate A w ((coordinate A w).symm (g i j)) = g i j
  exact RingEquiv.apply_symm_apply _ _

@[simp] theorem matrix_splitMatrix (g : ComplexGL2) :
    matrix A w (splitMatrix A w g) = Matrix.ProjGenLinGroup.mk g := by
  change Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map (coordinate A w).toRingHom
      (Matrix.GeneralLinearGroup.map (coordinate A w).symm.toRingHom g)) = _
  rw [map_coordinate_inverse]

@[simp] theorem action_splitMatrix (g : ComplexGL2) (h : Theta frequency) :
    action A w (splitMatrix A w g) h =
      imageAction frequency (Matrix.ProjGenLinGroup.mk g) h := by
  unfold action
  rw [centralCharacter_splitMatrix, matrix_splitMatrix, Units.val_one, one_smul]

theorem standard_upper (x : KPHilbert.Completion F (Sum.inl w)) :
    splitMatrix A w (upperUnipotent (coordinate A w x)) =
      KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w)
        (KPStandardLocalRootLifts.N F A.zeta12 A.primitive_zeta12 (Sum.inl w) x) := by
  change KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w)
    (KPLocalCover.sectionMap F A.zeta12 A.primitive_zeta12 (Sum.inl w)
      (Matrix.GeneralLinearGroup.map (coordinate A w).symm.toRingHom
        (upperUnipotent (coordinate A w x)))) = _
  apply congrArg (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w))
  apply congrArg (KPLocalCover.sectionMap F A.zeta12 A.primitive_zeta12 (Sum.inl w))
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upperUnipotent, KubotaRankTwo.n]

theorem standard_diagonal (y : (KPHilbert.Completion F (Sum.inl w))ˣ) :
    splitMatrix A w (diagonal (Units.map (coordinate A w).toMonoidHom y)) =
      KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w)
        (KPStandardLocalRootLifts.A F A.zeta12 A.primitive_zeta12 (Sum.inl w) y) := by
  change KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w)
    (KPLocalCover.sectionMap F A.zeta12 A.primitive_zeta12 (Sum.inl w)
      (Matrix.GeneralLinearGroup.map (coordinate A w).symm.toRingHom
        (diagonal (Units.map (coordinate A w).toMonoidHom y)))) = _
  apply congrArg (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inl w))
  apply congrArg (KPLocalCover.sectionMap F A.zeta12 A.primitive_zeta12 (Sum.inl w))
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [diagonal, KubotaRankTwo.d]

def compactLift : ComplexSU2 →* Group A w := (splitMatrix A w).comp complexSU2Embedding

@[simp] theorem compact_scalar_one (k : ComplexSU2) :
    centralCharacter A w (compactLift A w k) = 1 := centralCharacter_splitMatrix A w _

@[simp] theorem compact_matrix (k : ComplexSU2) :
    matrix A w (compactLift A w k) = Matrix.ProjGenLinGroup.mk (complexSU2Embedding k) :=
  matrix_splitMatrix A w _

end DedekindZetaZeroFree.KPReferenceChange.StandardComplexImage

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.OpenCellDistributionsAndDivergence
section








section

namespace DedekindZetaZeroFree.KPCplxOpenCellTranslationInvariance

open KPCplxCharacterHaar MeasureTheory Set
open scoped Distributions Convolution

theorem smooth_interval_primitive (f : ℝ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ t in a..x, f t) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨intervalIntegral.differentiable_integral_of_continuous hf.continuous, ?_⟩
  have hd : deriv (fun x => ∫ t in a..x, f t) = f := by
    funext x
    exact hf.continuous.deriv_integral f a x
  rw [hd]
  exact hf

theorem mean_zero_real_test_has_primitive
    (f : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ))
    (hf : ∫ t : ℝ, f t = 0) :
    ∃ g : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ),
      ∀ x, deriv (g : ℝ → ℂ) x = f x := by
  obtain ⟨R, hR, hbound⟩ := f.hasCompactSupport.isBounded.subset_ball_lt 0 0
  have hz (x : ℝ) (hx : x ≤ -R ∨ R ≤ x) : f x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hbound hmem
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hb
    rcases hx with hx | hx <;> linarith
  let p : ℝ → ℂ := fun x => ∫ t in (-R)..x, f t
  have hpzero (x : ℝ) (hx : x ∉ Icc (-R) R) : p x = 0 := by
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · dsimp [p]
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with t ht
      simp only [uIoc_of_ge (le_of_lt hx), mem_Ioc] at ht
      exact hz t (Or.inl ht.2)
    · dsimp [p]
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ x)]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact hf
      · intro t ht
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with ht | ht
        · exact hz t (Or.inl ht)
        · exact hz t (Or.inr (by linarith))
  let g : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) :=
    ⟨p, smooth_interval_primitive f f.contDiff (-R),
      (HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-R) R)) hpzero),
      by simp⟩
  refine ⟨g, ?_⟩
  intro x
  exact f.continuous.deriv_integral f (-R) x

 theorem smooth_fiber_convolution (F : ℝ × ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (R : ℝ)
    (hzero : ∀ x y, x ∉ Icc (-R) R → F (x,y) = 0)
    (u : ℝ → ℝ) (hu : LocallyIntegrable u volume) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ∫ t : ℝ, u t • F (p.1-t,p.2)) := by
  let g : (ℝ × ℝ) → ℝ → ℂ := fun p t => F (t,p.2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => g q.1 q.2) :=
    hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hc := contDiffOn_convolution_right_with_param_comp
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    (s := (univ : Set (ℝ × ℝ))) (v := fun p : ℝ × ℝ => p.1)
    contDiff_fst.contDiffOn isOpen_univ isCompact_Icc
    (g := g) (k := Icc (-R) R) (fun p t _ ht => hzero t p.2 ht) hu
    (by convert hg.contDiffOn using 1
        · funext q
          rcases q with ⟨p,t⟩
          rfl)
  simpa [convolution_def, g, contDiffOn_univ] using hc

 theorem smooth_fiber_integral (F : ℝ × ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (R : ℝ)
    (hzero : ∀ x y, x ∉ Icc (-R) R → F (x,y) = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => ∫ t : ℝ, F (t,y)) := by
  have hc := smooth_fiber_convolution F hF R hzero (fun _ => 1)
    (locallyIntegrable_const (1 : ℝ))
  have hc' := hc.comp (contDiff_const.prodMk contDiff_id :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => ((0 : ℝ), y)))
  have heq : (fun y : ℝ => ∫ t : ℝ, (1 : ℝ) • F (0-t,y)) =
      (fun y : ℝ => ∫ t : ℝ, F (t,y)) := by
    funext y
    simp only [zero_sub, one_smul]
    exact integral_neg_eq_self (fun t : ℝ => F (t,y)) volume
  simpa only [Function.comp_def, heq] using hc'

 theorem smooth_fiber_lower_integral (F : ℝ × ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (R : ℝ)
    (hzero : ∀ x y, x ∉ Icc (-R) R → F (x,y) = 0) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ∫ t in Iio p.1, F (t,p.2)) := by
  classical
  have hc := smooth_fiber_convolution F hF R hzero
    ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)))
    ((locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi)
  have heq : (fun p : ℝ × ℝ => ∫ t : ℝ,
      (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) t • F (p.1-t,p.2)) =
      (fun p : ℝ × ℝ => ∫ t in Iio p.1, F (t,p.2)) := by
    funext p
    rw [← integral_indicator measurableSet_Iio]
    rw [← integral_sub_left_eq_self
      ((Iio p.1).indicator (fun t : ℝ => F (t,p.2))) volume p.1]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : 0 < t
    · simp [ht, show p.1 - t < p.1 by linarith]
    · simp [ht, show ¬ p.1 - t < p.1 by linarith]
  rw [← heq]
  exact hc

 theorem hasDerivAt_lower_integral (f : ℝ → ℂ) (hf : Continuous f)
    (hfi : Integrable f) (x : ℝ) :
    HasDerivAt (fun s => ∫ t in Iio s, f t) (f x) x := by
  have heq : (fun s => ∫ t in Iio s, f t) =
      (fun s => (∫ t in (0 : ℝ)..s, f t) + ∫ t in Iic (0 : ℝ), f t) := by
    funext s
    rw [← integral_Iic_eq_integral_Iio]
    rw [← intervalIntegral.integral_Iic_sub_Iic hfi.integrableOn hfi.integrableOn]
    abel
  rw [heq]
  have hd := (intervalIntegral.differentiable_integral_of_continuous (a := 0) hf x).hasDerivAt
  rw [hf.deriv_integral f 0 x] at hd
  exact hd.add_const _

 theorem compactSupport_fiber_lower_integral (F : ℝ × ℝ → ℂ) (R : ℝ)
    (hzero : ∀ x y, x ∉ Icc (-R) R ∨ y ∉ Icc (-R) R → F (x,y) = 0)
    (hmean : ∀ y, ∫ t : ℝ, F (t,y) = 0) :
    HasCompactSupport (fun p : ℝ × ℝ => ∫ t in Iio p.1, F (t,p.2)) := by
  apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-R) R ×ˢ Icc (-R) R))
  intro p hp
  simp only [mem_prod, not_and_or] at hp
  rcases hp with hx | hy
  · simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      apply hzero t p.2
      left
      simp only [mem_Icc, not_and_or, not_le]
      exact Or.inl (by have := ht; simp only [mem_Iio] at this; linarith)
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact hmean p.2
      · intro t ht
        apply hzero t p.2
        left
        simp only [mem_Iio, not_lt] at ht
        simp only [mem_Icc, not_and_or, not_le]
        exact Or.inr (by linarith)
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro t _
    exact hzero t p.2 (Or.inr hy)

 theorem horizontal_mean_zero_has_primitive (F : ℝ × ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (R : ℝ)
    (hzero : ∀ x y, x ∉ Icc (-R) R ∨ y ∉ Icc (-R) R → F (x,y) = 0)
    (hmean : ∀ y, ∫ t : ℝ, F (t,y) = 0) :
    ∃ g : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ), ∀ z : ℂ,
      (TestFunction.lineDerivCLM ℂ (1 : ℂ) g :
        𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) z = F (z.re,z.im) := by
  let P : ℝ × ℝ → ℂ := fun p => ∫ t in Iio p.1, F (t,p.2)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    smooth_fiber_lower_integral F hF R (fun x y hx => hzero x y (Or.inl hx))
  have hPc : HasCompactSupport P := compactSupport_fiber_lower_integral F R hzero hmean
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (P ∘ Complex.equivRealProdCLM) :=
    hP.comp Complex.equivRealProdCLM.contDiff
  have hQc : HasCompactSupport (P ∘ Complex.equivRealProdCLM) :=
    hPc.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph
  let g : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) :=
    ⟨P ∘ Complex.equivRealProdCLM, hQ, hQc, subset_univ _⟩
  refine ⟨g, ?_⟩
  intro z
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  have hs (y : ℝ) : HasCompactSupport (fun t : ℝ => F (t,y)) := by
    apply HasCompactSupport.intro isCompact_Icc
    intro t ht
    exact hzero t y (Or.inl ht)
  have hc (y : ℝ) : Continuous (fun t : ℝ => F (t,y)) :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hd := hasDerivAt_lower_integral (fun t => F (t,z.im)) (hc z.im)
    ((hc z.im).integrable_of_hasCompactSupport (hs z.im)) z.re
  have hd' := (by simpa using hd :
    HasDerivAt (fun s => ∫ t in Iio s, F (t,z.im)) (F (z.re,z.im)) (z.re + id 0)).scomp
    0 ((hasDerivAt_id (0 : ℝ)).const_add z.re)
  have heq : (fun t : ℝ => g (z + t • (1 : ℂ))) =
      (fun t : ℝ => ∫ s in Iio (z.re + t), F (s,z.im)) := by
    funext t
    change (∫ s in Iio (z + t • (1 : ℂ)).re, F (s,(z+t • (1 : ℂ)).im)) = _
    simp
  rw [lineDeriv, heq]
  simpa only [Function.comp_def, add_zero, one_smul] using hd'.deriv

theorem mean_zero_is_divergence
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ))
    (hφ : ∫ x : ℂ, φ x ∂euclideanArea = 0) :
    ∃ g h : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ),
      φ = (TestFunction.lineDerivCLM ℂ (1 : ℂ) g :
        𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) +
        (TestFunction.lineDerivCLM ℂ Complex.I h :
          𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) := by
  let F : ℝ × ℝ → ℂ := φ ∘ Complex.equivRealProdCLM.symm
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := φ.contDiff.comp
    Complex.equivRealProdCLM.symm.contDiff
  have hFc : HasCompactSupport F := φ.hasCompactSupport.comp_homeomorph
    Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨R₀, hR₀, hbound⟩ := hFc.isBounded.subset_ball_lt 0 0
  let R : ℝ := max R₀ 2
  have hzero (x y : ℝ) (h : x ∉ Icc (-R) R ∨ y ∉ Icc (-R) R) : F (x,y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hb := hbound hm
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      max_lt_iff, abs_lt] at hb
    have hle : R₀ ≤ R := le_max_left _ _
    rcases h with hx | hy
    · simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx <;> linarith
    · simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with hy | hy <;> linarith
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ρ : ℝ → ℂ := fun x => (b.normed volume x : ℂ)
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  have hρc : HasCompactSupport ρ := b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hρint : ∫ x : ℝ, ρ x = 1 := by
    change (∫ x : ℝ, (b.normed volume x : ℂ)) = 1
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  have hρzero (x : ℝ) (hx : x ∉ Icc (-R) R) : ρ x = 0 := by
    have hd : 2 ≤ dist x 0 := by
      simp only [dist_zero_right, Real.norm_eq_abs]
      simp only [mem_Icc, not_and_or, not_le] at hx
      have hle : 2 ≤ R := le_max_right _ _
      rcases hx with hx | hx
      · exact le_trans hle (le_trans (by linarith : R ≤ -x) (neg_le_abs x))
      · exact le_trans hle (le_trans hx.le (le_abs_self x))
    simp [ρ, ContDiffBump.normed, b.zero_of_le_dist hd]
  let m : ℝ → ℂ := fun y => ∫ t : ℝ, F (t,y)
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := smooth_fiber_integral F hF R
    (fun x y hx => hzero x y (Or.inl hx))
  have hmzero (y : ℝ) (hy : y ∉ Icc (-R) R) : m y = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with t
    exact hzero t y (Or.inr hy)
  have hmc : HasCompactSupport m := HasCompactSupport.intro isCompact_Icc hmzero
  have hFi : Integrable F (volume.prod volume) :=
    hF.continuous.integrable_of_hasCompactSupport hFc
  have hmint : ∫ y : ℝ, m y = 0 := by
    rw [← integral_prod_symm F hFi]
    have heq := Complex.volume_preserving_equiv_real_prod.integral_comp' F
    have heq' : (∫ z : ℂ, φ z ∂euclideanArea) = ∫ p : ℝ × ℝ, F p := by
      simpa [F, euclideanArea, Complex.equivRealProdCLM_symm_apply] using heq
    exact heq'.symm.trans hφ
  let mt : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) := ⟨m, hm, hmc, subset_univ _⟩
  obtain ⟨k, hk⟩ := mean_zero_real_test_has_primitive mt hmint
  let A : ℝ × ℝ → ℂ := fun p => F p - ρ p.1 * m p.2
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := hF.sub
    ((hρ.comp contDiff_fst).mul (hm.comp contDiff_snd))
  have hAzero (x y : ℝ) (h : x ∉ Icc (-R) R ∨ y ∉ Icc (-R) R) : A (x,y) = 0 := by
    dsimp [A]
    rw [hzero x y h]
    rcases h with hx | hy
    · rw [hρzero x hx]; simp
    · rw [hmzero y hy]; simp
  have hAmean (y : ℝ) : ∫ t : ℝ, A (t,y) = 0 := by
    have hslice : HasCompactSupport (fun t : ℝ => F (t,y)) :=
      HasCompactSupport.intro isCompact_Icc (fun t ht => hzero t y (Or.inl ht))
    have hcont : Continuous (fun t : ℝ => F (t,y)) :=
      hF.continuous.comp (continuous_id.prodMk continuous_const)
    have hi : Integrable (fun t : ℝ => ρ t * m y) :=
      (hρ.continuous.integrable_of_hasCompactSupport hρc).mul_const _
    dsimp [A]
    rw [integral_sub (hcont.integrable_of_hasCompactSupport hslice) hi,
      integral_mul_const, hρint, one_mul]
    exact sub_self _
  obtain ⟨g, hg⟩ := horizontal_mean_zero_has_primitive A hA R hAzero hAmean
  let H : ℝ × ℝ → ℂ := fun p => ρ p.1 * k p.2
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    (hρ.comp contDiff_fst).mul (k.contDiff.comp contDiff_snd)
  have hHc : HasCompactSupport H := by
    apply HasCompactSupport.intro (hρc.prod k.hasCompactSupport)
    intro p hp
    simp only [mem_prod, not_and_or] at hp
    dsimp [H]
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  let h : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) :=
    ⟨H ∘ Complex.equivRealProdCLM, hH.comp Complex.equivRealProdCLM.contDiff,
      hHc.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph, subset_univ _⟩
  refine ⟨g, h, ?_⟩
  ext z
  change φ z = ((TestFunction.lineDerivCLM ℂ 1) g) z +
    ((TestFunction.lineDerivCLM ℂ Complex.I) h) z
  rw [hg]
  have hh : (TestFunction.lineDerivCLM ℂ Complex.I h :
      𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) z = ρ z.re * m z.im := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp), lineDeriv]
    have heq : (fun t : ℝ => h (z + t • Complex.I)) =
        (fun t : ℝ => ρ z.re * k (z.im + t)) := by
      funext t
      change ρ (z + t • Complex.I).re * k (z + t • Complex.I).im = _
      simp
    rw [heq]
    have hd := ((k.contDiff.differentiable (by simp) z.im).hasDerivAt)
    rw [hk] at hd
    have hd0 : HasDerivAt (k : ℝ → ℂ) (mt z.im) (z.im + id 0) := by
      simpa using hd
    have hd' := hd0.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_add z.im)
    simpa [Function.comp_def, mt] using (hd'.const_mul (ρ z.re)).deriv
  rw [hh]
  change φ z = F (z.re,z.im) - ρ z.re * m z.im + ρ z.re * m z.im
  simp [F, Complex.equivRealProdCLM_symm_apply]

end DedekindZetaZeroFree.KPCplxOpenCellTranslationInvariance

end

section

namespace DedekindZetaZeroFree.KPCplxOpenCellTranslationInvariance

open KPCplxCharacterHaar MeasureTheory
open scoped Distributions

theorem exists_integral_one_test :
    ∃ ρ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ),
      ∫ x : ℂ, ρ x ∂euclideanArea = 1 := by
  haveI : euclideanArea.IsAddHaarMeasure := by
    unfold euclideanArea
    infer_instance
  haveI : euclideanArea.IsOpenPosMeasure := by
    unfold euclideanArea
    infer_instance
  let f : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hg : ∫ x : ℂ, f.normed euclideanArea x ∂euclideanArea = 1 := f.integral_normed
  let ρ0 : ℂ → ℂ := fun x => (f.normed euclideanArea x : ℂ)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) ρ0 := Complex.ofRealCLM.contDiff.comp f.contDiff_normed
  have hcs : HasCompactSupport ρ0 :=
    HasCompactSupport.comp_left f.hasCompactSupport_normed Complex.ofReal_zero
  refine ⟨⟨ρ0, hcd, hcs, Set.subset_univ _⟩, ?_⟩
  change ∫ x : ℂ, (f.normed euclideanArea x : ℂ) ∂euclideanArea = 1
  rw [integral_complex_ofReal, hg, Complex.ofReal_one]

end DedekindZetaZeroFree.KPCplxOpenCellTranslationInvariance

end

section

namespace DedekindZetaZeroFree.KPCplxOpenCellTranslationInvariance

open KPCplxPrincipalSeriesCharts Set Filter TopologicalSpace
open scoped Distributions Topology ContDiff

private theorem compact_derivative_bound (f : ℂ → ℂ) (U A : Set ℂ)
    (hU : IsOpen U) (hA : IsCompact A) (hAU : A ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ A, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hc : ContinuousOn (fun x => ∑ i ∈ Finset.range (n+1),
      ‖iteratedFDeriv ℝ i f x‖) A := by
    apply continuousOn_finsetSum
    intro i hi
    exact ((ContinuousOn.continuousOn_iteratedFDeriv hf hU (by simp)).norm).mono hAU
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn hc
  refine ⟨max 1 C, le_max_left _ _, fun i hi x hx => ?_⟩
  calc
    ‖iteratedFDeriv ℝ i f x‖ ≤ ∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ j f x‖ :=
      Finset.single_le_sum (fun j hj => norm_nonneg (iteratedFDeriv ℝ j f x)) (show i ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    _ ≤ C := (Real.le_norm_self _).trans (hC x hx)
    _ ≤ max 1 C := le_max_right _ _

private theorem infinity_zero_near (s : ℝ)
    (E : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) →ₗ[ℂ] PrincipalSeries s)
    (hE : ∀ φ, openCoordinate (E φ) = φ)
    (K : Compacts ℂ) (R : ℝ) (hR : 0 < R)
    (hK : (K : Set ℂ) ⊆ Metric.ball 0 R)
    (φ : 𝓓_{K}(ℂ, ℂ)) :
    ∀ u, ‖u‖ < R⁻¹ → infinityCoordinate (E (TestFunction.ofSupportedIn (show (K : Set ℂ) ⊆ ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) from Set.subset_univ _) φ)) u = 0 := by
  let ψ := TestFunction.ofSupportedIn (show (K : Set ℂ) ⊆ ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) from Set.subset_univ _) φ
  have hz : ∀ u, u ≠ 0 → ‖u‖ < R⁻¹ → infinityCoordinate (E ψ) u = 0 := by
    intro u hu hnorm
    rw [coordinate_transition s (E ψ) u hu, hE]
    have hnot : u⁻¹ ∉ (K : Set ℂ) := by
      intro hin
      have hb : ‖u⁻¹‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hK hin
      rw [norm_inv] at hb
      have := (lt_inv_comm₀ (norm_pos_iff.mpr hu) hR).mp hnorm
      linarith
    change (transitionWeight s u : ℂ) * φ u⁻¹ = 0
    simp [φ.zero_on_compl hnot]
  intro u hu
  by_cases h : u = 0
  · subst u
    have heq : infinityCoordinate (E ψ) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hR))] with u hu huR
      exact hz u (by simpa using hu) (by simpa [Metric.mem_ball, dist_zero_right] using huR)
    exact tendsto_nhds_unique ((E ψ).2.2.2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.Tendsto.congr' heq.symm tendsto_const_nhds)
  · exact hz u h hu

private theorem weighted_comp_bound (s : ℝ) (K : Compacts ℂ) (r : ℝ) (hr : 0 < r)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓_{K}(ℂ, ℂ), ∀ u : ℂ,
      u ∈ Metric.closedBall 0 1 → r ≤ ‖u‖ →
      ‖iteratedFDeriv ℝ n (fun v => (transitionWeight s v : ℂ) * φ v⁻¹) u‖ ≤
        C * (ContDiffMapSupportedIn.supSeminorm ℂ ℂ ℂ ⊤ K n) φ := by
  let U : Set ℂ := {0}ᶜ
  let A : Set ℂ := Metric.closedBall 0 1 ∩ {u : ℂ | r ≤ ‖u‖}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hA : IsCompact A := (isCompact_closedBall (0 : ℂ) 1).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hAU : A ⊆ U := by
    intro u hu
    have : u ≠ 0 := by
      intro h
      have ht := hu.2
      simp only [Set.mem_setOf_eq, h, norm_zero] at ht
      linarith
    simpa [U] using this
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℂ => (transitionWeight s v : ℂ)) U := by
    intro u hu
    have hu0 : u ≠ 0 := by simpa [U] using hu
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp u
      ((contDiffAt_norm ℂ hu0).rpow_const_of_ne (norm_ne_zero_iff.mpr hu0))).contDiffWithinAt
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℂ => v⁻¹) U := by
    intro u hu
    exact (contDiffAt_inv ℝ (by simpa [U] using hu)).contDiffWithinAt
  obtain ⟨B, hB, hb⟩ := compact_derivative_bound _ U A hU hA hAU hw n
  obtain ⟨D, hD, hd⟩ := compact_derivative_bound _ U A hU hA hAU hv n
  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B * ((n-i).factorial * D ^ (n-i)),
    by positivity, fun φ u hu hur => ?_⟩
  have huA : u ∈ A := ⟨hu, hur⟩
  have huU := hAU huA
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) ((φ : ℂ → ℂ) ∘ (fun v : ℂ => v⁻¹)) U :=
    φ.contDiff.comp_contDiffOn hv
  have hn : (n : ℕ∞ω) ≤ (⊤ : ℕ∞) := by simp
  have heq (i : ℕ) (f : ℂ → ℂ) :
      iteratedFDerivWithin ℝ i f U u = iteratedFDeriv ℝ i f u :=
    iteratedFDerivWithin_of_isOpen i hU huU
  calc
    ‖iteratedFDeriv ℝ n (fun v => (transitionWeight s v : ℂ) * φ v⁻¹) u‖
      ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun v : ℂ => (transitionWeight s v : ℂ)) u‖ *
        ‖iteratedFDeriv ℝ (n-i) ((φ : ℂ → ℂ) ∘ (fun v : ℂ => v⁻¹)) u‖ := by
          simpa only [heq, Function.comp_apply] using norm_iteratedFDerivWithin_mul_le hw hφ
            hU.uniqueDiffOn huU hn
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B *
        (((n-i).factorial : ℝ) * ((ContDiffMapSupportedIn.supSeminorm ℂ ℂ ℂ ⊤ K n) φ) * D^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa using Finset.mem_range_succ_iff.mp hi
      have hc : ‖iteratedFDeriv ℝ (n-i) ((φ : ℂ → ℂ) ∘ (fun v : ℂ => v⁻¹)) u‖ ≤
          (n-i).factorial * ((ContDiffMapSupportedIn.supSeminorm ℂ ℂ ℂ ⊤ K n) φ) * D ^ (n-i) := by
        have h := norm_iteratedFDerivWithin_comp_le (n := n-i)
          (C := (ContDiffMapSupportedIn.supSeminorm ℂ ℂ ℂ ⊤ K n) φ) (D := D)
          φ.contDiff.contDiffOn hv (by simp)
          uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) huU
          (fun j hj => ?_) (fun j hj1 hj => ?_)
        · simpa only [iteratedFDerivWithin_univ, heq] using h
        · rw [iteratedFDerivWithin_univ]
          exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
            (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr (hj.trans (Nat.sub_le _ _))))
        · rw [heq]
          exact (hd j (hj.trans (Nat.sub_le _ _)) u huA).trans (le_self_pow₀ hD (by omega))
      gcongr
      exact hb i hin u huA
    _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring

private theorem fixed_support_bound (s : ℝ)
    (E : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) →ₗ[ℂ] PrincipalSeries s)
    (hE : ∀ φ, openCoordinate (E φ) = φ)
    (K : Compacts ℂ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓_{K}(ℂ, ℂ),
      chartSeminorm s n (E (TestFunction.ofSupportedIn (Set.subset_univ _) φ)) ≤
        C * (ContDiffMapSupportedIn.supSeminorm ℂ ℂ ℂ ⊤ K n) φ := by
  obtain ⟨R, hR, hK⟩ := K.isCompact.isBounded.subset_ball_lt 0 (0 : ℂ)
  obtain ⟨C, hC, hb⟩ := weighted_comp_bound s K R⁻¹ (inv_pos.mpr hR) n
  refine ⟨max 1 C, le_trans zero_le_one (le_max_left _ _), fun φ => ?_⟩
  let ψ := TestFunction.ofSupportedIn (show (K : Set ℂ) ⊆ ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) from Set.subset_univ _) φ
  let P := (ContDiffMapSupportedIn.supSeminorm ℂ ℂ ℂ ⊤ K n) φ
  have hP : 0 ≤ P := apply_nonneg _ φ
  have hopen : ∀ x : ℂ, ‖iteratedFDeriv ℝ n (openCoordinate (E ψ)) x‖ ≤ max 1 C * P := by
    intro x
    rw [hE]
    change ‖iteratedFDeriv ℝ n φ x‖ ≤ max 1 C * P
    calc
      _ ≤ P := (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr le_rfl))
      _ = 1 * P := (one_mul P).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hP
  have hinf : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ n (infinityCoordinate (E ψ)) u‖ ≤ max 1 C * P := by
    intro u hu
    by_cases hur : ‖u‖ < R⁻¹
    · have hz := infinity_zero_near s E hE K R hR hK φ
      have heq : infinityCoordinate (E ψ) =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
        filter_upwards [((isOpen_lt continuous_norm continuous_const).mem_nhds hur)] with v hv
        exact hz v hv
      rw [(heq.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hP
    · have hu0 : u ≠ 0 := by intro h; simp [h] at hur; linarith [inv_pos.mpr hR]
      have heq : infinityCoordinate (E ψ) =ᶠ[𝓝 u]
          fun v => (transitionWeight s v : ℂ) * φ v⁻¹ := by
        filter_upwards [eventually_ne_nhds hu0] with v hv
        rw [coordinate_transition s (E ψ) v hv, hE]
        rfl
      rw [(heq.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
      exact (hb φ u hu (le_of_not_gt hur)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hP)
  change max (sSup _) (sSup _) ≤ max 1 C * P
  apply max_le
  · apply csSup_le
    · exact (Metric.nonempty_closedBall.mpr zero_le_one).image _
    · rintro _ ⟨x, hx, rfl⟩; exact hopen x
  · apply csSup_le
    · exact (Metric.nonempty_closedBall.mpr zero_le_one).image _
    · rintro _ ⟨u, hu, rfl⟩; exact hinf u hu

theorem affine_extension_continuous (s : ℝ)
    (E : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) →ₗ[ℂ] PrincipalSeries s)
    (hE : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ),
      openCoordinate (E φ) = φ) :
    Continuous E := by
  have hs : WithSeminorms (chartSeminorm s) := ⟨rfl⟩
  letI : ContinuousSMul ℂ (PrincipalSeries s) := hs.continuousSMul
  letI : ContinuousSMul ℝ (PrincipalSeries s) := IsScalarTower.continuousSMul ℂ
  letI : LocallyConvexSpace ℝ (PrincipalSeries s) := principalSeries_locallyConvex s
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  let F := E.comp (TestFunction.ofSupportedInCLM ℂ hK).toLinearMap
  apply hs.continuous_of_continuous_comp F
  intro n
  obtain ⟨C, hC, hb⟩ := fixed_support_bound s E hE K n
  apply Seminorm.continuous_of_le (q := C.toNNReal • ContDiffMapSupportedIn.supSeminorm ℂ ℂ ℂ ⊤ K n)
    ((ContDiffMapSupportedIn.withSeminorms' ℂ ℂ ℂ ⊤ K).continuous_seminorm n |>.const_smul C.toNNReal)
  intro φ
  simp only [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal C hC]
  change chartSeminorm s n (E (TestFunction.ofSupportedIn hK φ)) ≤ _
  exact hb φ

end DedekindZetaZeroFree.KPCplxOpenCellTranslationInvariance

end

section

namespace DedekindZetaZeroFree.KPCplxOpenCellDistributions

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxJacquetFunctional
  KPCplxClosedCellJets MeasureTheory
open scoped Distributions ContDiff Topology

abbrev OpenCellTestFunction := 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)

noncomputable def translateTestFunction (t : ℂ)
    (φ : OpenCellTestFunction) : OpenCellTestFunction where
  toFun x := φ (x + t)
  contDiff' := φ.contDiff.comp (contDiff_id.add contDiff_const)
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight t)
  tsupport_subset' := by simp

@[simp] theorem translateTestFunction_apply (t x : ℂ) (φ : OpenCellTestFunction) :
    translateTestFunction t φ x = φ (x + t) := rfl

theorem supportedAwayInfinity_iff_hasCompactSupport (s : ℝ) (f : PrincipalSeries s) :
    SupportedAwayInfinity s f ↔ HasCompactSupport (openCoordinate f) := by
  constructor
  · rintro ⟨ε, hε, hf⟩
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ε⁻¹)
    intro x hx
    have hnorm : ε⁻¹ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : x ≠ 0 := by
      intro h
      have : ε⁻¹ < 0 := by simpa only [h, norm_zero] using hnorm
      exact (not_lt_of_ge (le_of_lt (inv_pos.mpr hε))) this
    have hinv : ‖x⁻¹‖ < ε := by
      rw [norm_inv]
      exact (inv_lt_comm₀ (norm_pos_iff.mpr hx0) hε).mpr hnorm
    have hweight : (transitionWeight s x⁻¹ : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero hx0)) _).ne'
    have h := hf x⁻¹ hinv
    rw [coordinate_transition s f x⁻¹ (inv_ne_zero hx0), inv_inv] at h
    exact (mul_eq_zero.mp h).resolve_left hweight
  · intro hf
    obtain ⟨R, hR, hbound⟩ := hf.exists_pos_le_norm
    have hz : ∀ u : ℂ, u ≠ 0 → ‖u‖ < R⁻¹ → infinityCoordinate f u = 0 := by
      intro u hu hnorm
      rw [coordinate_transition s f u hu, hbound u⁻¹, mul_zero]
      rw [norm_inv]
      exact le_of_lt ((lt_inv_comm₀ (norm_pos_iff.mpr hu) hR).mp hnorm)
    refine ⟨R⁻¹, inv_pos.mpr hR, fun u hu => ?_⟩
    by_cases hu0 : u = 0
    · subst u
      have heq : infinityCoordinate f =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => (0 : ℂ) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hR))] with u hu huR
        exact hz u (by simpa using hu) (by simpa [Metric.mem_ball, dist_zero_right] using huR)
      exact tendsto_nhds_unique (f.2.2.2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.Tendsto.congr' heq.symm tendsto_const_nhds)
    · exact hz u hu0 hu

theorem testFunction_extendsSmoothly (s : ℝ) (φ : OpenCellTestFunction) :
    ExtendsSmoothly s φ := by
  obtain ⟨R, hR, hbound⟩ := φ.hasCompactSupport.exists_pos_le_norm
  let H : ℂ → ℂ := fun u => if u = 0 then 0 else (transitionWeight s u : ℂ) * φ u⁻¹
  have hzero : ∀ u : ℂ, ‖u‖ < R⁻¹ → H u = 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst u
      simp [H, transitionWeight]
    · simp only [H, if_neg hu0]
      rw [hbound u⁻¹, mul_zero]
      rw [norm_inv]
      exact le_of_lt ((lt_inv_comm₀ (norm_pos_iff.mpr hu0) hR).mp hu)
  refine ⟨φ.contDiff, H, contDiff_iff_contDiffAt.mpr (fun u => ?_),
    fun u hu => by simp only [H, if_neg hu]⟩
  by_cases hu : u = 0
  · subst u
    apply contDiffAt_const.congr_of_eventuallyEq
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨R⁻¹, inv_pos.mpr hR, fun u hu => ?_⟩
    exact hzero u (by simpa only [dist_zero_right] using hu)
  · have hw : ContDiffAt ℝ ∞ (fun u : ℂ => (transitionWeight s u : ℂ)) u := by
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp u
        ((contDiffAt_norm ℂ hu).rpow_const_of_ne (norm_ne_zero_iff.mpr hu))
    apply (hw.mul (φ.contDiff.contDiffAt.comp u (contDiffAt_inv ℝ hu))).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hu] with v hv
    simp only [H, if_neg hv, Function.comp_apply]

noncomputable def testFunctionSection (s : ℝ) (φ : OpenCellTestFunction) : PrincipalSeries s :=
  Classical.choose ((openCoordinate_range s φ).mpr (testFunction_extendsSmoothly s φ))

@[simp] theorem testFunctionSection_coordinate (s : ℝ) (φ : OpenCellTestFunction) :
    openCoordinate (testFunctionSection s φ) = φ :=
  Classical.choose_spec ((openCoordinate_range s φ).mpr (testFunction_extendsSmoothly s φ))

noncomputable def testFunctionSectionLinear (s : ℝ) :
    OpenCellTestFunction →ₗ[ℂ] PrincipalSeries s where
  toFun := testFunctionSection s
  map_add' φ χ := by
    apply openCoordinate_injective s
    funext x
    change openCoordinate (testFunctionSection s (φ + χ)) x =
      openCoordinate (testFunctionSection s φ) x + openCoordinate (testFunctionSection s χ) x
    simp only [testFunctionSection_coordinate]
    rfl
  map_smul' c φ := by
    apply openCoordinate_injective s
    funext x
    change openCoordinate (testFunctionSection s (c • φ)) x =
      c * openCoordinate (testFunctionSection s φ) x
    simp only [testFunctionSection_coordinate]
    rfl

private theorem upperUnipotent_add (x t : ℂ) :
    upperUnipotent x * upperUnipotent t = upperUnipotent (x + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipotent] <;> ring

theorem testFunctionSection_translate (s : ℝ) (t : ℂ) (φ : OpenCellTestFunction) :
    testFunctionSection s (translateTestFunction t φ) =
      KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) (testFunctionSection s φ) := by
  apply openCoordinate_injective s
  funext x
  change openCoordinate (testFunctionSection s (translateTestFunction t φ)) x =
    testFunctionSection s φ ((weyl * upperUnipotent x) * upperUnipotent t)
  rw [testFunctionSection_coordinate]
  change φ (x + t) = testFunctionSection s φ ((weyl * upperUnipotent x) * upperUnipotent t)
  rw [mul_assoc, upperUnipotent_add]
  exact (congrFun (testFunctionSection_coordinate s φ) (x + t)).symm

theorem translation_invariant_distribution (D : OpenCellTestFunction →L[ℂ] ℂ)
    (hD : ∀ (t : ℂ) (φ : OpenCellTestFunction), D (translateTestFunction t φ) = D φ) :
    ∃ a : ℂ, ∀ φ : OpenCellTestFunction,
      D φ = a * ∫ x : ℂ, φ x ∂euclideanArea := by
  have hpoint : ∀ (t : ℂ) (φ χ : OpenCellTestFunction),
      (∀ x : ℂ, χ x = φ (x + t)) → D χ = D φ := by
    intro t φ χ hχ
    have heq : χ = translateTestFunction t φ := by
      apply TestFunction.ext
      intro x
      exact hχ x
    rw [heq]
    exact hD t φ
  obtain ⟨ρ, hρ⟩ := KPCplxOpenCellTranslationInvariance.exists_integral_one_test
  refine ⟨D ρ, fun φ => ?_⟩
  have hintφ : Integrable (fun x : ℂ => φ x) euclideanArea := by
    change Integrable (fun x : ℂ => φ x) (volume : Measure ℂ)
    exact φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hintρ : Integrable (fun x : ℂ => ρ x) euclideanArea := by
    change Integrable (fun x : ℂ => ρ x) (volume : Measure ℂ)
    exact ρ.contDiff.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport
  let ψ : OpenCellTestFunction := φ - (∫ x : ℂ, φ x ∂euclideanArea) • ρ
  have hzero : ∫ x : ℂ, ψ x ∂euclideanArea = 0 := by
    change ∫ x : ℂ, (φ x - (∫ x : ℂ, φ x ∂euclideanArea) * ρ x) ∂euclideanArea = 0
    rw [integral_sub hintφ (hintρ.const_mul _), integral_const_mul, hρ]
    ring
  obtain ⟨g, h, hψ⟩ := KPCplxOpenCellTranslationInvariance.mean_zero_is_divergence ψ hzero
  have hDψ : D ψ = 0 := by
    rw [hψ, map_add,
      KPCplxOpenCellTranslationInvariance.invariant_annihilates_directional_derivatives
        D hpoint (1 : ℂ) g,
      KPCplxOpenCellTranslationInvariance.invariant_annihilates_directional_derivatives
        D hpoint Complex.I h, add_zero]
  have hψD : D ψ = D φ - (∫ x : ℂ, φ x ∂euclideanArea) * D ρ := by
    change D (φ - (∫ x : ℂ, φ x ∂euclideanArea) • ρ) = _
    rw [map_sub, map_smul]
    rfl
  rw [hψD] at hDψ
  simpa only [mul_comm] using sub_eq_zero.mp hDψ

private theorem character_contDiff (β : ℂ) :
    ContDiff ℝ ∞ (fun x : ℂ => (character β x : ℂ)) := by
  simp only [character, AddChar.coe_mk, Circle.coe_exp]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (Complex.reCLM.contDiff.comp (contDiff_const.mul contDiff_id))).mul contDiff_const)

theorem equivariant_test_distribution (β : ℂˣ)
    (D : OpenCellTestFunction →L[ℂ] ℂ)
    (hD : ∀ (t : ℂ) (φ : OpenCellTestFunction),
      D (translateTestFunction t φ) = (character (β : ℂ) t : ℂ) * D φ) :
    ∃ a : ℂ, ∀ φ : OpenCellTestFunction,
      D φ = a * ∫ x : ℂ, φ x * (character (β : ℂ) (-x) : ℂ) ∂characterHaar β := by
  let M : OpenCellTestFunction →L[ℂ] OpenCellTestFunction :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (character_contDiff (β : ℂ))
  have hM (φ : OpenCellTestFunction) (x : ℂ) : M φ x = φ x * (character (β : ℂ) x : ℂ) := rfl
  have hcancel (x : ℂ) : (character (β : ℂ) (-x) : ℂ) * (character (β : ℂ) x : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one]
  have htrans (t : ℂ) (φ : OpenCellTestFunction) :
      M (translateTestFunction t φ) =
        (character (β : ℂ) (-t) : ℂ) • translateTestFunction t (M φ) := by
    apply TestFunction.ext
    intro x
    change φ (x + t) * (character (β : ℂ) x : ℂ) =
      (character (β : ℂ) (-t) : ℂ) * (φ (x + t) * (character (β : ℂ) (x + t) : ℂ))
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]
    calc
      _ = φ (x + t) * (character (β : ℂ) x : ℂ) *
        ((character (β : ℂ) (-t) : ℂ) * (character (β : ℂ) t : ℂ)) := by rw [hcancel, mul_one]
      _ = _ := by ring
  obtain ⟨a, ha⟩ := translation_invariant_distribution (D.comp M) (by
    intro t φ
    change D (M (translateTestFunction t φ)) = D (M φ)
    rw [htrans, map_smul, hD]
    change (character (β : ℂ) (-t) : ℂ) * ((character (β : ℂ) t : ℂ) * D (M φ)) = _
    rw [← mul_assoc, hcancel, one_mul])
  let N : OpenCellTestFunction →L[ℂ] OpenCellTestFunction :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
      ((character_contDiff (β : ℂ)).comp contDiff_neg)
  have hN (φ : OpenCellTestFunction) (x : ℂ) : N φ x = φ x * (character (β : ℂ) (-x) : ℂ) := rfl
  have hMN (φ : OpenCellTestFunction) : M (N φ) = φ := by
    apply TestFunction.ext
    intro x
    rw [hM, hN, mul_assoc, hcancel, mul_one]
  have hscalePos : 0 < characterScale β / (2 * Real.pi) :=
    div_pos (characterScale_pos β) (mul_pos (by norm_num) Real.pi_pos)
  have hscale : ((characterScale β / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hscalePos.ne'
  refine ⟨a / ((characterScale β / (2 * Real.pi) : ℝ) : ℂ), fun φ => ?_⟩
  have h := ha (N φ)
  change D (M (N φ)) = a * ∫ x : ℂ, N φ x ∂euclideanArea at h
  rw [hMN] at h
  rw [h]
  simp only [characterHaar, integral_smul_measure, ENNReal.toReal_ofReal hscalePos.le,
    hN, Complex.real_smul]
  field_simp

theorem equivariant_functional_open_cell (β : ℂˣ)
    (L : PrincipalSeries positiveParameter →L[ℂ] ℂ)
    (hL : IsEigenDistribution positiveParameter (character (β : ℂ)) L) :
    ∃ a : ℂ,
      (∀ f : PrincipalSeries positiveParameter,
        SupportedAwayInfinity positiveParameter f →
          L f = a * jacquetFunctional β f) ∧
      SupportedAtInfinity positiveParameter (L - a • jacquetFunctional β) := by
  let E : OpenCellTestFunction →L[ℂ] PrincipalSeries positiveParameter :=
    ⟨testFunctionSectionLinear positiveParameter,
      KPCplxOpenCellTranslationInvariance.affine_extension_continuous positiveParameter
        (testFunctionSectionLinear positiveParameter)
        (testFunctionSection_coordinate positiveParameter)⟩
  have hE (φ : OpenCellTestFunction) : E φ = testFunctionSection positiveParameter φ := rfl
  obtain ⟨a, ha⟩ := equivariant_test_distribution β (L.comp E) (by
    intro t φ
    change L (E (translateTestFunction t φ)) = (character (β : ℂ) t : ℂ) * L (E φ)
    rw [hE, hE, testFunctionSection_translate]
    exact hL t (testFunctionSection positiveParameter φ))
  have hprescribed : ∀ f : PrincipalSeries positiveParameter,
      SupportedAwayInfinity positiveParameter f → L f = a * jacquetFunctional β f := by
    intro f hf
    let φ : OpenCellTestFunction :=
      { toFun := openCoordinate f
        contDiff' := f.2.2.1
        hasCompactSupport' :=
          (supportedAwayInfinity_iff_hasCompactSupport positiveParameter f).mp hf
        tsupport_subset' := by simp }
    have heq : E φ = f := by
      apply openCoordinate_injective positiveParameter
      change openCoordinate (E φ) = openCoordinate f
      rw [hE, testFunctionSection_coordinate]
      rfl
    have h := ha φ
    change L (E φ) = a * ∫ x : ℂ, φ x * (character (β : ℂ) (-x) : ℂ)
      ∂characterHaar β at h
    rw [heq] at h
    exact h
  refine ⟨a, hprescribed, ?_⟩
  intro f hf
  change L f - a * jacquetFunctional β f = 0
  rw [hprescribed f hf, sub_self]

end DedekindZetaZeroFree.KPCplxOpenCellDistributions

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CompactTailSupportAndFactorization
section






section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

open scoped commutatorElement
set_option maxRecDepth 4000

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

open KPGlobalTorusTensorFibers

private theorem raw_polarized_mem
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (b : RawEvaluationPoint F ζ hζ)
    (hb : ∀ q, (C.canonical q).heisenberg.π (b.t q) ∈ (C.polarization q).L) :
    b.g ∈ Q.H := by
  classical
  let B := KPGlobalProductPolarizationCharacter.B F ζ hζ P
  have hc : ∀ x ∈ B, Commute b.g x := by
    intro x hx
    obtain ⟨y, hy⟩ := KPGlobalProductPolarizationCharacter.B_has_raw_lift F ζ hζ P ⟨x, hx⟩
    obtain ⟨e, _, _, he⟩ := KPAdelicCoverRestrictedProduct.scalar_quotient_commutes_with_amalgamation F ζ hζ
    apply Subtype.ext
    apply e.injective
    change e (b.g.val * x.val) = e (x.val * b.g.val)
    rw [← b.global_lift, ← hy]
    simp only [← map_mul, he]
    congr 1
    apply RestrictedProduct.ext
    intro v
    change KPPGLLocalCover.coverQuotient F ζ hζ v (b.raw v * y.val v) =
      KPPGLLocalCover.coverQuotient F ζ hζ v (y.val v * b.raw v)
    rw [map_mul, map_mul]
    cases v with
    | inl w => rw [b.infinite_one, map_one, one_mul, mul_one]
    | inr q =>
      obtain ⟨k, hk⟩ := raw_local_polarization_lift F ζ hζ P T C y q
      rw [← b.local_lift, ← hk]
      exact congrArg Subtype.val (((C.canonical q).heisenberg.detects_commutation (b.t q) k.val).mpr
        ((C.polarization q).maximal.1 _ (hb q) _ k.property)).eq
  let D := Subgroup.closure ((B : Set _) ∪ {b.g})
  have hBD : B ≤ D := fun x hx => Subgroup.subset_closure (Or.inl hx)
  have hi : IsMulCommutative D := Subgroup.isMulCommutative_closure (by
    intro x hx y hy _
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (KPGlobalProductPolarizationCharacter.B_maximal_abelian F ζ hζ P).1 x hx y hy
    · rcases hy with rfl; exact (hc x hx).symm
    · rcases hx with rfl; exact hc y hy
    · rcases hx with rfl; rcases hy with rfl; exact Commute.refl _)
  letI := hi
  have hd : D = B := (KPGlobalProductPolarizationCharacter.B_maximal_abelian F ζ hζ P).2 D hBD
    (fun x hx y hy => setLike_mul_comm hx hy)
  rw [hQ.1]
  change b.g ∈ B
  rw [← hd]
  exact Subgroup.subset_closure (Or.inr rfl)

private theorem raw_character
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (b : RawEvaluationPoint F ζ hζ)
    (hb : ∀ q, (C.canonical q).heisenberg.π (b.t q) ∈ (C.polarization q).L) :
    (Q.character ⟨b.g, raw_polarized_mem F ζ hζ P T C Q hQ b hb⟩ : ℂ) =
      ∏ᶠ q, C.evaluation q (C.reference q) (b.t q) := by
  let h : Q.H := ⟨b.g, raw_polarized_mem F ζ hζ P T C Q hQ b hb⟩
  let x : KPGlobalProductPolarizationCharacter.rawB F ζ hζ P := ⟨b.raw, by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ b.raw) ∈
        (KPGlobalProductPolarizationCharacter.B F ζ hζ P).map (KPGlobalTorusFunctionData.E F ζ hζ).subtype
    rw [b.global_lift]
    exact Subgroup.mem_map.mpr ⟨b.g, hQ.1 ▸ h.property, rfl⟩⟩
  exact (raw_reference_product_character F ζ hζ P T C Q hQ x h
    (fun q => ⟨b.t q, hb q⟩) b.local_lift b.infinite_one b.global_lift).symm

theorem raw_scalar_support_zero_of_compact_tail_invariance
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (hinv : ∀ b : RawEvaluationPoint F ζ hζ,
      (∀ r ∈ S, (b.t r).val = 1) →
      (∀ r, r ∉ S → (b.t r).val ∈
        KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr r)) →
      ∀ g : KPGlobalTorusFunctionData.E F ζ hζ,
        v.val (g * b.g) = v.val g)
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ S)
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (a : RawEvaluationPoint F ζ hζ)
    (hpol : (C.canonical q).heisenberg.π (a.t q) ∉ (C.polarization q).L) :
    v.val a.g = 0 := by
  classical
  have hqe : q ∉ C.exceptional := fun h => hq (hS h)
  have hnc : ¬ ∀ j : KPLocalGoodSphericalImage.compactTorus
      (C.canonical q).borel (C.canonical q).iwasawa, Commute (a.t q) j.val := by
    intro hc
    apply hpol
    rw [← FinitePolarization.orthogonal_eq_of_isMaximalIsotropic
      (C.canonical q).heisenberg.pairing (C.canonical q).heisenberg.alternating
      (C.polarization q).maximal]
    apply FinitePolarization.mem_orthogonal.mpr
    intro l
    have hl : l.val ∈ (KPLocalGoodSphericalImage.compactTorus
        (C.canonical q).borel (C.canonical q).iwasawa).map (C.canonical q).heisenberg.π :=
      (C.unramified q hqe).polarization_image.symm ▸ l.property
    obtain ⟨j, hj, he⟩ := Subgroup.mem_map.mp hl
    rw [← he]
    exact ((C.canonical q).heisenberg.detects_commutation j (a.t q)).mp ((hc ⟨j, hj⟩).symm)
  obtain ⟨j, hj⟩ := not_forall.mp hnc
  have hjL : (C.canonical q).heisenberg.π j.val ∈ (C.polarization q).L := by
    rw [← (C.unramified q hqe).polarization_image]
    exact Subgroup.mem_map.mpr ⟨j.val, j.property, rfl⟩
  obtain ⟨R, hR⟩ := finite_raw_representatives_exist F ζ hζ {q}
  let t : ∀ r : ({q} : Finset _), KPLocalExceptionalConstruction.actualTorus F ζ hζ r.val :=
    fun r => (Finset.mem_singleton.mp r.property : r.val = q).symm ▸ j.val
  let b := R t
  have hbq : b.t q = j.val := (hR t).1 ⟨q, Finset.mem_singleton_self q⟩
  have hbr (r) (hr : r ≠ q) : b.t r = 1 := by
    apply Subtype.ext
    rw [b.local_lift, (hR t).2 r (by simpa using hr), map_one]
    rfl
  have hbL : ∀ r, (C.canonical r).heisenberg.π (b.t r) ∈ (C.polarization r).L := by
    intro r
    by_cases hr : r = q
    · subst r; rw [hbq]; exact hjL
    · rw [hbr r hr, map_one]; exact Subgroup.one_mem _
  have hjcompact : j.val.val ∈ KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q) := by
    obtain ⟨ht, hcompact⟩ := C.actual_compact q hqe
    have hm := j.property
    change ((C.canonical q).borel.torus j.val).val ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup at hm
    rw [(C.canonical q).torus_full] at hm
    change j.val.val ∈ ((C.canonical q).iwasawa.compact.toOpenSubgroup : Subgroup _) at hm
    rw [hcompact] at hm
    obtain ⟨k, hk⟩ := hm
    apply Subgroup.mem_map.mpr
    refine ⟨KPGoodCompactSplitting.kStar F ζ hζ q ht k, ?_, ?_⟩
    · change KPGoodCompactSplitting.kStar F ζ hζ q ht k ∈ KPAdelicCoverRestrictedProduct.finiteCompact F ζ hζ q
      simp only [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hgood]
      exact ⟨k, rfl⟩
    · exact hk
  have hright := hinv b (fun r hr => by
      have hn : r ≠ q := fun he => hq (he ▸ hr)
      rw [hbr r hn]; rfl) (fun r hr => by
      by_cases he : r = q
      · subst r; rw [hbq]; exact hjcompact
      · rw [hbr r he]; exact Subgroup.one_mem _)
  have hbeval : ∀ r, C.evaluation r (C.reference r) (b.t r) = 1 := by
    intro r
    by_cases hr : r = q
    · subst r
      rw [hbq, C.evaluation_formula, C.reference_formula, dif_pos hjL,
        (C.unramified q hqe).character_trivial j hjL, Units.val_one]
      have hn := (C.canonical q).iwasawa.intersection_norm
        ((C.canonical q).borel.torus j.val) j.property
      simp only [(C.canonical q).borel.retract_torus] at hn
      have h := congrArg (fun u : ℂˣ => (u : ℂ))
        (ProductPolarization.fullnorm_bridgefinite F q ((C.canonical q).borel.coordinate j.val))
      have hd : (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
          ((C.canonical q).borel.coordinate j.val)) (1/6 : ℝ) : ℂ) = 1 := by
        simpa [KPGlobalCenterRationalCharacter.positiveComplex,
          KPGlobalCenterRationalCharacter.sixthPower, ActualFiniteTorus.normUnit,
          KPLocalPrincipalSeries.normPower, hn, NNReal.coe_rpow] using h
      rw [hd, div_one]
    · rw [hbr r hr]
      rw [C.evaluation_formula, C.reference_formula]
      simp [KPGlobalCenterRationalCharacter.localAbs, show (⟨(1 : KPLocalExceptionalConstruction.actualTorus F ζ hζ r), by simp⟩ : (C.polarization r).L.comap (C.canonical r).heisenberg.π) = 1 from rfl]
  have hbchar : (Q.character ⟨b.g, raw_polarized_mem F ζ hζ P T C Q hQ b hbL⟩ : ℂ) = 1 := by
    rw [raw_character F ζ hζ P T C Q hQ b hbL]
    simp [hbeval]
  let c : RawEvaluationPoint F ζ hζ :=
    ⟨a.raw * b.raw * a.raw⁻¹ * b.raw⁻¹,
      fun r => a.t r * b.t r * (a.t r)⁻¹ * (b.t r)⁻¹,
      a.g * b.g * a.g⁻¹ * b.g⁻¹,
      by intro w; simp [a.infinite_one, b.infinite_one],
      by
        intro r
        change (a.t r).val * (b.t r).val * (a.t r).val⁻¹ * (b.t r).val⁻¹ =
          KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr r)
            (a.raw (Sum.inr r) * b.raw (Sum.inr r) * (a.raw (Sum.inr r))⁻¹ * (b.raw (Sum.inr r))⁻¹)
        simp only [map_mul, map_inv, ← a.local_lift, ← b.local_lift],
      by simp only [map_mul, map_inv, a.global_lift, b.global_lift]; rfl⟩
  have hcL : ∀ r, (C.canonical r).heisenberg.π (c.t r) ∈ (C.polarization r).L := by
    intro r
    have hc := (C.canonical r).heisenberg.commutator_mem (a.t r) (b.t r)
    have he : (C.canonical r).heisenberg.π (c.t r) = 1 := by
      change c.t r ∈ (C.canonical r).heisenberg.π.ker
      rw [(C.canonical r).heisenberg.quotient_kernel]
      exact hc
    rw [he]; exact Subgroup.one_mem _
  have hcr (r) (hr : r ≠ q) : c.t r = 1 := by
    change a.t r * b.t r * (a.t r)⁻¹ * (b.t r)⁻¹ = 1
    rw [hbr r hr]; group
  have hceval (r) : C.evaluation r (C.reference r) (c.t r) =
      ((C.polarization r).ωL ⟨c.t r, hcL r⟩ : ℂ) := by
    rw [C.evaluation_formula, C.reference_formula, dif_pos (hcL r)]
    have hn : (C.canonical r).borel.coordinate (c.t r) = 1 := by
      change (C.canonical r).borel.coordinate (a.t r * b.t r * (a.t r)⁻¹ * (b.t r)⁻¹) = 1
      simp only [map_mul, map_inv]
      simp [mul_assoc, mul_comm, mul_left_comm]
    rw [hn]
    simp [KPGlobalCenterRationalCharacter.localAbs]
  have hcchar : (Q.character ⟨c.g, raw_polarized_mem F ζ hζ P T C Q hQ c hcL⟩ : ℂ) ≠ 1 := by
    rw [raw_character F ζ hζ P T C Q hQ c hcL, finprod_eq_single _ q]
    · rw [hceval]
      intro he
      apply hj
      apply ((C.canonical q).heisenberg.detects_commutation (a.t q) j.val).mpr
      have hcenter := (C.canonical q).heisenberg.commutator_mem (a.t q) j.val
      have hw := (C.polarization q).extends_center ⟨c.t q, hcL q⟩ (by
        change a.t q * b.t q * (a.t q)⁻¹ * (b.t q)⁻¹ ∈ _
        rw [hbq]; exact hcenter)
      rw [hw] at he
      change ((C.canonical q).heisenberg.ω ⟨a.t q * b.t q * (a.t q)⁻¹ * (b.t q)⁻¹, _⟩ : ℂ) = 1 at he
      simp only [hbq] at he
      have heU : (C.canonical q).heisenberg.ω ⟨a.t q * j.val * (a.t q)⁻¹ * j.val⁻¹, hcenter⟩ = 1 :=
        Units.ext he
      change (C.canonical q).heisenberg.ω ⟨⁅a.t q, j.val⁆, hcenter⟩ = 1 at heU
      rw [(C.canonical q).heisenberg.commutator_pairing] at heU
      exact Subtype.ext heU
    · intro r hr
      rw [hcr r hr, C.evaluation_formula, C.reference_formula]
      simp [KPGlobalCenterRationalCharacter.localAbs, show (⟨(1 : KPLocalExceptionalConstruction.actualTorus F ζ hζ r), by simp⟩ : (C.polarization r).L.comap (C.canonical r).heisenberg.π) = 1 from rfl]
  let jb : Q.H := ⟨b.g, raw_polarized_mem F ζ hζ P T C Q hQ b hbL⟩
  let cc : Q.H := ⟨c.g, raw_polarized_mem F ζ hζ P T C Q hQ c hcL⟩
  have he : cc.val * (jb.val * a.g) = a.g * jb.val := by
    change (a.g * b.g * a.g⁻¹ * b.g⁻¹) * (b.g * a.g) = a.g * b.g
    group
  have hf := v.property cc (jb.val * a.g)
  rw [he, hright, v.property jb a.g] at hf
  change v.val a.g = (Q.character cc : ℂ) * ((Q.character jb : ℂ) * v.val a.g) at hf
  rw [hbchar, one_mul] at hf
  by_contra hn
  apply hcchar
  apply mul_right_cancel₀ hn
  simpa using hf.symm

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

open KPGlobalTorusTensorFibers

private theorem diagonal_formula (t : KPGlobalTorusFunctionData.ordinaryTorus F) :
    KPGlobalCubicIdelePairing.diagonalPGL F
      (KPGlobalTorusFunctionData.torusRatio F t) = t.val := by
  let A := Classical.choose t.property
  have hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = t.val ∧
      A 1 0 = 0 ∧ A 0 1 = 0 := Classical.choose_spec t.property
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).1.unit
  let w := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).2.unit
  have hu : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := IsUnit.unit_spec _
  have hw : (w : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := IsUnit.unit_spec _
  have heq : A = KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, hu, hA.2.1, hA.2.2]
    exact hw.symm
  change QuotientGroup.mk' _ (KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹)) = t.val
  rw [← hA.1, heq]
  have hs : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
  rw [(QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).map_mul,
    hs, mul_one]

 def baseEval (v : KPHilbert.Place F) :
    KPAdelicCoverRestrictedProduct.AdelicPGL2 F →* KPPGLLocalCover.LocalPGL2 F v :=
  QuotientGroup.lift _ ((KPPGLLocalCover.baseQuotient F v).comp
    (KPAdelicCoverRestrictedProduct.matrixEval F v)) (by
      rintro a ⟨w, rfl⟩
      change KPPGLLocalCover.baseQuotient F v
        (KPAdelicCoverRestrictedProduct.matrixEval F v
          (Matrix.GeneralLinearGroup.scalar (Fin 2) w)) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨KPGlobalCubicIdelePairing.ideleEval F v w, ?_⟩
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [KPScalarSplitCentral.scalarMatrix, KPAdelicCoverRestrictedProduct.matrixEval,
          Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar,
          KPGlobalCubicIdelePairing.ideleEval])

private theorem eval_diagonal (v : KPHilbert.Place F)
    (y : KPGlobalCubicIdelePairing.Ideles F) :
    baseEval F v (KPGlobalCubicIdelePairing.diagonalPGL F y) =
      KPPGLLocalCover.baseQuotient F v
        (KPGlobalProductPolarizationCharacter.diagonalHom F v
          (KPGlobalCubicIdelePairing.ideleEval F v y)) := by
  change KPPGLLocalCover.baseQuotient F v
    (KPAdelicCoverRestrictedProduct.matrixEval F v
      (KPGlobalCubicIdelePairing.diagonalHom F y)) = _
  apply congrArg (KPPGLLocalCover.baseQuotient F v)
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPAdelicCoverRestrictedProduct.matrixEval, KPGlobalCubicIdelePairing.diagonalHom,
      KPGlobalCubicIdelePairing.diagonalMatrix,
      KPGlobalProductPolarizationCharacter.diagonalHom, KubotaRankTwo.coe_d,
      KPGlobalCubicIdelePairing.ideleEval]

private theorem raw_local_projection_eq
    (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (he : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = e.val)
    (v : KPHilbert.Place F)
    (b : KPGlobalProductPolarizationCharacter.LocalE F ζ hζ v)
    (hb : b.val = KPPGLLocalCover.coverQuotient F ζ hζ v (raw v)) :
    KPGlobalProductPolarizationCharacter.localProjection F ζ hζ v b =
      KPGlobalCubicIdelePairing.classComparison F
        (KPGlobalProductPolarizationCharacter.pD F ζ hζ e) v := by
  have hproj : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ e.val =
      KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.p F ζ hζ e) :=
    (diagonal_formula F ⟨_, e.property⟩).symm
  have h := congrArg (baseEval F v) hproj
  rw [← he, eval_diagonal] at h
  change KPPGLLocalCover.baseQuotient F v
    (KPAdelicCoverRestrictedProduct.matrixEval F v
      (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ raw)) = _ at h
  rw [KPAdelicCoverRestrictedProduct.restrictedProjection_eval] at h
  have hlocal : KPPGLLocalCover.projection F ζ hζ v b.val =
      KPPGLLocalCover.baseQuotient F v
        (KPGlobalProductPolarizationCharacter.diagonalHom F v
          (KPGlobalCubicIdelePairing.ideleEval F v
            (KPGlobalTorusFunctionData.p F ζ hζ e))) := by
    rw [hb]
    exact h
  have hr : KPGlobalProductPolarizationCharacter.localRatio F ζ hζ v b =
      KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ e) :=
    (ProductPolarization.localRatioValue_eq F ζ hζ v hlocal.symm).symm
  change KPGlobalCubicIdelePairing.localClass F v
    (KPGlobalProductPolarizationCharacter.localRatio F ζ hζ v b) = _
  rw [hr]
  rfl

set_option maxRecDepth 4096 in

theorem raw_quotient_mem_of_omitted_polarization
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (R : (∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) →
      RawEvaluationPoint F ζ hζ)
    (hR : FiniteRawRepresentatives F ζ hζ S R)
    (a : RawEvaluationPoint F ζ hζ)
    (hpol : ∀ q, q ∉ S →
      (C.canonical q).heisenberg.π (a.t q) ∈ (C.polarization q).L) :
    a.g * (R (fun q : S => a.t q.val)).g⁻¹ ∈ Q.H := by
  classical
  rw [hQ.1]
  let r := R (fun q : S => a.t q.val)
  let raw := a.raw * r.raw⁻¹
  let e := a.g * r.g⁻¹
  have he : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = e.val := by
    simp only [raw, map_mul, map_inv, a.global_lift, r.global_lift]
    rfl
  change ∀ v, KPGlobalCubicIdelePairing.classComparison F
    (KPGlobalProductPolarizationCharacter.pD F ζ hζ e) v ∈ (P.localData v).L
  intro v
  cases v with
  | inl w =>
    have hb : (1 : KPGlobalProductPolarizationCharacter.LocalE F ζ hζ (Sum.inl w)).val =
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) (raw (Sum.inl w)) := by
      change 1 = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)
        (a.raw (Sum.inl w) * (r.raw (Sum.inl w))⁻¹)
      rw [a.infinite_one, r.infinite_one]
      simp
    rw [← raw_local_projection_eq F ζ hζ raw e he (Sum.inl w) 1 hb, map_one]
    exact (P.localData (Sum.inl w)).L.one_mem
  | inr q =>
    let t := a.t q * (r.t q)⁻¹
    have ht : (C.canonical q).heisenberg.π t ∈ (C.polarization q).L := by
      by_cases hq : q ∈ S
      · have hr : r.t q = a.t q := (hR (fun q : S => a.t q.val)).1 ⟨q, hq⟩
        simp only [t, hr, mul_inv_cancel, map_one]
        exact (C.polarization q).L.one_mem
      · have hr : r.t q = 1 := by
          apply Subtype.ext
          rw [r.local_lift, (hR (fun q : S => a.t q.val)).2 q hq]
          exact map_one _
        simpa only [t, hr, inv_one, mul_one] using hpol q hq
    have hm : t.val ∈
        ((KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
          (P.localData (Sum.inr q)).L).map
            (KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q)).subtype) := by
      rw [← C.subgroup_matches q]
      exact Subgroup.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨b, hb, hbt⟩ := Subgroup.mem_map.mp hm
    change b.val = t.val at hbt
    have hl : b.val =
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)) := by
      rw [hbt]
      change (a.t q).val * ((r.t q).val)⁻¹ =
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
          (a.raw (Sum.inr q) * (r.raw (Sum.inr q))⁻¹)
      rw [map_mul, map_inv, ← a.local_lift, ← r.local_lift]
    rw [← raw_local_projection_eq F ζ hζ raw e he (Sum.inr q) b hl]
    exact hb

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

open KPGlobalTorusTensorFibers

theorem raw_reference_tail_zero_of_omitted_nonpolarization
    (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (a : RawEvaluationPoint F ζ hζ)
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ S)
    (hpol : (C.canonical q).heisenberg.π (a.t q) ∉ (C.polarization q).L) :
    (∏ᶠ r, if r ∈ S then 1 else C.evaluation r (C.reference r) (a.t r)) = 0 := by
  classical
  have hsupp : Function.HasFiniteMulSupport
      (fun r => if r ∈ S then 1 else C.evaluation r (C.reference r) (a.t r)) := by
    have hf := restricted_local_evaluations_finite_support F ζ hζ P T C S hS
      (fun q => C.reference q.val) a.raw a.t a.local_lift
    apply hf.subset
    intro r hr
    by_cases h : r ∈ S
    · exact False.elim (hr (if_pos h))
    · simpa only [Function.mem_mulSupport, dif_neg h, if_neg h] using hr
  apply finprod_eq_zero _ q _ hsupp
  rw [if_neg hq, C.evaluation_formula, C.reference_formula, dif_neg hpol, zero_div]

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

open KPGlobalTorusTensorFibers
open scoped Topology commutatorElement

theorem finite_level_contains_standard_compact_tail
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ raw :
      KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ,
      (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) →
      (∀ q ∈ S, KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (raw (Sum.inr q)) = 1) →
      (∀ q, q ∉ S → KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (raw (Sum.inr q)) ∈ KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q)) →
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) ∈
          KPGlobalTorusFunctionData.globalLevel F ζ hζ J := by
  classical
  have hW : ∃ L : ActualFiniteFactor.ProductLevelData F ζ hζ,
      ((ActualFiniteFactor.productSubgroup F ζ hζ L).comap
        (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype :
          Set (KPGlobalTorusFunctionData.finitePart F ζ hζ)) ⊆
        (J.toOpenSubgroup : Set (KPGlobalTorusFunctionData.finitePart F ζ hζ)) := by
    revert J
    unfold KPGlobalTorusFunctionData.FiniteLevel
    rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure F ζ hζ]
    intro J
    exact ActualFiniteFactor.productLevels_cofinal F ζ hζ _
      (J.toOpenSubgroup.isOpen.mem_nhds J.toOpenSubgroup.one_mem)
  obtain ⟨L, hL⟩ := hW
  have hfin := Filter.eventually_cofinite.mp L.cofinally_standard
  refine ⟨hfin.toFinset, ?_⟩
  intro raw hi hin hout
  let φ := (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)
  have hraw : raw ∈ ActualFiniteFactor.productTuples F ζ hζ L := by
    refine ⟨hi, Subgroup.mem_iInf.mpr ?_⟩
    intro q
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (raw (Sum.inr q)) ∈ (L.localLevel q).toOpenSubgroup
    by_cases hq : q ∈ hfin.toFinset
    · rw [hin q hq]
      exact (L.localLevel q).toOpenSubgroup.one_mem
    · have he : (L.localLevel q).toOpenSubgroup.toSubgroup =
          KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q) := by
        by_contra he
        exact hq (hfin.mem_toFinset.mpr he)
      change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (raw (Sum.inr q)) ∈ (L.localLevel q).toOpenSubgroup.toSubgroup
      rw [he]
      exact hout q hq
  have hp : φ raw ∈ ActualFiniteFactor.productSubgroup F ζ hζ L :=
    Subgroup.mem_map.mpr ⟨raw, hraw, rfl⟩
  have hf : φ raw ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ := by
    rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure F ζ hζ]
    exact ActualFiniteFactor.productSubgroup_le_finite F ζ hζ L hp
  have hj : (⟨φ raw, hf⟩ : KPGlobalTorusFunctionData.finitePart F ζ hζ) ∈
      J.toOpenSubgroup := hL hp
  exact Subgroup.mem_map.mpr ⟨⟨φ raw, hf⟩, hj, rfl⟩

theorem smooth_level_standard_compact_tail_invariance
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (hv : v ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q J) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), C.exceptional ⊆ S ∧
      ∀ a : RawEvaluationPoint F ζ hζ,
        (∀ q ∈ S, (a.t q).val = 1) →
        (∀ q, q ∉ S → (a.t q).val ∈
          KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q)) →
        ∀ g : KPGlobalTorusFunctionData.E F ζ hζ,
          v.val (g * a.g) = v.val g := by
  classical
  obtain ⟨S₀, hS₀⟩ := finite_level_contains_standard_compact_tail F ζ hζ J
  refine ⟨C.exceptional ∪ S₀, Finset.subset_union_left, ?_⟩
  intro a hin hout g
  have hj : a.g.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J := by
    rw [← a.global_lift]
    apply hS₀ a.raw a.infinite_one
    · intro q hq
      rw [← a.local_lift]
      exact hin q (Finset.mem_union_right _ hq)
    · intro q hq
      rw [← a.local_lift]
      by_cases he : q ∈ C.exceptional
      · rw [hin q (Finset.mem_union_left _ he)]
        exact Subgroup.one_mem _
      · exact hout q (by simpa using And.intro he hq)
  have hf := hv.2 ⟨a.g, hj⟩
  exact congrArg (fun f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q =>
    f.val g) hf

set_option maxRecDepth 3000 in
theorem reference_tail_factorization_of_quotient_mem
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (R : (∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) →
      RawEvaluationPoint F ζ hζ)
    (hR : FiniteRawRepresentatives F ζ hζ S R)
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (a : RawEvaluationPoint F ζ hζ)
    (hm : a.g * (R (fun q : S => a.t q.val)).g⁻¹ ∈ Q.H) :
    v.val a.g = v.val (R (fun q : S => a.t q.val)).g *
      (∏ᶠ q, if q ∈ S then 1 else C.evaluation q (C.reference q) (a.t q)) := by
  classical
  let b := R (fun q : S => a.t q.val)
  let d := a.raw * b.raw⁻¹
  let h : Q.H := ⟨a.g * b.g⁻¹, hm⟩
  have hd : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ d) = h.val.val := by
    simp only [d, map_mul, map_inv, a.global_lift, b.global_lift]
    rfl
  let x : KPGlobalProductPolarizationCharacter.rawB F ζ hζ P := ⟨d, by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ d) ∈
        (KPGlobalProductPolarizationCharacter.B F ζ hζ P).map
          (KPGlobalProductPolarizationCharacter.E F ζ hζ).subtype
    rw [hd]
    exact Subgroup.mem_map.mpr ⟨h.val, hQ.1 ▸ h.property, rfl⟩⟩
  obtain ⟨k, hk⟩ := Classical.axiomOfChoice
    (fun q => raw_local_polarization_lift F ζ hζ P T C x q)
  have hkval (q) : (k q).val = a.t q * (b.t q)⁻¹ := by
    apply Subtype.ext
    rw [hk]
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (a.raw (Sum.inr q) * (b.raw (Sum.inr q))⁻¹) = _
    rw [map_mul, map_inv, ← a.local_lift, ← b.local_lift]
    rfl
  have hi : ∀ w : InfinitePlace F, x.val (Sum.inl w) = 1 := by
    intro w
    change a.raw (Sum.inl w) * (b.raw (Sum.inl w))⁻¹ = 1
    rw [a.infinite_one, b.infinite_one, inv_one, mul_one]
  have hchar := raw_reference_product_character F ζ hζ P T C Q hQ x h k hk hi hd
  have href (q : HeightOneSpectrum (𝓞 F)) :
      C.evaluation q (C.reference q) (k q).val =
        if q ∈ S then 1 else C.evaluation q (C.reference q) (a.t q) := by
    rw [hkval]
    by_cases hq : q ∈ S
    · have he : b.t q = a.t q := (hR (fun q : S => a.t q.val)).1 ⟨q, hq⟩
      rw [he, mul_inv_cancel, if_pos hq, C.evaluation_formula, C.reference_formula]
      simp only [map_one, Subgroup.one_mem, dif_pos]
      have hn : KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) 1 = 1 := by
        simp [KPGlobalCenterRationalCharacter.localAbs]
      rw [hn]
      change ((C.polarization q).ωL 1 : ℂ) / (Real.rpow 1 (1 / 6 : ℝ) : ℂ) = 1
      simp
    · have he : b.t q = 1 := by
        apply Subtype.ext
        rw [b.local_lift, (hR (fun q : S => a.t q.val)).2 q hq, map_one]
        rfl
      rw [he, inv_one, mul_one, if_neg hq]
  simp only [href] at hchar
  have hvh := v.property h b.g
  have he : h.val * b.g = a.g := by
    change (a.g * b.g⁻¹) * b.g = a.g
    simp [mul_assoc]
  rw [he] at hvh
  change v.val a.g = (Q.character h : ℂ) * v.val b.g at hvh
  rw [← hchar, mul_comm] at hvh
  exact hvh

theorem smooth_level_reference_tail_factorization
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (hv : v ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q J) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))), C.exceptional ⊆ S ∧
      ∀ (R : (∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) →
          RawEvaluationPoint F ζ hζ),
        FiniteRawRepresentatives F ζ hζ S R →
        ∀ a : RawEvaluationPoint F ζ hζ,
          v.val a.g = v.val (R (fun q : S => a.t q.val)).g *
            (∏ᶠ q, if q ∈ S then 1 else C.evaluation q (C.reference q) (a.t q)) := by
  classical
  obtain ⟨S₀, hS₀, hinv₀⟩ := smooth_level_standard_compact_tail_invariance
    F ζ hζ P T C Q J v hv
  let B := (KPAdelicCoverRestrictedProduct.bad_finite F).toFinset
  let S := S₀ ∪ B
  have hS : C.exceptional ⊆ S := Finset.Subset.trans hS₀ Finset.subset_union_left
  have hinv : ∀ b : RawEvaluationPoint F ζ hζ,
      (∀ r ∈ S, (b.t r).val = 1) →
      (∀ r, r ∉ S → (b.t r).val ∈
        KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr r)) →
      ∀ g : KPGlobalTorusFunctionData.E F ζ hζ,
        v.val (g * b.g) = v.val g := by
    intro b hin hout g
    apply hinv₀ b
    · intro r hr
      exact hin r (Finset.mem_union_left B hr)
    · intro r _
      by_cases hr : r ∈ S
      · rw [hin r hr]
        exact Subgroup.one_mem _
      · exact hout r hr
  refine ⟨S, hS, ?_⟩
  intro R hR a
  by_cases hpol : ∀ q, q ∉ S →
      (C.canonical q).heisenberg.π (a.t q) ∈ (C.polarization q).L
  · exact reference_tail_factorization_of_quotient_mem F ζ hζ P T C Q hQ S R hR v a
      (raw_quotient_mem_of_omitted_polarization F ζ hζ P T C Q hQ S R hR a hpol)
  · push_neg at hpol
    obtain ⟨q, hq, hpol⟩ := hpol
    have hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
      intro hbad
      exact hq (Finset.mem_union_right S₀
        ((KPAdelicCoverRestrictedProduct.bad_finite F).mem_toFinset.mpr hbad))
    have hz := raw_scalar_support_zero_of_compact_tail_invariance
      F ζ hζ P T C Q hQ S hS v hinv q hq hgood a hpol
    have ht := raw_reference_tail_zero_of_omitted_nonpolarization
      F ζ hζ P T C S hS a q hq hpol
    rw [hz, ht, mul_zero]

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.TensorRangesAndInducingCovariance
section






section
open scoped Classical

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

theorem finite_joint_covariant_function_expansion
    {I : Type*} [Fintype I] [DecidableEq I]
    {H D : I → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, CommGroup (D i)] [∀ i, Finite (D i)]
    (U : ∀ i, KPLocalStoneVonNeumann.LocalHeisenbergData (H i) (D i))
    (A : ∀ i, KPLocalStoneVonNeumann.Polarization (U i))
    (G : (∀ i, H i) → ℂ)
    (hG : ∀ (i : I) (b : (A i).L.comap (U i).π) (t : ∀ j, H j),
      G (Function.update t i (b.val * t i)) = ((A i).ωL b : ℂ) * G t) :
    ∃ (n : ℕ) (c : Fin n → ℂ)
      (f : ∀ j : Fin n, ∀ i, KPLocalStoneVonNeumann.InducedModule (A i)),
      ∀ t : ∀ i, H i, G t = ∑ j : Fin n, c j * ∏ i, (f j i).val (t i) := by
  classical
  let B : ∀ i, Subgroup (H i) := fun i => (A i).L.comap (U i).π
  letI (i : I) : (B i).Normal := inferInstance
  letI (i : I) : (B i).FiniteIndex := inferInstance
  let Q := fun i => H i ⧸ B i
  letI (i : I) : Fintype (Q i) := Fintype.ofFinite _
  let q (i : I) : H i →* Q i := QuotientGroup.mk' (B i)
  let r (i : I) : Q i → H i := Function.surjInv (QuotientGroup.mk'_surjective (B i))
  have hr (i : I) (d : Q i) : q i (r i d) = d :=
    Function.surjInv_eq (QuotientGroup.mk'_surjective (B i)) d
  let a (i : I) (x : H i) : B i := ⟨x * (r i (q i x))⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change q i (x * (r i (q i x))⁻¹) = 1
    rw [map_mul, map_inv, hr, mul_inv_cancel]⟩
  have ha (i : I) (b : B i) (x : H i) : a i ((b : H i) * x) = b * a i x := by
    apply Subtype.ext
    have hb : q i (b : H i) = 1 := (QuotientGroup.eq_one_iff _).mpr b.property
    simp [a, map_mul, hb, mul_assoc]
  let f (d : ∀ i, Q i) (i : I) : KPLocalStoneVonNeumann.InducedModule (A i) :=
    ⟨fun x => ((A i).ωL (a i x) : ℂ) * (if q i x = d i then 1 else 0), by
      intro b x
      have hb : q i (b : H i) = 1 := (QuotientGroup.eq_one_iff _).mpr b.property
      simp [ha, map_mul, hb, mul_assoc]⟩
  have hcov (b : ∀ i, B i) (t : ∀ i, H i) :
      G (fun i => (b i : H i) * t i) = (∏ i, ((A i).ωL (b i) : ℂ)) * G t := by
    have aux (s : Finset I) :
        G (fun i => if i ∈ s then (b i : H i) * t i else t i) =
          (∏ i ∈ s, ((A i).ωL (b i) : ℂ)) * G t := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have he : (fun j => if j ∈ insert i s then (b j : H j) * t j else t j) =
            Function.update (fun j => if j ∈ s then (b j : H j) * t j else t j)
              i ((b i : H i) * (if i ∈ s then (b i : H i) * t i else t i)) := by
          funext j
          by_cases hj : j = i
          · subst j; simp [hi]
          · simp [Function.update_of_ne hj, hj]
        rw [he, hG, ih, Finset.prod_insert hi, mul_assoc]
    simpa using aux Finset.univ
  have htransport (t : ∀ i, H i) :
      G t = (∏ i, ((A i).ωL (a i (t i)) : ℂ)) * G (fun i => r i (q i (t i))) := by
    have he : (fun i => (a i (t i) : H i) * r i (q i (t i))) = t := by
      funext i
      simp [a]
    simpa [he] using hcov (fun i => a i (t i)) (fun i => r i (q i (t i)))
  let e : Fin (Fintype.card (∀ i, Q i)) ≃ (∀ i, Q i) := (Fintype.equivFin _).symm
  refine ⟨Fintype.card (∀ i, Q i), (fun j => G (fun i => r i (e j i))),
    (fun j i => f (e j) i), ?_⟩
  intro t
  rw [Fintype.sum_equiv e _ (fun d => G (fun i => r i (d i)) * ∏ i, (f d i).val (t i))
    (fun _ => rfl)]
  have hf (d : ∀ i, Q i) : (∏ i, (f d i).val (t i)) =
      if (fun i => q i (t i)) = d then ∏ i, ((A i).ωL (a i (t i)) : ℂ) else 0 := by
    simp only [f, Finset.prod_mul_distrib]
    rw [Fintype.prod_ite_zero]
    by_cases h : (fun i => q i (t i)) = d
    · have hh : ∀ i, q i (t i) = d i := fun i => congrFun h i
      simp [h, hh]
    · have hn : ¬ ∀ i, q i (t i) = d i := fun hh => h (funext hh)
      simp [h, hn]
  simp_rw [hf]
  rw [Finset.sum_eq_single (fun i => q i (t i))]
  · simpa [mul_comm] using htransport t
  · intro d hd hne
    simp [Ne.symm hne]
  · simp

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

open KPGlobalTorusTensorFibers

theorem rawTensorRestriction_finite_expansion
    (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (n : ℕ) (c : Fin n → ℂ)
    (f : ∀ j : Fin n, ∀ q : S,
      KPLocalStoneVonNeumann.InducedModule (C.polarization q.val))
    (a : RawEvaluationPoint F ζ hζ) :
    rawTensorRestriction F ζ hζ P T C S
      (∑ j : Fin n, c j • PiTensorProduct.tprod ℂ (f j)) a =
      ((∑ j : Fin n, c j * ∏ q : S, (f j q).val (a.t q.val)) /
        ∏ q : S, (Real.rpow
          (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
            ((C.canonical q.val).borel.coordinate (a.t q.val)))
          (1 / 6 : ℝ) : ℂ)) *
      (∏ᶠ q, if q ∈ S then 1 else C.evaluation q (C.reference q) (a.t q)) := by
  classical
  have hpure : ∀ j : Fin n,
      rawTensorRestriction F ζ hζ P T C S
        (PiTensorProduct.tprod ℂ (f j)) a =
      (∏ᶠ q, if q ∈ S then 1 else C.evaluation q (C.reference q) (a.t q)) *
        ∏ q : S, ((f j q).val (a.t q.val) /
          (Real.rpow
            (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
              ((C.canonical q.val).borel.coordinate (a.t q.val)))
            (1 / 6 : ℝ) : ℂ)) := by
    intro j
    simp only [rawTensorRestriction, LinearMap.coe_mk, AddHom.coe_mk,
      rawFiniteTensorFunctional, PiTensorProduct.lift.tprod,
      MultilinearMap.smul_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, rawEvaluationLinear, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    rw [C.evaluation_formula]
  have hlin : rawTensorRestriction F ζ hζ P T C S
      (∑ j : Fin n, c j • PiTensorProduct.tprod ℂ (f j)) a =
      ∑ j : Fin n, c j * rawTensorRestriction F ζ hζ P T C S
        (PiTensorProduct.tprod ℂ (f j)) a := by
    change rawFiniteTensorFunctional F ζ hζ P T C S a.t
      (∑ j : Fin n, c j • PiTensorProduct.tprod ℂ (f j)) =
      ∑ j : Fin n, c j * rawFiniteTensorFunctional F ζ hζ P T C S a.t
        (PiTensorProduct.tprod ℂ (f j))
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [hlin]
  simp only [hpure]
  simp only [Finset.prod_div_distrib]
  set cst := ∏ᶠ q, if q ∈ S then 1 else C.evaluation q (C.reference q) (a.t q)
  set den := ∏ q : S, (Real.rpow
      (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
        ((C.canonical q.val).borel.coordinate (a.t q.val))) (1 / 6 : ℝ) : ℂ)
  rw [show (∑ j : Fin n, c j * (cst *
        ((∏ q : S, (f j q).val (a.t q.val)) / den))) =
      ∑ j : Fin n, (cst / den) * (c j * ∏ q : S, (f j q).val (a.t q.val)) from
    Finset.sum_congr rfl (fun j _ => by ring)]
  rw [← Finset.mul_sum]
  ring

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

open KPGlobalTorusTensorFibers

def finiteRawNormFactor (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) : ℂ :=
  ∏ q : S, (Real.rpow
    (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
      ((C.canonical q.val).borel.coordinate (t q))) (1 / 6 : ℝ) : ℂ)

open KPAdelicCoverRestrictedProduct

private theorem raw_images_commute (x y : RestrictedCover F ζ hζ)
    (hc : ∀ v, Commute (KPPGLLocalCover.coverQuotient F ζ hζ v (x v))
      (KPPGLLocalCover.coverQuotient F ζ hζ v (y v))) :
    Commute (scalarQuotient F ζ hζ (amalgamation F ζ hζ x))
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ y)) := by
  obtain ⟨e, _, _, he⟩ := scalar_quotient_commutes_with_amalgamation F ζ hζ
  change _ * _ = _ * _
  apply e.injective
  simp only [map_mul, he]
  have hr : restrictedPGLQuotient F ζ hζ x * restrictedPGLQuotient F ζ hζ y =
      restrictedPGLQuotient F ζ hζ y * restrictedPGLQuotient F ζ hζ x := by
    apply RestrictedProduct.ext
    intro v
    exact (hc v).eq
  exact congrArg (QuotientGroup.mk' (pglM F ζ hζ)) hr

private theorem maximal_mem {G : Type*} [Group G] (H : Subgroup G)
    (hH : KPLocalPolarization.IsMaximalAbelian H) (g : G)
    (hc : ∀ h ∈ H, Commute g h) : g ∈ H := by
  let A := Subgroup.closure ((H : Set G) ∪ {g})
  have hA : H ≤ A := by intro h hh; exact Subgroup.subset_closure (Or.inl hh)
  have hcomm : ((H : Set G) ∪ {g}).Pairwise Commute := by
    intro x hx y hy _
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hH.1 x hx y hy
    · have : y = g := hy; subst y; exact (hc x hx).symm
    · have : x = g := hx; subst x; exact hc y hy
    · have : x = g := hx; have : y = g := hy; subst x; subst y; exact Commute.refl _
  letI : IsMulCommutative A := Subgroup.isMulCommutative_closure hcomm
  have he : A = H := hH.2 A hA (by
    intro x hx y hy
    exact setLike_mul_comm hx hy)
  rw [← he]
  exact Subgroup.subset_closure (Or.inr rfl)

set_option maxRecDepth 3000 in
theorem finite_raw_restored_covariance
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (R : (∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) →
      RawEvaluationPoint F ζ hζ)
    (hR : FiniteRawRepresentatives F ζ hζ S R)
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (q : S)
    (b : (C.polarization q.val).L.comap (C.canonical q.val).heisenberg.π)
    (t : ∀ r : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ r.val) :
    v.val (R (Function.update t q (b.val * t q))).g *
        finiteRawNormFactor F ζ hζ P T C S (Function.update t q (b.val * t q)) =
      ((C.polarization q.val).ωL b : ℂ) *
        (v.val (R t).g * finiteRawNormFactor F ζ hζ P T C S t) := by
  classical
  let t' := Function.update t q (b.val * t q)
  let x : RestrictedCover F ζ hζ := (R t').raw * (R t).raw⁻¹
  let g := (R t').g * (R t).g⁻¹
  have hx : scalarQuotient F ζ hζ (amalgamation F ζ hζ x) = g.val := by
    dsimp [x, g]
    rw [map_mul, map_inv, map_mul, map_inv, (R t').global_lift, (R t).global_lift]
  have hxinf : ∀ w, x (Sum.inl w) = 1 := by
    intro w
    change (R t').raw (Sum.inl w) * ((R t).raw (Sum.inl w))⁻¹ = 1
    rw [(R t').infinite_one, (R t).infinite_one]; simp
  have hxq : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (x (Sum.inr q.val)) = b.val.val := by
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val)
      ((R t').raw (Sum.inr q.val) * ((R t).raw (Sum.inr q.val))⁻¹) = _
    rw [map_mul, map_inv, ← (R t').local_lift, ← (R t).local_lift, (hR t').1 q, (hR t).1 q]
    simp [t']
  have hxne : ∀ r, r ≠ q.val → KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr r) (x (Sum.inr r)) = 1 := by
    intro r hr
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr r)
      ((R t').raw (Sum.inr r) * ((R t).raw (Sum.inr r))⁻¹) = _
    by_cases h : r ∈ S
    · let r' : S := ⟨r,h⟩
      have hr' : r' ≠ q := fun hh => hr (congrArg Subtype.val hh)
      rw [map_mul, map_inv, ← (R t').local_lift, ← (R t).local_lift, (hR t').1 r', (hR t).1 r']
      simp [t', Function.update_of_ne hr']
    · rw [(hR t').2 r h, (hR t).2 r h]; simp
  obtain ⟨c, hc, hcb⟩ := Subgroup.mem_map.mp ((C.subgroup_matches q.val) ▸
    (Subgroup.mem_map.mpr ⟨b.val, b.property, rfl⟩))
  let c' : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q.val)
      (P.localData (Sum.inr q.val)).L := ⟨c,hc⟩
  have hbc : b.val.val = c'.val.val := hcb.symm
  have hgB : g ∈ KPGlobalProductPolarizationCharacter.B F ζ hζ P := by
    apply maximal_mem _ (KPGlobalProductPolarizationCharacter.B_maximal_abelian F ζ hζ P) g
    intro k hk
    obtain ⟨y, hy⟩ := KPGlobalProductPolarizationCharacter.B_has_raw_lift F ζ hζ P ⟨k,hk⟩
    apply Subtype.ext
    change g.val * k.val = k.val * g.val
    rw [← hx, ← hy]
    exact (raw_images_commute F ζ hζ x y.val (by
      intro w
      cases w with
      | inl w => rw [hxinf, map_one]; exact Commute.one_left _
      | inr r =>
        by_cases hr : r = q.val
        · subst r
          obtain ⟨d, hd⟩ := KPGlobalProductPolarizationCharacter.raw_coordinate_mem F ζ hζ P y (Sum.inr q.val)
          rw [hxq, hbc, ← hd]
          exact ((ProductPolarization.local_preimage_abelian F ζ hζ (Sum.inr q.val)
            (P.localData (Sum.inr q.val)).L (P.localData (Sum.inr q.val)).maximal)
              c'.val c'.property d.val d.property).map
                (KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q.val)).subtype
        · rw [hxne r hr]; exact Commute.one_left _)).eq
  let h : Q.H := ⟨g, hQ.1.symm ▸ hgB⟩
  let xb : KPGlobalProductPolarizationCharacter.rawB F ζ hζ P := ⟨x, by
    change scalarQuotient F ζ hζ (amalgamation F ζ hζ x) ∈
      (KPGlobalProductPolarizationCharacter.B F ζ hζ P).map (KPGlobalTorusFunctionData.E F ζ hζ).subtype
    rw [hx]
    exact Subgroup.mem_map.mpr ⟨g,hgB,rfl⟩⟩
  let a : ∀ r, (C.polarization r).L.comap (C.canonical r).heisenberg.π :=
    Function.update (fun r => 1) q.val b
  have ha : ∀ r, (a r).val.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr r) (x (Sum.inr r)) := by
    intro r
    by_cases hr : r = q.val
    · subst r; simpa [a] using hxq.symm
    · rw [hxne r hr]
      simp [a, Function.update_of_ne hr]
  have hchar := raw_reference_product_character F ζ hζ P T C Q hQ xb h a ha hxinf hx
  have heval1 (r : HeightOneSpectrum (𝓞 F)) : C.evaluation r (C.reference r) 1 = 1 := by
    rw [C.evaluation_formula, C.reference_formula]
    have hp : (C.canonical r).heisenberg.π 1 ∈ (C.polarization r).L := by simp
    rw [dif_pos hp]
    have hone : (⟨1,hp⟩ : (C.polarization r).L.comap (C.canonical r).heisenberg.π) = 1 := rfl
    rw [hone, map_one, map_one]
    have habs : KPGlobalCenterRationalCharacter.localAbs F (Sum.inr r) 1 = 1 := by
      apply NNReal.eq
      change ‖(1 : r.adicCompletion F)‖ = 1
      simp
    simp [habs]
  have hchar' : (Q.character h : ℂ) = ((C.polarization q.val).ωL b : ℂ) /
      (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
        ((C.canonical q.val).borel.coordinate b.val)) (1 / 6 : ℝ) : ℂ) := by
    rw [← hchar, finprod_eq_single _ q.val]
    · simp only [a, Function.update_self]
      rw [C.evaluation_formula, C.reference_formula]
      have hb : (C.canonical q.val).heisenberg.π b.val ∈ (C.polarization q.val).L := b.property
      rw [dif_pos hb]
    · intro r hr
      simp only [a, Function.update_of_ne hr]
      exact heval1 r
  have hval : v.val (R t').g = (Q.character h : ℂ) * v.val (R t).g := by
    have hg : (R t').g = h.val * (R t).g := by dsimp [h,g]; simp
    rw [hg]
    exact v.property h (R t).g
  have hfactor : finiteRawNormFactor F ζ hζ P T C S t' =
      (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
        ((C.canonical q.val).borel.coordinate b.val)) (1 / 6 : ℝ) : ℂ) *
      finiteRawNormFactor F ζ hζ P T C S t := by
    let d : S → ℂ := fun r => (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr r.val)
        ((C.canonical r.val).borel.coordinate (t r))) (1 / 6 : ℝ) : ℂ)
    let z : ℂ := (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
        ((C.canonical q.val).borel.coordinate b.val)) (1 / 6 : ℝ) : ℂ)
    have hf : (fun r : S => (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr r.val)
        ((C.canonical r.val).borel.coordinate (t' r))) (1 / 6 : ℝ) : ℂ)) =
        Function.update d q (z * d q) := by
      funext r
      by_cases hr : r = q
      · subst r
        simp only [t', Function.update_self]
        exact raw_local_denominator_mul F ζ hζ P T C q.val b.val (t q)
      · simp [t', Function.update_of_ne hr, d]
    change (∏ r : S, _) = z * ∏ r : S, d r
    rw [hf, Finset.prod_update_of_mem (Finset.mem_univ q)]
    have hp : (∏ r : S, d r) = d q * ∏ r ∈ Finset.univ \ {q}, d r :=
      Finset.prod_eq_mul_prod_diff_singleton q d (by simp)
    rw [hp]
    ring
  have hd : (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
        ((C.canonical q.val).borel.coordinate b.val)) (1 / 6 : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (Real.rpow_pos_of_pos
      (by exact_mod_cast (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q.val)
        ((C.canonical q.val).borel.coordinate b.val))) _)
  change v.val (R t').g * finiteRawNormFactor F ζ hζ P T C S t' = _
  rw [hval, hchar', hfactor]
  field_simp
  <;> ring

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

open KPGlobalTorusTensorFibers

theorem raw_smooth_level_joint_covariant_descent
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (hv : v ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q J) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
      (G : (∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) → ℂ),
      (∀ (q : S)
        (b : (C.polarization q.val).L.comap (C.canonical q.val).heisenberg.π)
        (t : ∀ r : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ r.val),
        G (Function.update t q (b.val * t q)) =
          ((C.polarization q.val).ωL b : ℂ) * G t) ∧
      ∀ a : RawEvaluationPoint F ζ hζ,
        v.val a.g =
          (G (fun q : S => a.t q.val) /
            ∏ q : S, (Real.rpow
              (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
                ((C.canonical q.val).borel.coordinate (a.t q.val)))
              (1 / 6 : ℝ) : ℂ)) *
          (∏ᶠ q, if q ∈ S then 1 else C.evaluation q (C.reference q) (a.t q)) := by
  classical
  obtain ⟨S, hS, htail⟩ := smooth_level_reference_tail_factorization
    F ζ hζ P T C Q hQ J v hv
  obtain ⟨R, hR⟩ := finite_raw_representatives_exist F ζ hζ S
  let G := fun t => v.val (R t).g * finiteRawNormFactor F ζ hζ P T C S t
  refine ⟨S, hS, G, ?_, ?_⟩
  · intro q b t
    exact finite_raw_restored_covariance F ζ hζ P T C Q hQ S R hR v q b t
  · intro a
    have hden : finiteRawNormFactor F ζ hζ P T C S (fun q : S => a.t q.val) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro q _
      apply Complex.ofReal_ne_zero.mpr
      apply ne_of_gt
      exact Real.rpow_pos_of_pos
        (by exact_mod_cast (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q.val)
          ((C.canonical q.val).borel.coordinate (a.t q.val)))) _
    change v.val a.g =
      ((v.val (R (fun q : S => a.t q.val)).g *
          finiteRawNormFactor F ζ hζ P T C S (fun q : S => a.t q.val)) /
        finiteRawNormFactor F ζ hζ P T C S (fun q : S => a.t q.val)) * _
    rw [mul_div_cancel_right₀ _ hden]
    exact htail R hR a

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

open KPGlobalTorusTensorFibers

theorem rawTensorRestriction_insert
    (C : RawLocalScalarData F ζ hζ P T)
    (S U : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : C.exceptional ⊆ S) (hSU : S ⊆ U) :
    (rawTensorRestriction F ζ hζ P T C U).comp
      (RestrictedTensorSimple.insert
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q))
        C.reference S U hSU) = rawTensorRestriction F ζ hζ P T C S := by
  classical
  apply PiTensorProduct.ext
  ext f a
  change rawFiniteTensorFunctional F ζ hζ P T C U a.t
      (RestrictedTensorSimple.insert
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q))
        C.reference S U hSU (PiTensorProduct.tprod ℂ f)) =
    rawFiniteTensorFunctional F ζ hζ P T C S a.t (PiTensorProduct.tprod ℂ f)
  rw [RestrictedTensorSimple.insert_pure,
    rawFiniteTensorFunctional_tprod F ζ hζ P T C U (hS.trans hSU)
      _ a.raw a.t a.local_lift,
    rawFiniteTensorFunctional_tprod F ζ hζ P T C S hS
      f a.raw a.t a.local_lift]
  apply finprod_congr
  intro q
  by_cases hqS : q ∈ S
  · simp only [dif_pos hqS, dif_pos (hSU hqS)]
  · by_cases hqU : q ∈ U <;> simp only [dif_neg hqS, hqU, ↓reduceDIte]

theorem rawTensorRestriction_range_mono
    (C : RawLocalScalarData F ζ hζ P T)
    (S U : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : C.exceptional ⊆ S) (hSU : S ⊆ U) :
    (rawTensorRestriction F ζ hζ P T C S).range ≤
      (rawTensorRestriction F ζ hζ P T C U).range := by
  rintro y ⟨x, rfl⟩
  refine ⟨RestrictedTensorSimple.insert
    (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    C.reference S U hSU x, ?_⟩
  exact LinearMap.congr_fun (rawTensorRestriction_insert F ζ hζ P T C S U hS hSU) x

theorem rawTensorRestriction_range_directed
    (C : RawLocalScalarData F ζ hζ P T) :
    Directed (· ≤ ·) (fun S : RestrictedTensorSimple.Level C.exceptional =>
      (rawTensorRestriction F ζ hζ P T C S.val).range) := by
  intro S U
  refine ⟨⟨S.val ∪ U.val, S.property.trans Finset.subset_union_left⟩, ?_, ?_⟩
  · exact rawTensorRestriction_range_mono F ζ hζ P T C S.val _
      S.property Finset.subset_union_left
  · exact rawTensorRestriction_range_mono F ζ hζ P T C U.val _
      U.property Finset.subset_union_right

theorem mem_rawTensorRestriction_iSup_iff
    (C : RawLocalScalarData F ζ hζ P T)
    (v : RawEvaluationPoint F ζ hζ → ℂ) :
    (v ∈ ⨆ S : RestrictedTensorSimple.Level C.exceptional,
      (rawTensorRestriction F ζ hζ P T C S.val).range) ↔
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
      (x : RestrictedTensorSimple.Stage
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S),
      rawTensorRestriction F ζ hζ P T C S x = v := by
  letI : Nonempty (RestrictedTensorSimple.Level C.exceptional) :=
    ⟨⟨C.exceptional, le_rfl⟩⟩
  rw [Submodule.mem_iSup_of_directed _
    (rawTensorRestriction_range_directed F ζ hζ P T C)]
  constructor
  · rintro ⟨S, x, hx⟩
    exact ⟨S.val, S.property, x, hx⟩
  · rintro ⟨S, hS, x, hx⟩
    exact ⟨⟨S, hS⟩, x, hx⟩

theorem raw_smooth_restriction_finite_tensor_of_levels
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hlevel : ∀ (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
      (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q),
      v ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q J →
      (fun a : RawEvaluationPoint F ζ hζ => v.val a.g) ∈
        ⨆ S : RestrictedTensorSimple.Level C.exceptional,
          (rawTensorRestriction F ζ hζ P T C S.val).range)
    (f : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
      (x : RestrictedTensorSimple.Stage
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S),
      rawTensorRestriction F ζ hζ P T C S x = rawSmoothRestriction F ζ hζ Q f := by
  let A : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q →ₗ[ℂ]
      (RawEvaluationPoint F ζ hζ → ℂ) :=
    { toFun := fun v a => v.val a.g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W : Submodule ℂ (RawEvaluationPoint F ζ hζ → ℂ) :=
    ⨆ S : RestrictedTensorSimple.Level C.exceptional,
      (rawTensorRestriction F ζ hζ P T C S.val).range
  have hle : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q ≤ W.comap A := by
    apply iSup_le
    intro J v hv
    exact hlevel J v hv
  apply (mem_rawTensorRestriction_iSup_iff F ζ hζ P T C _).mp
  exact hle f.property

theorem raw_smooth_restriction_finite_tensor
    (C : KPGlobalTorusTensorFibers.RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : KPGlobalTorusTensorFibers.IsUnitProductModel F ζ hζ P T Q)
    (f : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
      (x : RestrictedTensorSimple.Stage
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S),
      KPGlobalTorusTensorFibers.rawTensorRestriction F ζ hζ P T C S x =
        KPGlobalTorusTensorFibers.rawSmoothRestriction F ζ hζ Q f := by
  apply raw_smooth_restriction_finite_tensor_of_levels F ζ hζ P T C Q
  intro J v hv
  obtain ⟨S, hS, G, hG, hraw⟩ :=
    raw_smooth_level_joint_covariant_descent F ζ hζ P T C Q hQ J v hv
  obtain ⟨n, c, k, hk⟩ := finite_joint_covariant_function_expansion
    (fun q : S => (C.canonical q.val).heisenberg)
    (fun q : S => C.polarization q.val) G hG
  apply (mem_rawTensorRestriction_iSup_iff F ζ hζ P T C _).mpr
  refine ⟨S, hS, ∑ j : Fin n, c j • PiTensorProduct.tprod ℂ (k j), ?_⟩
  funext a
  rw [rawTensorRestriction_finite_expansion F ζ hζ P T C S n c k a]
  rw [hraw a, hk (fun q : S => a.t q.val)]

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RestrictedTensorIdentification
section






section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

open KPAdelicCoverRestrictedProduct
private theorem raw_diagonal (g : KPGlobalTorusFunctionData.E F ζ hζ)
    (x : RestrictedCover F ζ hζ)
    (hx : scalarQuotient F ζ hζ (amalgamation F ζ hζ x) = g.val) :
    ∀ v, (x v).g 1 0 = 0 ∧ (x v).g 0 1 = 0 := by
  obtain ⟨A, hA, h10, h01⟩ := g.property
  have he : QuotientGroup.mk' (scalarSubgroup F) (restrictedProjection F ζ hζ x) =
      QuotientGroup.mk' (scalarSubgroup F) A := by
    change pglProjection F ζ hζ (scalarQuotient F ζ hζ (amalgamation F ζ hζ x)) = _
    rw [hx, hA]
  obtain ⟨s, ⟨u, hu⟩, hs⟩ := (QuotientGroup.mk'_eq_mk' (scalarSubgroup F)).mp he
  have hm : restrictedProjection F ζ hζ x = A * (Matrix.GeneralLinearGroup.scalar (Fin 2) u)⁻¹ := by
    rw [← hu] at hs
    exact eq_mul_inv_of_mul_eq hs
  have hd : (restrictedProjection F ζ hζ x) 1 0 = 0 ∧
      (restrictedProjection F ζ hζ x) 0 1 = 0 := by
    rw [hm]
    simp [Matrix.GeneralLinearGroup.coe_mul, ← map_inv,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Matrix.scalar, h10, h01]
  intro v
  have h := congrArg (adeleEval F v) hd.1
  have h' := congrArg (adeleEval F v) hd.2
  have hev := restrictedProjection_eval F ζ hζ x v
  have hh := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 1 0) hev
  have hh' := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 0 1) hev
  exact ⟨hh.symm.trans (by simpa [matrixEval] using h),
    hh'.symm.trans (by simpa [matrixEval] using h')⟩

private theorem raw_image_torus (x : RestrictedCover F ζ hζ)
    (hd : ∀ v, (x v).g 1 0 = 0 ∧ (x v).g 0 1 = 0) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ x) ∈ KPGlobalTorusFunctionData.E F ζ hζ := by
  refine ⟨restrictedProjection F ζ hζ x, rfl, ?_, ?_⟩
  · apply Prod.ext
    · funext w; exact (hd (Sum.inl w)).1
    · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).1
  · apply Prod.ext
    · funext w; exact (hd (Sum.inl w)).2
    · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).2

private theorem arch_mem_B (x : RestrictedCover F ζ hζ)
    (hd : ∀ v, (x v).g 1 0 = 0 ∧ (x v).g 0 1 = 0)
    (hf : ∀ q, x (Sum.inr q) = 1) :
    (⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ x), raw_image_torus F ζ hζ x hd⟩ :
      KPGlobalTorusFunctionData.E F ζ hζ) ∈ KPGlobalProductPolarizationCharacter.B F ζ hζ P := by
  let e : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ x), raw_image_torus F ζ hζ x hd⟩
  change ∀ v, KPGlobalCubicIdelePairing.classComparison F
    (KPGlobalProductPolarizationCharacter.pD F ζ hζ e) v ∈ (P.localData v).L
  intro v
  cases v with
  | inl w => rw [P.complex_full]; trivial
  | inr q =>
    change KPGlobalCubicIdelePairing.localClass F (Sum.inr q)
      (KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) (KPGlobalTorusFunctionData.p F ζ hζ e)) ∈ _
    have hmat : (restrictedProjection F ζ hζ x) 1 0 = 0 ∧
        (restrictedProjection F ζ hζ x) 0 1 = 0 := by
      constructor
      · apply Prod.ext
        · funext w; exact (hd (Sum.inl w)).1
        · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).1
      · apply Prod.ext
        · funext w; exact (hd (Sum.inl w)).2
        · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).2
    have hr := KPGlobalTorusFunctionData.ratio_formula F
      ⟨_, e.property⟩ (restrictedProjection F ζ hζ x) rfl hmat.1 hmat.2
    have heval : KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q)
        (KPGlobalTorusFunctionData.p F ζ hζ e) = 1 := by
      apply Units.ext
      have h := congrArg (adeleEval F (Sum.inr q)) hr
      have hev := restrictedProjection_eval F ζ hζ x (Sum.inr q)
      rw [hf q, map_one] at hev
      have h00 := congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inr q) => M 0 0) hev
      have h11 := congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inr q) => M 1 1) hev
      have h00' : adeleEval F (Sum.inr q) ((restrictedProjection F ζ hζ x) 0 0) = 1 := by
        simpa [matrixEval] using h00
      have h11' : adeleEval F (Sum.inr q) ((restrictedProjection F ζ hζ x) 1 1) = 1 := by
        simpa [matrixEval] using h11
      change adeleEval F (Sum.inr q)
        ((KPGlobalTorusFunctionData.torusRatio F ⟨_, e.property⟩ : Ideles F) : Adeles F) = 1
      simpa [map_mul, IsUnit.unit_spec, h00', h11'] using h
    rw [heval, map_one]
    exact (P.localData (Sum.inr q)).L.one_mem

theorem raw_unit_product_covariant_cover
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : KPGlobalTorusTensorFibers.IsUnitProductModel F ζ hζ P T Q)
    (g : KPGlobalTorusFunctionData.E F ζ hζ) :
    ∃ (b : Q.H) (a : KPGlobalTorusTensorFibers.RawEvaluationPoint F ζ hζ),
      g = b.val * a.g := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ) g.val
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (M F ζ hζ) u
  have hxg : scalarQuotient F ζ hζ (amalgamation F ζ hζ x) = g.val :=
    (congrArg (scalarQuotient F ζ hζ) hx).trans hu
  have hd := raw_diagonal F ζ hζ g x hxg
  let xi : RestrictedCover F ζ hζ :=
    ⟨fun v => match v with | Sum.inl w => x (Sum.inl w) | Sum.inr _ => 1,
      Filter.Eventually.of_forall (by intro v; cases v <;> simp [compact, Subgroup.one_mem])⟩
  let xf : RestrictedCover F ζ hζ :=
    ⟨fun v => match v with | Sum.inl _ => 1 | Sum.inr q => x (Sum.inr q),
      x.property.mono (by
        intro v hv
        cases v with
        | inl w => trivial
        | inr q => exact hv)⟩
  have hdi : ∀ v, (xi v).g 1 0 = 0 ∧ (xi v).g 0 1 = 0 := by
    intro v; cases v with
    | inl w => exact hd (Sum.inl w)
    | inr q => simp [xi, KPLocalCover.one_g]
  have hdf : ∀ v, (xf v).g 1 0 = 0 ∧ (xf v).g 0 1 = 0 := by
    intro v; cases v with
    | inl w => simp [xf, KPLocalCover.one_g]
    | inr q => exact hd (Sum.inr q)
  let bi : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ xi), raw_image_torus F ζ hζ xi hdi⟩
  have hb : bi ∈ Q.H := by
    rw [hQ.1]
    exact arch_mem_B F ζ hζ P xi hdi (fun _ => rfl)
  let af : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ xf), raw_image_torus F ζ hζ xf hdf⟩
  have ht : ∀ q, KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (xf (Sum.inr q)) ∈
      KPLocalExceptionalConstruction.actualTorus F ζ hζ q := by
    intro q
    refine ⟨(xf (Sum.inr q)).g, rfl, (hdf (Sum.inr q)).1, (hdf (Sum.inr q)).2⟩
  refine ⟨⟨bi, hb⟩, ⟨xf, fun q => ⟨_, ht q⟩, af, fun _ => rfl, fun _ => rfl, rfl⟩, ?_⟩
  apply Subtype.ext
  change g.val = scalarQuotient F ζ hζ (amalgamation F ζ hζ xi) *
    scalarQuotient F ζ hζ (amalgamation F ζ hζ xf)
  rw [← map_mul, ← map_mul, ← hxg]
  congr 2
  apply RestrictedProduct.ext
  intro v
  change x v = xi v * xf v
  cases v <;> simp [xi, xf]

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

theorem raw_formula_inserted_finprod
    (C : RawLocalScalarData F ζ hζ P T)
    (S U : Finset (HeightOneSpectrum (𝓞 F))) (hSU : S ⊆ U)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    (∏ᶠ q : HeightOneSpectrum (𝓞 F), C.evaluation q
        (if h : q ∈ U then
          (if h' : q ∈ S then f ⟨q, h'⟩ else C.reference q) else C.reference q) (t q)) =
      ∏ᶠ q : HeightOneSpectrum (𝓞 F), C.evaluation q
        (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q) := by
  refine finprod_congr fun q => ?_
  by_cases hqS : q ∈ S
  · have hqU : q ∈ U := hSU hqS
    simp only [dif_pos hqU, dif_pos hqS]
  · by_cases hqU : q ∈ U
    · simp only [dif_pos hqU, dif_neg hqS]
    · simp only [dif_neg hqU, dif_neg hqS]

theorem raw_tensor_formula_insertion_agrees_reachable
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (R : ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S),
      RestrictedTensorSimple.Stage
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
          KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q)
    (hR : ∀ S hS, RawTensorFormula F ζ hζ P T C Q S (R S hS))
    (S U : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) (hSU : S ⊆ U)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (g : KPGlobalTorusFunctionData.E F ζ hζ)
    (hraw : ∀ w : InfinitePlace F, raw (Sum.inl w) = 1)
    (ht : ∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)))
    (hg : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val) :
    (((R U (hS.trans hSU)).comp
        (RestrictedTensorSimple.insert
          (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q))
          C.reference S U hSU)) (PiTensorProduct.tprod ℂ f)).val.val g =
      (R S hS (PiTensorProduct.tprod ℂ f)).val.val g := by
  rw [LinearMap.comp_apply, RestrictedTensorSimple.insert_pure]
  rw [hR U (hS.trans hSU)
        (fun j : U => if h : (j : HeightOneSpectrum (𝓞 F)) ∈ S then f ⟨j, h⟩
          else C.reference j) raw t g hraw ht hg,
      hR S hS f raw t g hraw ht hg]
  exact raw_formula_inserted_finprod F ζ hζ P T C S U hSU f t

theorem raw_tensor_formula_insertion_agrees_reachable_linear
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (R : ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S),
      RestrictedTensorSimple.Stage
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
          KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q)
    (hR : ∀ S hS, RawTensorFormula F ζ hζ P T C Q S (R S hS))
    (S U : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) (hSU : S ⊆ U)
    (x : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S)
    (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (g : KPGlobalTorusFunctionData.E F ζ hζ)
    (hraw : ∀ w : InfinitePlace F, raw (Sum.inl w) = 1)
    (ht : ∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)))
    (hg : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val) :
    (((R U (hS.trans hSU)).comp
        (RestrictedTensorSimple.insert
          (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q))
          C.reference S U hSU)) x).val.val g = (R S hS x).val.val g := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    simpa only [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun z : ℂ => c * z)
        (raw_tensor_formula_insertion_agrees_reachable F ζ hζ P T C Q hQ R hR
          S U hS hSU f raw t g hraw ht hg)
  | add x y hx hy =>
    simpa only [map_add, Submodule.coe_add, Pi.add_apply] using congrArg₂ (· + ·) hx hy

theorem scalar_functions_ext_of_covariant_cover
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (A : Set (KPGlobalTorusFunctionData.E F ζ hζ))
    (hA : ∀ g : KPGlobalTorusFunctionData.E F ζ hζ,
      ∃ (b : Q.H) (a : KPGlobalTorusFunctionData.E F ζ hζ), a ∈ A ∧ g = b.val * a)
    (f k : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (hfk : ∀ a ∈ A, f.val a = k.val a) : f = k := by
  apply Subtype.ext
  funext g
  obtain ⟨b, a, ha, rfl⟩ := hA g
  rw [f.property b a, k.property b a, hfk a ha]

def rawReachableTorus : Set (KPGlobalTorusFunctionData.E F ζ hζ) :=
  {g | ∃ (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q),
    (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) ∧
    (∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) ∧
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val}

theorem raw_tensor_insertion_compatible_of_covariant_cover
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (R : ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S),
      RestrictedTensorSimple.Stage
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
          KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q)
    (hR : ∀ S hS, RawTensorFormula F ζ hζ P T C Q S (R S hS))
    (hcover : ∀ g : KPGlobalTorusFunctionData.E F ζ hζ,
      ∃ (b : Q.H) (a : KPGlobalTorusFunctionData.E F ζ hζ),
        a ∈ rawReachableTorus F ζ hζ ∧ g = b.val * a)
    (S U : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) (hSU : S ⊆ U) :
    (R U (hS.trans hSU)).comp
      (RestrictedTensorSimple.insert
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q))
        C.reference S U hSU) = R S hS := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply scalar_functions_ext_of_covariant_cover F ζ hζ Q
    (rawReachableTorus F ζ hζ) hcover
  intro a ha
  obtain ⟨raw, t, hraw, ht, hg⟩ := ha
  exact raw_tensor_formula_insertion_agrees_reachable_linear F ζ hζ P T C Q hQ R hR
    S U hS hSU x raw t a hraw ht hg

theorem rawEvaluation_zero_iff (C : RawLocalScalarData F ζ hζ P T)
    (q : HeightOneSpectrum (𝓞 F))
    (f : KPLocalStoneVonNeumann.InducedModule (C.polarization q)) :
    (∀ t, C.evaluation q f t = 0) ↔ f = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    funext t
    have hd : (Real.rpow
        (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
          ((C.canonical q).borel.coordinate t)) (1 / 6 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.rpow_pos_of_pos
        (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q) _) _)
    exact (div_eq_zero_iff.mp (by simpa only [C.evaluation_formula] using h t)).resolve_right hd
  · rintro rfl t
    simp [C.evaluation_formula]

theorem rawEvaluation_span_dual (C : RawLocalScalarData F ζ hζ P T)
    (q : HeightOneSpectrum (𝓞 F)) :
    Submodule.span ℂ (Set.range (rawEvaluationLinear F ζ hζ P T C q)) = ⊤ := by
  letI := KPLocalStoneVonNeumann.tau_moduleFinite (C.canonical q).heisenberg (C.polarization q)
  apply Submodule.span_eq_top_of_ne_zero
  intro f hf
  obtain ⟨t, ht⟩ := not_forall.mp (fun h => hf ((rawEvaluation_zero_iff F ζ hζ P T C q f).mp h))
  exact ⟨rawEvaluationLinear F ζ hζ P T C q t, ⟨t, rfl⟩, ht⟩

theorem rawFiniteTensor_evaluations_separate (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S)
    (hx : ∀ t : ∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q,
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ
        (fun q : S => rawEvaluationLinear F ζ hζ P T C q.val (t q))) x = 0) : x = 0 := by
  letI := fun q : S => KPLocalStoneVonNeumann.tau_moduleFinite
    (C.canonical q.val).heisenberg (C.polarization q.val)
  let φ : MultilinearMap (RingHom.id ℂ)
      (fun q : S => Module.Dual ℂ (KPLocalStoneVonNeumann.InducedModule (C.polarization q.val))) ℂ :=
    ((LinearMap.applyₗ' ℂ x).comp PiTensorProduct.dualDistrib).compMultilinearMap
      (PiTensorProduct.tprod ℂ)
  have hφ : φ = 0 := by
    apply MultilinearMap.ext_of_span_eq_top
      (g := fun {q : S} t => rawEvaluationLinear F ζ hζ P T C q.val t)
      (fun q => rawEvaluation_span_dual F ζ hζ P T C q.val)
    intro t
    exact hx t
  letI : Module.Free ℂ (RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S) :=
    Module.Free.of_basis (Basis.piTensorProduct
      (fun q : S => Module.Free.chooseBasis ℂ
        (KPLocalStoneVonNeumann.InducedModule (C.polarization q.val))))
  letI : Module.Projective ℂ (RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S) :=
    Module.Projective.of_free
  apply (Module.forall_dual_apply_eq_zero_iff ℂ x).mp
  intro f
  obtain ⟨y, rfl⟩ := (PiTensorProduct.dualDistribEquiv
    (R := ℂ) (M := fun q : S => KPLocalStoneVonNeumann.InducedModule (C.polarization q.val))).surjective f
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c fs =>
    have h := MultilinearMap.congr_fun hφ fs
    change PiTensorProduct.dualDistrib (c • PiTensorProduct.tprod ℂ fs) x = 0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    change c * φ fs = 0
    rw [h, MultilinearMap.zero_apply, mul_zero]
  | add a b ha hb =>
    change PiTensorProduct.dualDistrib (a + b) x = 0
    change PiTensorProduct.dualDistrib a x = 0 at ha
    change PiTensorProduct.dualDistrib b x = 0 at hb
    simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
theorem raw_reference_evaluation_one (C : RawLocalScalarData F ζ hζ P T)
    (q : HeightOneSpectrum (𝓞 F)) : C.evaluation q (C.reference q) 1 = 1 := by
  rw [C.evaluation_formula, C.reference_formula]
  simp only [map_one, Subgroup.one_mem, dite_true, Units.val_one]
  rw [show (⟨1, _⟩ : (C.polarization q).L.comap (C.canonical q).heisenberg.π) = 1 from rfl, map_one]
  simp [KPGlobalCenterRationalCharacter.localAbs]

theorem rawFiniteTensorFunctional_eq_dual_of_trivial_outside (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : ∀ q, q ∉ S → t q = 1) :
    rawFiniteTensorFunctional F ζ hζ P T C S t =
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ
        (fun q : S => rawEvaluationLinear F ζ hζ P T C q.val (t q.val))) := by
  apply PiTensorProduct.ext
  ext f
  have hout : (∏ᶠ q, if q ∈ S then 1 else C.evaluation q (C.reference q) (t q)) = 1 := by
    have he : (fun q => if q ∈ S then (1 : ℂ) else C.evaluation q (C.reference q) (t q)) =
        fun _ => 1 := by
      funext q
      by_cases hq : q ∈ S
      · simp only [if_pos hq]
      · simp only [if_neg hq, ht q hq, raw_reference_evaluation_one F ζ hζ P T C q]
    rw [he]
    exact finprod_one
  simp only [rawFiniteTensorFunctional, PiTensorProduct.lift.tprod,
    MultilinearMap.smul_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, PiTensorProduct.dualDistrib_apply,
    hout, one_smul, LinearMap.compMultilinearMap_apply]

theorem raw_tensor_injective_of_finite_reachability
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (R : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q)
    (hR : RawTensorFormula F ζ hζ P T C Q S R)
    (hreach : ∀ t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q,
      (∀ q, q ∉ S → t q = 1) →
      ∃ (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
        (g : KPGlobalTorusFunctionData.E F ζ hζ),
        (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) ∧
        (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) ∧
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val) :
    Function.Injective R := by
  intro a b hab
  apply sub_eq_zero.mp
  let x := a - b
  have hx : R x = 0 := by simp only [x, map_sub, hab, sub_self]
  apply rawFiniteTensor_evaluations_separate F ζ hζ P T C S x
  intro t
  let t' : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q :=
    fun q => if h : q ∈ S then t ⟨q, h⟩ else 1
  have ht' : ∀ q, q ∉ S → t' q = 1 := fun q hq => dif_neg hq
  obtain ⟨raw, g, hraw, ht, hg⟩ := hreach t' ht'
  have he := rawTensorFormula_eq_functional F ζ hζ P T C Q S hS R hR raw t' g hraw ht hg x
  rw [hx] at he
  have hz : rawFiniteTensorFunctional F ζ hζ P T C S t' x = 0 := he.symm
  rw [rawFiniteTensorFunctional_eq_dual_of_trivial_outside F ζ hζ P T C S t' ht'] at hz
  convert hz using 1
  congr 3
  funext q
  exact congrArg (rawEvaluationLinear F ζ hζ P T C q.val)
    (show t q = t' q.val by simp [t', q.property])

open KPAdelicCoverRestrictedProduct
 def localRaw (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q) :=
  KPLocalCover.centralInjection F ζ hζ (Sum.inr q) (ActualFiniteTorus.sheet F ζ hζ q t) *
    KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (ActualFiniteTorus.coordinate F ζ hζ q t)
private theorem localRaw_spec (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (localRaw F ζ hζ q t) = t.val := by
  rw [localRaw, map_mul]
  exact ((ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.1 t).symm
private theorem localRaw_diagonal (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    (localRaw F ζ hζ q t).g 1 0 = 0 ∧ (localRaw F ζ hζ q t).g 0 1 = 0 := by
  simp [localRaw, KPLocalCover.centralInjection, KPStandardLocalRootLifts.A,
    KPLocalCover.projection, KubotaRankTwo.d, Matrix.mul_apply,
    MonoidHom.coe_mk, OneHom.coe_mk]
  exact ⟨rfl, rfl⟩
 def finiteRawTuple (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q) : RestrictedCover F ζ hζ :=
  ⟨fun v => match v with
    | Sum.inl _ => 1
    | Sum.inr q => if q ∈ S then localRaw F ζ hζ q (t q) else 1,
    by
      apply Filter.eventually_cofinite.mpr
      apply (S.finite_toSet.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)).subset
      intro v hv
      cases v with
      | inl w => exact False.elim (hv (Subgroup.one_mem _))
      | inr q =>
        by_cases hq : q ∈ S
        · exact ⟨q, hq, rfl⟩
        · apply False.elim
          apply hv
          change (if q ∈ S then localRaw F ζ hζ q (t q) else 1) ∈ compact F ζ hζ (Sum.inr q)
          rw [if_neg hq]
          exact (compact F ζ hζ (Sum.inr q)).one_mem⟩
private theorem finiteRawTuple_diagonal (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    restrictedProjection F ζ hζ (finiteRawTuple F ζ hζ S t) 1 0 = 0 ∧
      restrictedProjection F ζ hζ (finiteRawTuple F ζ hζ S t) 0 1 = 0 := by
  have hd (i j : Fin 2) (hij : i ≠ j) :
      restrictedProjection F ζ hζ (finiteRawTuple F ζ hζ S t) i j = 0 := by
    apply Prod.ext
    · funext w
      simp [restrictedProjection, matrixValue, KPAdelicCoverCertificatesRaw.matrixValue,
        KPAdelicCoverCertificatesRaw.matrixEntry, matrixEntry, finiteRawTuple, hij]
      rfl
    · apply RestrictedProduct.ext
      intro q
      change (if q ∈ S then localRaw F ζ hζ q (t q) else 1).g i j = 0
      by_cases hq : q ∈ S
      · rw [if_pos hq]
        fin_cases i <;> fin_cases j <;> simp_all [localRaw_diagonal F ζ hζ q (t q)]
      · simp [hq, hij]
  exact ⟨hd 1 0 (by decide), hd 0 1 (by decide)⟩
theorem raw_finite_tuple_reachable (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : ∀ q, q ∉ S → t q = 1) :
    ∃ (raw : RestrictedCover F ζ hζ) (g : KPGlobalTorusFunctionData.E F ζ hζ),
      (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) ∧
      (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) ∧
      scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) = g.val := by
  let raw := finiteRawTuple F ζ hζ S t
  let a := scalarQuotient F ζ hζ (amalgamation F ζ hζ raw)
  have ha : a ∈ KPGlobalTorusFunctionData.torus F ζ hζ := by
    refine ⟨restrictedProjection F ζ hζ raw, ?_,
      (finiteRawTuple_diagonal F ζ hζ S t).1, (finiteRawTuple_diagonal F ζ hζ S t).2⟩
    rfl
  refine ⟨raw, ⟨a, ha⟩, fun w => rfl, ?_, rfl⟩
  intro q
  change (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
    (if q ∈ S then localRaw F ζ hζ q (t q) else 1)
  by_cases hq : q ∈ S
  · rw [if_pos hq, localRaw_spec]
  · rw [if_neg hq, map_one, ht q hq]
    rfl

theorem raw_tensor_formula_injective
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (R : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q)
    (hR : RawTensorFormula F ζ hζ P T C Q S R) : Function.Injective R := by
  exact raw_tensor_injective_of_finite_reachability F ζ hζ P T C Q S hS R hR
    (fun t ht => raw_finite_tuple_reachable F ζ hζ S t ht)

theorem raw_tensor_family_identification
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (R : ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S),
      RestrictedTensorSimple.Stage
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
          KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q)
    (hR : ∀ S hS, RawTensorFormula F ζ hζ P T C Q S (R S hS)) :
    (∀ S hS, Function.Injective (R S hS)) ∧
    (∀ f : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q,
      ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
        (x : RestrictedTensorSimple.Stage
          (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S),
        R S hS x = f) ∧
    (∀ (S U : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) (hSU : S ⊆ U),
      (R U (hS.trans hSU)).comp
        (RestrictedTensorSimple.insert
          (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q))
          C.reference S U hSU) = R S hS) := by
  have hcover : ∀ g : KPGlobalTorusFunctionData.E F ζ hζ,
      ∃ (b : Q.H) (a : KPGlobalTorusFunctionData.E F ζ hζ),
        a ∈ rawReachableTorus F ζ hζ ∧ g = b.val * a := by
    intro g
    obtain ⟨b, a, hg⟩ :=
      KPGlobalTorusFiniteStagesIdentification.raw_unit_product_covariant_cover
        F ζ hζ P T Q hQ g
    exact ⟨b, a.g, ⟨a.raw, a.t, a.infinite_one, a.local_lift, a.global_lift⟩, hg⟩
  refine ⟨fun S hS => raw_tensor_formula_injective F ζ hζ P T C Q S hS
    (R S hS) (hR S hS), ?_, ?_⟩
  · intro f
    obtain ⟨S, hS, x, hx⟩ :=
      KPGlobalTorusFiniteStagesIdentification.raw_smooth_restriction_finite_tensor
        F ζ hζ P T C Q hQ f
    refine ⟨S, hS, x, ?_⟩
    apply Subtype.ext
    apply scalar_functions_ext_of_covariant_cover F ζ hζ Q
      (rawReachableTorus F ζ hζ) hcover
    intro a ha
    obtain ⟨raw, t, hraw, ht, hg⟩ := ha
    rw [rawTensorFormula_eq_functional F ζ hζ P T C Q S hS
      (R S hS) (hR S hS) raw t a hraw ht hg x]
    exact congrFun hx
      (⟨raw, t, a, hraw, ht, hg⟩ : RawEvaluationPoint F ζ hζ)
  · intro S U hS hSU
    exact raw_tensor_insertion_compatible_of_covariant_cover
      F ζ hζ P T C Q hQ R hR hcover S U hS hSU

end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.ArithmeticCompactGenerators
section







set_option autoImplicit false
noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneTameSphericalFactor

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

theorem kernel_generators_mem_of_actual_compact
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hcompact : (S.iwasawa.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) =
      (actualGoodCompactSplit F ζ hζ q ht).range) :
    S.borel.liftedW ∈ S.iwasawa.compact.toOpenSubgroup ∧
    ∀ x : (valuation (LocalField F q)).integer,
      (S.borel.upperRoot (Multiplicative.ofAdd (x : LocalField F q)) : ActualCover F ζ hζ q) ∈
        S.iwasawa.compact.toOpenSubgroup := by
  constructor
  · change _ ∈ (S.iwasawa.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q))
    rw [hcompact]
    refine ⟨KPStandardLocalRootLifts.integralA F q (-1) *
      KPStandardLocalRootLifts.integralW F q, ?_⟩
    rw [map_mul, (S.openCell S.polarization).weyl_eq]
    change _ = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) *
        KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q))
    rw [map_mul, KPStandardLocalRootLifts.W_eq_compact F ζ hζ q ht]
    have hA := KPStandardLocalRootLifts.A_eq_compact F ζ hζ q ht (-1)
    have hu : KPTameCompact.unitInclusion F q (-1) = -1 := by
      apply Units.ext
      rfl
    rw [hu] at hA
    rw [hA]
    rfl
  · intro x
    change _ ∈ (S.iwasawa.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q))
    rw [hcompact]
    refine ⟨KPStandardLocalRootLifts.integralN F q x, ?_⟩
    rw [(S.openCell S.polarization).upper_eq]
    change _ = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) (x : LocalField F q))
    rw [KPStandardLocalRootLifts.N_eq_compact F ζ hζ q ht x]
    rfl

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ForwardImageEvaluation
section







noncomputable section
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

theorem actualCanonicalForwardMap_evaluation_one_surjective :
    Function.Surjective (fun f : sectionSpace S.borel P .plus 0 ↦
      (actualCanonicalForwardMap F ζ hζ q S P μ hμ f).val 1) := by
  intro v
  obtain ⟨f, _, hf⟩ :=
    KPRankOneForwardTestVector.ActualSource.integer_open_cell_section F ζ hζ q S P v
  refine ⟨f, ?_⟩
  apply Subtype.ext
  funext t
  rw [actualCanonicalForwardMap_eq_integral]
  have he : (fun x : LocalField F q ↦
      (f.val (S.borel.liftedW⁻¹ *
        (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * 1)).val t) =
      ((valuation (LocalField F q)).integer : Set (LocalField F q)).indicator
        (fun _ ↦ v.val t) := by
    funext x
    rw [mul_one, hf]
    by_cases hx : x ∈ (valuation (LocalField F q)).integer <;> simp [hx]
  rw [he, integral_indicator_const _
    (valuation (LocalField F q)).isOpen_integer.measurableSet]
  simp [Measure.real, hμ]

theorem actualCanonicalForwardMap_evaluation_surjective (g : ActualCover F ζ hζ q) :
    Function.Surjective (fun f : sectionSpace S.borel P .plus 0 ↦
      (actualCanonicalForwardMap F ζ hζ q S P μ hμ f).val g) := by
  intro v
  obtain ⟨f, hf⟩ := actualCanonicalForwardMap_evaluation_one_surjective F ζ hζ q S P μ hμ v
  refine ⟨IPlus S.borel P g⁻¹ f, ?_⟩
  have he := actualCanonicalForwardLinear_intertwines F ζ hζ q S P μ hμ g⁻¹ f
  have he' := congrArg (fun z : sectionSpace S.borel P .minus 0 ↦ z.val g) he
  change (actualCanonicalForwardMap F ζ hζ q S P μ hμ
    (IPlus S.borel P g⁻¹ f)).val g = _ at he'
  change (actualCanonicalForwardLinear F ζ hζ q S P μ hμ f).val 1 = v at hf
  exact he'.trans (by simpa [IMinus, principalSeries, vectorRightTranslation] using hf)

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end
