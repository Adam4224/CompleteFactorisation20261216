-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0283
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Conformal
public import DZ436.P0249
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Complex.ParameterMajorantData
section






namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable def seminorm (j : ℕ) (φ : ComplexProjectiveLine → ℂ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ q : ℕ, q ≤ j ∧ ∃ z : ℂ,
    z ∈ Metric.closedBall (0 : ℂ) 1 ∧
      (r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ∨
       r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖)})

noncomputable def ratio (g : ComplexGL2) : ℝ :=
  ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ / bottomRowNormSq g

noncomputable def line (g : ComplexGL2) : ComplexProjectiveLine :=
  if (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 then projectiveInfinity 0
  else projectiveOpen
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)

noncomputable def reconstructedSection (s : ℂ) (φ : ComplexProjectiveLine → ℂ) (g : ComplexGL2) : ℂ :=
  Complex.exp (((4 / 3 : ℂ) + 2 * s) * (Real.log (ratio g) : ℂ)) * φ (line g)

noncomputable def operatorApply {n j : ℕ}
    (c : (q : Fin (j + 1)) → (Fin q.val → Fin n) → (Fin n → ℝ) → ℂ)
    (f : (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) : ℂ :=
  ∑ q : Fin (j + 1), ∑ a : Fin q.val → Fin n,
    c q a u * iteratedFDeriv ℝ q.val f u (fun i => Pi.single (a i) (1 : ℝ))

noncomputable def envelope (p : ℝ) (x : ℂ) : ℝ :=
  Real.rpow (1 + ‖x‖ ^ 2) (-p)

end DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Complex.ProjectiveChartSeminormBounds
section






namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts Set
open scoped ContDiff Matrix.Norms.Elementwise

lemma seminorm_bddAbove (j : ℕ) (φ : ComplexProjectiveLine → ℂ)
    (hop : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity)) :
    BddAbove ({0} ∪ {r : ℝ | ∃ q : ℕ, q ≤ j ∧ ∃ z : ℂ,
      z ∈ Metric.closedBall (0 : ℂ) 1 ∧
        (r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ∨
         r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖)}) := by
  have hb : ∀ q : ℕ, BddAbove
      ((fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖) '' Metric.closedBall 0 1 ∪
       (fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖) '' Metric.closedBall 0 1) := by
    intro q
    apply BddAbove.union
    · exact (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
        (hop.continuous_iteratedFDeriv (by simp)).norm.continuousOn
    · exact (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
        (hinf.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  have hfin : BddAbove (⋃ q ∈ Finset.range (j + 1),
      ((fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖) '' Metric.closedBall 0 1 ∪
       (fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖) '' Metric.closedBall 0 1)) := by
    exact (Finset.finite_toSet _).bddAbove_biUnion.mpr (fun q _ => hb q)
  apply BddAbove.union bddAbove_singleton
  apply hfin.mono
  rintro r ⟨q, hq, z, hz, hr⟩
  apply mem_iUnion₂.mpr
  refine ⟨q, Finset.mem_range.mpr (by omega), ?_⟩
  rcases hr with rfl | rfl
  · exact Or.inl ⟨z, hz, rfl⟩
  · exact Or.inr ⟨z, hz, rfl⟩

lemma seminorm_nonneg (j : ℕ) (φ : ComplexProjectiveLine → ℂ)
    (hop : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity)) :
    0 ≤ seminorm j φ := by
  unfold seminorm
  exact le_csSup (seminorm_bddAbove j φ hop hinf) (Or.inl (mem_singleton 0))

lemma norm_iteratedFDeriv_chart_le_seminorm (j q : ℕ) (hq : q ≤ j)
    (φ : ComplexProjectiveLine → ℂ)
    (hop : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity))
    (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) :
    ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ≤ seminorm j φ ∧
    ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖ ≤ seminorm j φ := by
  constructor
  · exact le_csSup (seminorm_bddAbove j φ hop hinf) (Or.inr ⟨q, hq, z, hz, Or.inl rfl⟩)
  · exact le_csSup (seminorm_bddAbove j φ hop hinf) (Or.inr ⟨q, hq, z, hz, Or.inr rfl⟩)

lemma norm_operatorApply_le {n j : ℕ}
    (c : (q : Fin (j + 1)) → (Fin q.val → Fin n) → (Fin n → ℝ) → ℂ)
    (f : (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) (B : ℝ)
    (hB : ∀ q : Fin (j + 1), ‖iteratedFDeriv ℝ q.val f u‖ ≤ B) :
    ‖operatorApply c f u‖ ≤ (∑ q : Fin (j + 1), ∑ a : Fin q.val → Fin n, ‖c q a u‖) * B := by
  classical
  unfold operatorApply
  calc
    ‖∑ q : Fin (j + 1), ∑ a : Fin q.val → Fin n,
        c q a u * iteratedFDeriv ℝ q.val f u (fun i => Pi.single (a i) (1 : ℝ))‖
      ≤ ∑ q : Fin (j + 1), ∑ a : Fin q.val → Fin n,
          ‖c q a u‖ * B := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro q _
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa using (iteratedFDeriv ℝ q.val f u).le_mul_prod_of_opNorm_le_of_le (hB q)
          (show ∀ i : Fin q.val, ‖Pi.single (a i) (1 : ℝ)‖ ≤ (1 : ℝ) by
            intro i; simp [Pi.norm_single])
    _ = (∑ q : Fin (j + 1), ∑ a : Fin q.val → Fin n, ‖c q a u‖) * B := by
      simp only [Finset.sum_mul]

lemma compact_coefficient_sum_bound {n j : ℕ}
    (U K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKU : K ⊆ U)
    (c : (q : Fin (j + 1)) → (Fin q.val → Fin n) → (Fin n → ℝ) → ℂ)
    (hc : ∀ q a, ContDiffOn ℝ (⊤ : ℕ∞) (c q a) U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u ∈ K,
      (∑ q : Fin (j + 1), ∑ a : Fin q.val → Fin n, ‖c q a u‖) ≤ A := by
  classical
  have hcont : ContinuousOn
      (fun u => ∑ q : Fin (j + 1), ∑ a : Fin q.val → Fin n, ‖c q a u‖) K := by
    apply continuousOn_finsetSum
    intro q _
    apply continuousOn_finsetSum
    intro a _
    exact ((hc q a).continuousOn.mono hKU).norm
  obtain ⟨A, hA⟩ := hK.bddAbove_image hcont
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  intro u hu
  exact (hA ⟨u, hu, rfl⟩).trans (le_max_left _ _)

lemma norm_local_chart_composition_le {n : ℕ} (j q : ℕ) (hq : q ≤ j)
    (φ : ComplexProjectiveLine → ℂ)
    (hop : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity))
    (V : Set (Fin n → ℝ)) (hV : IsOpen V) (u : Fin n → ℝ) (hu : u ∈ V)
    (z : (Fin n → ℝ) → ℂ) (hz : ContDiffOn ℝ (⊤ : ℕ∞) z V)
    (hzu : z u ∈ Metric.closedBall 0 1) (D : ℝ)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ q → ‖iteratedFDeriv ℝ i z u‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ q ((φ ∘ projectiveOpen) ∘ z) u‖ ≤
      q.factorial * seminorm j φ * D ^ q ∧
    ‖iteratedFDeriv ℝ q ((φ ∘ projectiveInfinity) ∘ z) u‖ ≤
      q.factorial * seminorm j φ * D ^ q := by
  have hzat : ContDiffAt ℝ (⊤ : ℕ∞) z u := hz.contDiffAt (hV.mem_nhds hu)
  have hwithin : ∀ i : ℕ, iteratedFDerivWithin ℝ i z V u = iteratedFDeriv ℝ i z u := by
    intro i
    exact iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
      (hzat.of_le (by simp)) hu
  have hbound (g : ℂ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (hgi : ∀ i ≤ q, ‖iteratedFDeriv ℝ i g (z u)‖ ≤ seminorm j φ) :
      ‖iteratedFDeriv ℝ q (g ∘ z) u‖ ≤ q.factorial * seminorm j φ * D ^ q := by
    have he : iteratedFDerivWithin ℝ q (g ∘ z) V u = iteratedFDeriv ℝ q (g ∘ z) u :=
      iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
        ((hg.contDiffAt.comp u hzat).of_le (by simp)) hu
    rw [← he]
    apply norm_iteratedFDerivWithin_comp_le hg.contDiffOn hz (by simp)
      uniqueDiffOn_univ hV.uniqueDiffOn (mapsTo_univ _ _) hu
    · simpa only [iteratedFDerivWithin_univ] using hgi
    · intro i hi hiq
      rw [hwithin]
      exact hD i hi hiq
  constructor
  · apply hbound _ hop
    intro i hi
    exact (norm_iteratedFDeriv_chart_le_seminorm j i (hi.trans hq) φ hop hinf (z u) hzu).1
  · apply hbound _ hinf
    intro i hi
    exact (norm_iteratedFDeriv_chart_le_seminorm j i (hi.trans hq) φ hop hinf (z u) hzu).2

lemma compact_iteratedFDeriv_power_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : E → F) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i : ℕ, 1 ≤ i → i ≤ j →
      ∀ u ∈ K, ‖iteratedFDeriv ℝ i f u‖ ≤ D ^ i := by
  have hcont : ∀ i : ℕ, ContinuousOn (fun u => ‖iteratedFDeriv ℝ i f u‖) K := by
    intro i
    have heq : EqOn (iteratedFDerivWithin ℝ i f U) (iteratedFDeriv ℝ i f) U := by
      intro u hu
      exact iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        ((hf.contDiffAt (hU.mem_nhds hu)).of_le (by simp)) hu
    exact (((hf.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).congr
      (fun u hu => (heq hu).symm)).mono hKU).norm
  have hb : BddAbove (⋃ i ∈ Finset.range (j + 1),
      (fun u => ‖iteratedFDeriv ℝ i f u‖) '' K) :=
    (Finset.finite_toSet _).bddAbove_biUnion.mpr (fun i _ => hK.bddAbove_image (hcont i))
  obtain ⟨A, hA⟩ := hb
  refine ⟨max A 1, le_max_right _ _, ?_⟩
  intro i hi hij u hu
  have hAi : ‖iteratedFDeriv ℝ i f u‖ ≤ A :=
    hA (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), ⟨u, hu, rfl⟩⟩)
  apply hAi.trans
  apply (le_max_left A 1).trans
  exact le_self_pow₀ (le_max_right A 1) (by omega)

end DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Complex.NormalizedRowJetBounds
section






namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open scoped ContDiff Matrix.Norms.Elementwise

open Set

namespace SourceJets

noncomputable def actedRow {n : ℕ} (k : (Fin n → ℝ) → ComplexGL2)
    (p : (Fin 2 → ℂ) × (Fin n → ℝ)) (i : Fin 2) : ℂ :=
  ∑ a : Fin 2, p.1 a * (k p.2 : Matrix (Fin 2) (Fin 2) ℂ) a i

lemma actedRow_contDiffOn {n : ℕ} (U : Set (Fin n → ℝ))
    (k : (Fin n → ℝ) → ComplexGL2)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (k u : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => actedRow k p i) (univ ×ˢ U) := by
  unfold actedRow
  apply ContDiffOn.sum
  intro a _
  apply ContDiffOn.mul
  · exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℂ) a).comp contDiff_fst).contDiffOn
  · have he : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => (k u : Matrix (Fin 2) (Fin 2) ℂ) a i) U :=
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℂ) i).contDiffOn.comp
        ((contDiff_apply ℝ (fun _ : Fin 2 => Fin 2 → ℂ) a).contDiffOn.comp hk (mapsTo_univ _ _))
        (mapsTo_univ _ _))
    exact he.comp contDiff_snd.contDiffOn (fun _ hp => hp.2)

lemma rowRatio_contDiffOn {n : ℕ} (U : Set (Fin n → ℝ))
    (k : (Fin n → ℝ) → ComplexGL2)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (k u : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (a b : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => actedRow k p a / actedRow k p b)
      ((univ ×ˢ U) ∩ {p | actedRow k p b ≠ 0}) := by
  simp only [div_eq_mul_inv]
  apply ((actedRow_contDiffOn U k hk a).mono inter_subset_left).mul
  exact (contDiffOn_inv ℝ).comp
    ((actedRow_contDiffOn U k hk b).mono inter_subset_left)
    (fun _ hp => by simpa using hp.2)

lemma compact_rowRatio_power_bound {n : ℕ} (j : ℕ)
    (U K : Set (Fin n → ℝ)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (k : (Fin n → ℝ) → ComplexGL2)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (k u : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (T : Set (Fin 2 → ℂ)) (hT : IsCompact T) (δ : ℝ) (hδ : 0 < δ)
    (a b : Fin 2) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i : ℕ, 1 ≤ i → i ≤ j →
      ∀ p ∈ (T ×ˢ K) ∩ {p | δ ≤ ‖actedRow k p b‖},
        ‖iteratedFDeriv ℝ i (fun p => actedRow k p a / actedRow k p b) p‖ ≤ D ^ i := by
  have hcont : ContinuousOn (fun p => ‖actedRow k p b‖) (T ×ˢ K) :=
    ((actedRow_contDiffOn U k hk b).continuousOn.mono
      (prod_mono (subset_univ T) hKU)).norm
  have hclosed : IsClosed ((T ×ˢ K) ∩ {p | δ ≤ ‖actedRow k p b‖}) :=
    hcont.preimage_isClosed_of_isClosed (hT.prod hK).isClosed isClosed_Ici
  have hcompact : IsCompact ((T ×ˢ K) ∩ {p | δ ≤ ‖actedRow k p b‖}) :=
    (hT.prod hK).of_isClosed_subset hclosed inter_subset_left
  have hopen : IsOpen ((univ ×ˢ U) ∩ {p | actedRow k p b ≠ 0}) :=
    (actedRow_contDiffOn U k hk b).continuousOn.isOpen_inter_preimage
      (isOpen_univ.prod hU) isOpen_ne
  apply compact_iteratedFDeriv_power_bound j _ _ hopen hcompact _ _
    (rowRatio_contDiffOn U k hk a b)
  intro p hp
  refine ⟨⟨mem_univ _, hKU hp.1.2⟩, ?_⟩
  intro he
  have : δ ≤ ‖actedRow k p b‖ := hp.2
  rw [he, norm_zero] at this
  exact (not_le_of_gt hδ) this

private lemma slice_derivative_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (V : Set (E × F)) (hV : IsOpen V) (f : E × F → G)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (r : E) (u : F)
    (hu : (r, u) ∈ V) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun v => f (r, v)) u‖ ≤
      ‖iteratedFDeriv ℝ i f (r, u)‖ := by
  let L : F →L[ℝ] E × F := ContinuousLinearMap.inr ℝ E F
  let a : E × F := (r, 0)
  let W : Set (E × F) := (fun p => p + a) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_id.add continuous_const)
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => f (p + a)) W :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hp => hp)
  have hLu : L u ∈ W := by simpa [L, W, a] using hu
  have he := L.iteratedFDerivWithin_comp_right hf' hW.uniqueDiffOn
    (hW.preimage L.continuous).uniqueDiffOn hLu (i := i) (by simp)
  have hleft : iteratedFDerivWithin ℝ i ((fun p => f (p + a)) ∘ L) (L ⁻¹' W) u =
      iteratedFDeriv ℝ i (fun v => f (r, v)) u := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv
      (hW.preimage L.continuous).uniqueDiffOn
      (((hf'.comp_continuousLinearMap L).contDiffAt
        ((hW.preimage L.continuous).mem_nhds hLu)).of_le (by simp)) hLu]
    congr 1
    funext v
    simp [L, a]
  have hright : iteratedFDerivWithin ℝ i (fun p => f (p + a)) W (L u) =
      iteratedFDeriv ℝ i f (r, u) := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hW.uniqueDiffOn
      ((hf'.contDiffAt (hW.mem_nhds hLu)).of_le (by simp)) hLu,
      iteratedFDeriv_comp_add_right]
    simp [L, a]
  rw [hleft, hright] at he
  rw [he]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hp : (∏ b : Fin i, ‖L‖) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro b _; exact norm_nonneg _
    · intro b _; exact ContinuousLinearMap.norm_inr_le_one ℝ E F
  simpa using mul_le_mul_of_nonneg_left hp
    (norm_nonneg (iteratedFDeriv ℝ i f (r, u)))

private lemma line_row_form (x : ℂ) (k : ComplexGL2) :
    line (weyl * upperUnipotent x * k) =
      if (k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + x * (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
      then projectiveInfinity 0
      else projectiveOpen (((k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 +
        x * (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) /
        ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + x * (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) := by
  simp [line, weyl, upperUnipotent, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]

 noncomputable def rowLine {n : ℕ} (k : (Fin n → ℝ) → ComplexGL2)
    (r : Fin 2 → ℂ) (u : Fin n → ℝ) : ComplexProjectiveLine :=
  if actedRow k (r, u) 0 = 0 then projectiveInfinity 0
  else projectiveOpen (actedRow k (r, u) 1 / actedRow k (r, u) 0)

private lemma rowLine_infinity {n : ℕ} (k : (Fin n → ℝ) → ComplexGL2)
    (r : Fin 2 → ℂ) (u : Fin n → ℝ) (h : actedRow k (r, u) 1 ≠ 0) :
    rowLine k r u = projectiveInfinity (actedRow k (r, u) 0 / actedRow k (r, u) 1) := by
  unfold rowLine
  split_ifs with h0
  · simp [h0]
  · rw [projective_chart_transition _ (div_ne_zero h0 h), inv_div]

private lemma normalized_line {n : ℕ} (k : (Fin n → ℝ) → ComplexGL2)
    (x : ℂ) (hx : x ≠ 0) (u : Fin n → ℝ) :
    line (weyl * upperUnipotent x * k u) =
      rowLine k ![x⁻¹, 1] u := by
  rw [line_row_form]
  have he (i : Fin 2) : (k u : Matrix (Fin 2) (Fin 2) ℂ) 0 i +
      x * (k u : Matrix (Fin 2) (Fin 2) ℂ) 1 i = x * actedRow k (![x⁻¹, 1], u) i := by
    simp [actedRow, Fin.sum_univ_two]
    field_simp
  rw [he 0, he 1]
  simp [rowLine, hx, mul_div_mul_left]

private lemma unnormalized_line {n : ℕ} (k : (Fin n → ℝ) → ComplexGL2)
    (x : ℂ) (u : Fin n → ℝ) :
    line (weyl * upperUnipotent x * k u) =
      rowLine k ![1, x] u := by
  rw [line_row_form]
  simp [rowLine, actedRow, Fin.sum_univ_two]

private lemma rowRatio_slice_bound {n : ℕ} (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (k : (Fin n → ℝ) → ComplexGL2)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (k u : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (r : Fin 2 → ℂ) (u : Fin n → ℝ) (hu : u ∈ U) (a b : Fin 2)
    (hb : actedRow k (r, u) b ≠ 0) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun v => actedRow k (r, v) a / actedRow k (r, v) b) u‖ ≤
      ‖iteratedFDeriv ℝ i (fun p => actedRow k p a / actedRow k p b) (r, u)‖ := by
  apply slice_derivative_le ((univ ×ˢ U) ∩ {p | actedRow k p b ≠ 0}) _ _
    (rowRatio_contDiffOn U k hk a b) r u ⟨⟨mem_univ _, hu⟩, hb⟩ i
  exact (actedRow_contDiffOn U k hk b).continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod hU) isOpen_ne

private lemma rowLine_derivative_bound {n : ℕ} (j q : ℕ) (hq : q ≤ j)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (k : (Fin n → ℝ) → ComplexGL2)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (k u : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (φ : ComplexProjectiveLine → ℂ)
    (hop : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity))
    (r : Fin 2 → ℂ) (u : Fin n → ℝ) (hu : u ∈ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hr : δ ≤ ‖actedRow k (r, u) 0‖ ∨ δ ≤ ‖actedRow k (r, u) 1‖) (D : ℝ)
    (hD : ∀ a b : Fin 2, δ ≤ ‖actedRow k (r, u) b‖ →
      ∀ i : ℕ, 1 ≤ i → i ≤ q →
      ‖iteratedFDeriv ℝ i (fun p => actedRow k p a / actedRow k p b) (r, u)‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ q (fun v => φ (rowLine k r v)) u‖ ≤
      q.factorial * seminorm j φ * D ^ q := by
  have hchart (a b : Fin 2) (hb : δ ≤ ‖actedRow k (r, u) b‖)
      (hab : ‖actedRow k (r, u) a‖ ≤ ‖actedRow k (r, u) b‖) :
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ u ∈ V ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun v => actedRow k (r, v) a / actedRow k (r, v) b) V ∧
        (actedRow k (r, u) a / actedRow k (r, u) b) ∈ Metric.closedBall 0 1 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ q →
          ‖iteratedFDeriv ℝ i (fun v => actedRow k (r, v) a / actedRow k (r, v) b) u‖ ≤ D ^ i) ∧
        V ⊆ {v | actedRow k (r, v) b ≠ 0} := by
    have hbn : actedRow k (r, u) b ≠ 0 := by
      intro he; rw [he, norm_zero] at hb; exact (not_le_of_gt hδ) hb
    let V := U ∩ {v | actedRow k (r, v) b ≠ 0}
    have hvcont : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => actedRow k (r, v) b) U :=
      (actedRow_contDiffOn U k hk b).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun v hv => ⟨mem_univ _, hv⟩)
    have hvopen : IsOpen V := hvcont.continuousOn.isOpen_inter_preimage hU isOpen_ne
    have hz : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun v => actedRow k (r, v) a / actedRow k (r, v) b) V :=
      (rowRatio_contDiffOn U k hk a b).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun v hv => ⟨⟨mem_univ _, hv.1⟩, hv.2⟩)
    refine ⟨V, hvopen, ⟨hu, hbn⟩, hz, ?_, ?_, inter_subset_right⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_div]
      exact (div_le_one (norm_pos_iff.mpr hbn)).mpr hab
    · intro i hi hiq
      exact (rowRatio_slice_bound U hU k hk r u hu a b hbn i).trans (hD a b hb i hi hiq)
  by_cases h01 : ‖actedRow k (r, u) 1‖ ≤ ‖actedRow k (r, u) 0‖
  · have hb : δ ≤ ‖actedRow k (r, u) 0‖ := by
      rcases hr with hr | hr
      · exact hr
      · exact hr.trans h01
    obtain ⟨V, hV, huV, hz, hzu, hDz, hVb⟩ := hchart 1 0 hb h01
    have he : (fun v => φ (rowLine k r v)) =ᶠ[nhds u]
        ((φ ∘ projectiveOpen) ∘ (fun v => actedRow k (r, v) 1 / actedRow k (r, v) 0)) := by
      filter_upwards [hV.mem_nhds huV] with v hv
      have hvb : actedRow k (r, v) 0 ≠ 0 := hVb hv
      simp [rowLine, hvb, Function.comp_def]
    rw [(he.iteratedFDeriv ℝ q).self_of_nhds]
    exact (norm_local_chart_composition_le j q hq φ hop hinf V hV u huV _ hz hzu D hDz).1
  · have h10 : ‖actedRow k (r, u) 0‖ ≤ ‖actedRow k (r, u) 1‖ := le_of_lt (lt_of_not_ge h01)
    have hb : δ ≤ ‖actedRow k (r, u) 1‖ := by
      rcases hr with hr | hr
      · exact hr.trans h10
      · exact hr
    obtain ⟨V, hV, huV, hz, hzu, hDz, hVb⟩ := hchart 0 1 hb h10
    have he : (fun v => φ (rowLine k r v)) =ᶠ[nhds u]
        ((φ ∘ projectiveInfinity) ∘ (fun v => actedRow k (r, v) 0 / actedRow k (r, v) 1)) := by
      filter_upwards [hV.mem_nhds huV] with v hv
      simp only [Function.comp_apply, rowLine_infinity k r v (hVb hv)]
    rw [(he.iteratedFDeriv ℝ q).self_of_nhds]
    exact (norm_local_chart_composition_le j q hq φ hop hinf V hV u huV _ hz hzu D hDz).2

private lemma actedRow_ne_zero {n : ℕ} (k : (Fin n → ℝ) → ComplexGL2)
    (r : Fin 2 → ℂ) (u : Fin n → ℝ) (hr : r ≠ 0) : actedRow k (r,u) ≠ 0 := by
  intro he
  have hvec : Matrix.vecMul r (k u : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.vecMul 0 (k u : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i
    have hi := congrFun he i
    simpa [Matrix.vecMul, dotProduct, actedRow] using hi
  exact hr (Matrix.vecMul_injective_of_isUnit (Units.isUnit (k u)) hvec)

private lemma rowLine_smooth {n : ℕ}
    (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (k : (Fin n → ℝ) → ComplexGL2)
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (k u : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (φ : ComplexProjectiveLine → ℂ)
    (hop : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity))
    (r : Fin 2 → ℂ) (hr : r ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => φ (rowLine k r u)) U := by
  intro u hu
  have hchart (a b : Fin 2) (hb : actedRow k (r,u) b ≠ 0) :
      ContDiffAt ℝ (⊤ : ℕ∞)
        (fun v => actedRow k (r,v) a / actedRow k (r,v) b) u ∧
      ∀ᶠ v in nhds u, actedRow k (r,v) b ≠ 0 := by
    let V := U ∩ {v | actedRow k (r,v) b ≠ 0}
    have hvcont : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => actedRow k (r,v) b) U :=
      (actedRow_contDiffOn U k hk b).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun v hv => ⟨mem_univ _, hv⟩)
    have hV : IsOpen V := hvcont.continuousOn.isOpen_inter_preimage hU isOpen_ne
    have hz : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun v => actedRow k (r,v) a / actedRow k (r,v) b) V :=
      (rowRatio_contDiffOn U k hk a b).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun v hv => ⟨⟨mem_univ _, hv.1⟩, hv.2⟩)
    refine ⟨hz.contDiffAt (hV.mem_nhds ⟨hu, hb⟩), ?_⟩
    filter_upwards [hV.mem_nhds ⟨hu,hb⟩] with v hv
    exact hv.2
  by_cases h0 : actedRow k (r,u) 0 = 0
  · have h1 : actedRow k (r,u) 1 ≠ 0 := by
      intro h1
      apply actedRow_ne_zero k r u hr
      ext i; fin_cases i <;> simp [h0,h1]
    obtain ⟨hz, he⟩ := hchart 0 1 h1
    apply ((hinf.contDiffAt.comp u hz).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [he] with v hv
    simp only [Function.comp_apply, rowLine_infinity k r v hv]
  · obtain ⟨hz, he⟩ := hchart 1 0 h0
    apply ((hop.contDiffAt.comp u hz).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [he] with v hv
    simp [rowLine, hv, Function.comp_def]

end SourceJets

theorem compact_projective_source_jets (n j : ℕ)
    (U K : Set (Fin n → ℝ)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (g : (Fin n → ℝ) → ComplexGL2)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => (g v : Matrix (Fin 2) (Fin 2) ℂ)) U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : ComplexProjectiveLine → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen) →
      ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity) →
      ∀ x : ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun v => φ (line (weyl * upperUnipotent x * g v))) U ∧
        ∀ q ≤ j, ∀ u ∈ K,
          ‖iteratedFDeriv ℝ q (fun v => φ (line (weyl * upperUnipotent x * g v))) u‖ ≤
            B * seminorm j φ := by
  classical
  let T : Set (Fin 2 → ℂ) := Metric.closedBall 0 1 ∩ {r | 1 ≤ ‖r‖}
  have hT : IsCompact T := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn
      (fun p => max ‖SourceJets.actedRow g p 0‖ ‖SourceJets.actedRow g p 1‖) (T ×ˢ K) :=
    fun p hp => (((SourceJets.actedRow_contDiffOn U g hg 0).continuousOn.mono
      (prod_mono (subset_univ T) hKU)).norm p hp).max
      (((SourceJets.actedRow_contDiffOn U g hg 1).continuousOn.mono
      (prod_mono (subset_univ T) hKU)).norm p hp)
  obtain ⟨δ, hδ, hδb⟩ := (hT.prod hK).exists_forall_le' hcont (a := 0) (by
    intro p hp
    have hr : p.1 ≠ 0 := by
      intro he
      have hh := hp.1.2
      have hh' : (1 : ℝ) ≤ 0 := by simpa [he, T] using hh
      norm_num at hh'
    have hn := SourceJets.actedRow_ne_zero g p.1 p.2 hr
    by_contra hm
    have h0 : SourceJets.actedRow g p 0 = 0 := norm_eq_zero.mp
      (le_antisymm ((le_max_left _ _).trans (le_of_not_gt hm)) (norm_nonneg _))
    have h1 : SourceJets.actedRow g p 1 = 0 := norm_eq_zero.mp
      (le_antisymm ((le_max_right _ _).trans (le_of_not_gt hm)) (norm_nonneg _))
    apply hn
    ext i; fin_cases i <;> simp [h0,h1])
  have hex : ∀ a b : Fin 2, ∃ D : ℝ, 1 ≤ D ∧ ∀ i : ℕ, 1 ≤ i → i ≤ j →
      ∀ p ∈ (T ×ˢ K) ∩ {p | δ ≤ ‖SourceJets.actedRow g p b‖},
        ‖iteratedFDeriv ℝ i (fun p => SourceJets.actedRow g p a / SourceJets.actedRow g p b) p‖ ≤ D ^ i := by
    intro a b
    exact SourceJets.compact_rowRatio_power_bound j U K hU hK hKU g hg T hT δ hδ a b
  choose Ds hDs hDsb using hex
  let D : ℝ := max 1 (∑ a : Fin 2, ∑ b : Fin 2, Ds a b)
  have hD : 1 ≤ D := le_max_left _ _
  have hDsD : ∀ a b, Ds a b ≤ D := by
    intro a b
    apply le_trans _ (le_max_right _ _)
    apply le_trans (Finset.single_le_sum (fun b _ => (by linarith [hDs a b])) (Finset.mem_univ b))
    exact Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => by linarith [hDs a b]))
      (Finset.mem_univ a)
  refine ⟨(j.factorial : ℝ) * D ^ j, by positivity, ?_⟩
  intro φ hop hinf x
  have hsem : 0 ≤ seminorm j φ := seminorm_nonneg j φ hop hinf
  have hrow (r : Fin 2 → ℂ) (hrT : r ∈ T) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun v => φ (SourceJets.rowLine g r v)) U ∧
      ∀ q ≤ j, ∀ u ∈ K,
        ‖iteratedFDeriv ℝ q (fun v => φ (SourceJets.rowLine g r v)) u‖ ≤
          ((j.factorial : ℝ) * D ^ j) * seminorm j φ := by
    have hr : r ≠ 0 := by
      intro he
      have hh := hrT.2
      have hh' : (1 : ℝ) ≤ 0 := by simpa [he, T] using hh
      norm_num at hh'
    refine ⟨SourceJets.rowLine_smooth U hU g hg φ hop hinf r hr, ?_⟩
    intro q hq u hu
    apply (SourceJets.rowLine_derivative_bound j q hq U hU g hg φ hop hinf r u
      (hKU hu) δ hδ (le_max_iff.mp (hδb (r,u) ⟨hrT,hu⟩)) D ?_).trans
    · have hf : (q.factorial : ℝ) ≤ j.factorial := by
        exact_mod_cast Nat.factorial_le hq
      have hp : D ^ q ≤ D ^ j := pow_le_pow_right₀ hD hq
      calc
        (q.factorial : ℝ) * seminorm j φ * D ^ q ≤
            (j.factorial : ℝ) * seminorm j φ * D ^ j := by gcongr
        _ = ((j.factorial : ℝ) * D ^ j) * seminorm j φ := by ring
    · intro a b hb i hi hiq
      exact (hDsb a b i hi (hiq.trans hq) (r,u) ⟨⟨hrT,hu⟩,hb⟩).trans
        (pow_le_pow_left₀ (by linarith [hDs a b]) (hDsD a b) i)
  by_cases hx : ‖x‖ ≤ 1
  · have hrT : (![1,x] : Fin 2 → ℂ) ∈ T := by
      constructor
      · simp only [Metric.mem_closedBall, dist_zero_right]
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
        intro i; fin_cases i <;> simp [hx]
      · simpa using (norm_le_pi_norm (![1,x] : Fin 2 → ℂ) 0)
    simpa only [SourceJets.unnormalized_line] using hrow ![1,x] hrT
  · have hxn : x ≠ 0 := by intro he; simp [he] at hx
    have hxi : ‖x⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hx))
    have hrT : (![x⁻¹,1] : Fin 2 → ℂ) ∈ T := by
      constructor
      · simp only [Metric.mem_closedBall, dist_zero_right]
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
        intro i; fin_cases i
        · simpa using hxi
        · simp
      · simpa using (norm_le_pi_norm (![x⁻¹,1] : Fin 2 → ℂ) 1)
    simpa only [SourceJets.normalized_line g x hxn] using hrow ![x⁻¹,1] hrT

end DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Complex.ScalarWeightJetBounds
section







namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open scoped ContDiff Matrix.Norms.Elementwise

lemma scalar_bottomRowNormSq_pos (g : ComplexGL2) : 0 < bottomRowNormSq g := by
  have hn : 0 ≤ bottomRowNormSq g := by unfold bottomRowNormSq; positivity
  by_contra hp
  have hz : bottomRowNormSq g = 0 := le_antisymm (le_of_not_gt hp) hn
  have h0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    apply norm_eq_zero.mp
    have : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 = 0 := by
      unfold bottomRowNormSq at hz
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖]
    nlinarith [norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)]
  have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    apply norm_eq_zero.mp
    have : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 0 := by
      unfold bottomRowNormSq at hz
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖]
    nlinarith [norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)]
  exact Matrix.GeneralLinearGroup.det_ne_zero g (by simp [Matrix.det_fin_two, h0, h1])

private lemma scalar_entry_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ComplexGL2}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (g v : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (g v : Matrix (Fin 2) (Fin 2) ℂ) i j) U := by
  exact (contDiff_apply ℝ (fun _ : Fin 2 => ℂ) j).contDiffOn.comp
    ((contDiff_apply ℝ (fun _ : Fin 2 => Fin 2 → ℂ) i).contDiffOn.comp hg (Set.mapsTo_univ _ _))
    (Set.mapsTo_univ _ _)

lemma scalar_ratio_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ComplexGL2}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (g v : Matrix (Fin 2) (Fin 2) ℂ)) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v => ratio (g v)) U := by
  have hdet : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (g v : Matrix (Fin 2) (Fin 2) ℂ).det) U := by
    simp only [Matrix.det_fin_two]
    exact ((scalar_entry_contDiffOn hg 0 0).mul (scalar_entry_contDiffOn hg 1 1)).sub
      ((scalar_entry_contDiffOn hg 0 1).mul (scalar_entry_contDiffOn hg 1 0))
  have hnorm := hdet.norm ℂ (fun v _ => Matrix.GeneralLinearGroup.det_ne_zero (g v))
  have hb : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => bottomRowNormSq (g v)) U :=
    ((scalar_entry_contDiffOn hg 1 0).norm_sq ℂ).add ((scalar_entry_contDiffOn hg 1 1).norm_sq ℂ)
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun v => ‖((Matrix.GeneralLinearGroup.det (g v) : ℂˣ) : ℂ)‖ /
      bottomRowNormSq (g v)) U
  exact hnorm.div hb (fun v _ => (scalar_bottomRowNormSq_pos (g v)).ne')

lemma scalar_log_ratio_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ComplexGL2}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (g v : Matrix (Fin 2) (Fin 2) ℂ)) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v => Real.log (ratio (g v))) U := by
  exact (scalar_ratio_contDiffOn hg).log
    (fun v _ => (div_pos (norm_pos_iff.mpr (Units.ne_zero _))
      (scalar_bottomRowNormSq_pos (g v))).ne')

lemma scalar_weight_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (s x : ℂ) {U : Set E} {g : E → ComplexGL2}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (g v : Matrix (Fin 2) (Fin 2) ℂ)) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v =>
      (2 * (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ)) ^ m *
      Complex.exp (((4 / 3 : ℂ) + 2 * s) *
        (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ))) U := by
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => (weyl * upperUnipotent x * g v : Matrix (Fin 2) (Fin 2) ℂ)) U := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun v =>
      (weyl * upperUnipotent x : Matrix (Fin 2) (Fin 2) ℂ) * (g v : Matrix (Fin 2) (Fin 2) ℂ)) U
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    apply ContDiffOn.sum
    intro k _
    exact contDiffOn_const.mul (scalar_entry_contDiffOn hg k j)
  have hl := scalar_log_ratio_contDiffOn (g := fun v => weyl * upperUnipotent x * g v) hprod
  have hc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hl
  exact (contDiffOn_const.mul hc).pow m |>.mul ((contDiffOn_const.mul hc).cexp)

namespace ScalarCompactification

open Set

noncomputable def rowSquare {n : ℕ} (g : (Fin n → ℝ) → ComplexGL2)
    (p : (Fin 2 → ℂ) × (Fin n → ℝ)) : ℝ :=
  ‖SourceJets.actedRow g p 0‖ ^ 2 + ‖SourceJets.actedRow g p 1‖ ^ 2

lemma rowSquare_pos {n : ℕ} (g : (Fin n → ℝ) → ComplexGL2)
    (r : Fin 2 → ℂ) (u : Fin n → ℝ) (hr : r ≠ 0) : 0 < rowSquare g (r,u) := by
  have hrow : Matrix.vecMul r (g u : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    intro h
    apply hr
    apply Matrix.vecMul_injective_of_isUnit (g u).isUnit
    simpa using h
  have hn : 0 ≤ rowSquare g (r,u) := by unfold rowSquare; positivity
  by_contra hp
  have hz : rowSquare g (r,u) = 0 := le_antisymm (le_of_not_gt hp) hn
  apply hrow
  have h0 : SourceJets.actedRow g (r,u) 0 = 0 := by
    apply norm_eq_zero.mp
    unfold rowSquare at hz
    nlinarith [sq_nonneg ‖SourceJets.actedRow g (r,u) 1‖,
      norm_nonneg (SourceJets.actedRow g (r,u) 0)]
  have h1 : SourceJets.actedRow g (r,u) 1 = 0 := by
    apply norm_eq_zero.mp
    unfold rowSquare at hz
    nlinarith [sq_nonneg ‖SourceJets.actedRow g (r,u) 0‖,
      norm_nonneg (SourceJets.actedRow g (r,u) 1)]
  ext i
  fin_cases i
  · simpa [Matrix.vecMul, dotProduct, SourceJets.actedRow] using h0
  · simpa [Matrix.vecMul, dotProduct, SourceJets.actedRow] using h1

noncomputable def logRatio {n : ℕ} (g : (Fin n → ℝ) → ComplexGL2)
    (p : (Fin 2 → ℂ) × (Fin n → ℝ)) : ℝ :=
  Real.log (‖(g p.2 : Matrix (Fin 2) (Fin 2) ℂ).det‖ / rowSquare g p)

lemma logRatio_contDiffOn {n : ℕ} (U : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) → ComplexGL2)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (g u : Matrix (Fin 2) (Fin 2) ℂ)) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (logRatio g) (({r | r ≠ 0}) ×ˢ U) := by
  have hdet : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => (g u : Matrix (Fin 2) (Fin 2) ℂ).det) U := by
    simp only [Matrix.det_fin_two]
    exact ((scalar_entry_contDiffOn hg 0 0).mul (scalar_entry_contDiffOn hg 1 1)).sub
      ((scalar_entry_contDiffOn hg 0 1).mul (scalar_entry_contDiffOn hg 1 0))
  have hd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℂ) × (Fin n → ℝ) => ‖(g p.2 : Matrix (Fin 2) (Fin 2) ℂ).det‖)
      (({r | r ≠ 0}) ×ˢ U) :=
    (hdet.norm ℂ (fun u _ => Matrix.GeneralLinearGroup.det_ne_zero (g u))).comp
      contDiff_snd.contDiffOn (fun _ hp => hp.2)
  have hb : ContDiffOn ℝ (⊤ : ℕ∞) (rowSquare g) (({r | r ≠ 0}) ×ˢ U) :=
    (((SourceJets.actedRow_contDiffOn U g hg 0).norm_sq ℂ).add
      ((SourceJets.actedRow_contDiffOn U g hg 1).norm_sq ℂ)).mono
        (prod_mono (subset_univ _) (Subset.refl _))
  exact (hd.div hb (fun p hp => (rowSquare_pos g p.1 p.2 hp.1).ne')).log
    (fun p hp => (div_pos (norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero (g p.2)))
      (rowSquare_pos g p.1 p.2 hp.1)).ne')

def unitRows : Set (Fin 2 → ℂ) := {r | ‖r 0‖ ^ 2 + ‖r 1‖ ^ 2 = 1}

lemma unitRows_compact : IsCompact unitRows := by
  have hc : IsClosed unitRows := isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : Fin 2 → ℂ) 1).of_isClosed_subset hc
  intro r hr
  simp only [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change ‖r 0‖ ^ 2 + ‖r 1‖ ^ 2 = 1 at hr
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith [norm_nonneg (r 0), norm_nonneg (r 1),
    sq_nonneg ‖r 0‖, sq_nonneg ‖r 1‖]

lemma unitRows_ne_zero {r : Fin 2 → ℂ} (hr : r ∈ unitRows) : r ≠ 0 := by
  intro he
  simp [unitRows, he] at hr

lemma slice_jets_contDiffAt {P E V : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Set (P × E)) (hW : IsOpen W) (f : P × E → V)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) (q : ℕ) (p : P × E) (hp : p ∈ W) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : P × E =>
      iteratedFDeriv ℝ q (fun u => f (p.1,u)) p.2) p := by
  induction q generalizing p with
  | zero =>
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p
        (hf.contDiffAt (hW.mem_nhds hp))
  | succ q ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : P × E =>
        fderiv ℝ (iteratedFDeriv ℝ q (fun u => f (p.1,u))) p.2) p := by
      exact ((ih (p.1,p.2) hp).comp (p,p.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)).fderiv
        (m := (⊤ : ℕ∞)) contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q+1) => E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p hd

abbrev Params := (ℂ × ℝ × ℝ) × (Fin 2 → ℂ)

noncomputable def weight {n : ℕ} (m : ℕ) (g : (Fin n → ℝ) → ComplexGL2)
    (p : Params × (Fin n → ℝ)) : ℂ :=
  (2 * ((p.1.1.2.1 : ℂ) * (logRatio g (p.1.2,p.2) : ℂ) - (p.1.1.2.2 : ℂ))) ^ m *
    Complex.exp (((4 / 3 : ℂ) + 2 * p.1.1.1) * (logRatio g (p.1.2,p.2) : ℂ))

def domain {n : ℕ} (U : Set (Fin n → ℝ)) : Set (Params × (Fin n → ℝ)) :=
  {p | p.1.2 ≠ 0} ∩ (univ ×ˢ U)

lemma domain_open {n : ℕ} (U : Set (Fin n → ℝ)) (hU : IsOpen U) : IsOpen (domain U) :=
  (isOpen_ne.preimage (by fun_prop)).inter (isOpen_univ.prod hU)

lemma weight_contDiffOn {n : ℕ} (m : ℕ) (U : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) → ComplexGL2)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (g u : Matrix (Fin 2) (Fin 2) ℂ)) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weight m g) (domain U) := by
  have hl : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Params × (Fin n → ℝ) => (logRatio g (p.1.2,p.2) : ℂ)) (domain U) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (logRatio_contDiffOn U g hg)).comp
      (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn (fun _ hp => ⟨hp.1,hp.2.2⟩)
  unfold weight
  have hb : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Params × (Fin n → ℝ) => (p.1.1.2.1 : ℂ)) (domain U) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (by fun_prop)
  have hz : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Params × (Fin n → ℝ) => (p.1.1.2.2 : ℂ)) (domain U) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (by fun_prop)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Params × (Fin n → ℝ) => p.1.1.1) (domain U) := by fun_prop
  exact ((contDiffOn_const.mul ((hb.mul hl).sub hz)).pow m).mul
    (((contDiffOn_const.add (contDiffOn_const.mul hs)).mul hl).cexp)

lemma compact_weight_jets {n : ℕ} (j m : ℕ)
    (U K : Set (Fin n → ℝ)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (g : (Fin n → ℝ) → ComplexGL2)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (g u : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : ℂ) (b z : ℝ) (r : Fin 2 → ℂ),
      ‖s‖ ≤ R → b ∈ Icc (0 : ℝ) 1 → z ∈ Icc (0 : ℝ) 1 → r ∈ unitRows →
      ∀ q ≤ j, ∀ u ∈ K,
        ‖iteratedFDeriv ℝ q (fun v => weight m g (((s,b,z),r),v)) u‖ ≤ A := by
  let T : Set Params := ((Metric.closedBall (0 : ℂ) R ×ˢ Icc (0 : ℝ) 1 ×ˢ
    Icc (0 : ℝ) 1) ×ˢ unitRows)
  have hT : IsCompact T :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_Icc.prod isCompact_Icc)).prod unitRows_compact
  have hsub : T ×ˢ K ⊆ domain U := by
    intro p hp
    exact ⟨unitRows_ne_zero hp.1.2, ⟨mem_univ _,hKU hp.2⟩⟩
  have hc (q : ℕ) : ContinuousOn (fun p : Params × (Fin n → ℝ) =>
      ‖iteratedFDeriv ℝ q (fun v => weight m g (p.1,v)) p.2‖) (T ×ˢ K) := by
    intro p hp
    exact ((slice_jets_contDiffAt (domain U) (domain_open U hU) (weight m g)
      (weight_contDiffOn m U g hg) q p (hsub hp)).continuousAt.norm).continuousWithinAt
  have hb : BddAbove (⋃ q ∈ Finset.range (j+1),
      (fun p : Params × (Fin n → ℝ) =>
        ‖iteratedFDeriv ℝ q (fun v => weight m g (p.1,v)) p.2‖) '' (T ×ˢ K)) :=
    (Finset.finite_toSet _).bddAbove_biUnion.mpr (fun q _ => (hT.prod hK).bddAbove_image (hc q))
  obtain ⟨A,hA⟩ := hb
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  intro s b z r hs hb hz hr q hq u hu
  apply le_trans (hA ?_) (le_max_left _ _)
  refine mem_iUnion₂.mpr ⟨q, Finset.mem_range.mpr (by omega), ?_⟩
  refine ⟨(((s,b,z),r),u), ⟨⟨⟨?_,hb,hz⟩,hr⟩,hu⟩,rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hs

noncomputable def normalizedRow (x : ℂ) : Fin 2 → ℂ :=
  ((Real.sqrt (1 + ‖x‖ ^ 2) : ℂ)⁻¹) • ![1,x]

lemma normalizedRow_mem (x : ℂ) : normalizedRow x ∈ unitRows := by
  have ht : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hd : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr ht
  have hd2 := Real.sq_sqrt ht.le
  change ‖normalizedRow x 0‖ ^ 2 + ‖normalizedRow x 1‖ ^ 2 = 1
  simp only [normalizedRow, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, mul_one, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  field_simp
  nlinarith

lemma normalizedRow_log {n : ℕ} (g : (Fin n → ℝ) → ComplexGL2)
    (x : ℂ) (u : Fin n → ℝ) :
    Real.log (ratio (weyl * upperUnipotent x * g u)) =
      logRatio g (normalizedRow x,u) - Real.log (1 + ‖x‖ ^ 2) := by
  have ht : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hd : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr ht
  have hd2 := Real.sq_sqrt ht.le
  have he (i : Fin 2) : SourceJets.actedRow g (normalizedRow x,u) i =
      ((Real.sqrt (1 + ‖x‖ ^ 2) : ℂ)⁻¹) *
        (weyl * upperUnipotent x * g u : Matrix (Fin 2) (Fin 2) ℂ) 1 i := by
    simp [SourceJets.actedRow, normalizedRow, weyl, upperUnipotent,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hb : rowSquare g (normalizedRow x,u) =
      bottomRowNormSq (weyl * upperUnipotent x * g u) / (1 + ‖x‖ ^ 2) := by
    unfold rowSquare bottomRowNormSq
    rw [he 0, he 1]
    simp only [norm_mul, norm_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
      mul_pow, inv_pow, div_pow, Matrix.GeneralLinearGroup.coe_mul, hd2]
    ring
  have hdet : ‖((Matrix.GeneralLinearGroup.det (weyl * upperUnipotent x * g u) : ℂˣ) : ℂ)‖ =
      ‖(g u : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
    change ‖(weyl * upperUnipotent x * g u : Matrix (Fin 2) (Fin 2) ℂ).det‖ = _
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul]
    have hw : (weyl : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
      simp [weyl, Matrix.det_fin_two]
    have hx : (upperUnipotent x : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      simp [upperUnipotent, Matrix.det_fin_two]
    rw [hw, hx]
    simp
  have hbp := scalar_bottomRowNormSq_pos (weyl * upperUnipotent x * g u)
  have hdp := norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero (g u))
  unfold logRatio ratio
  rw [hdet, hb]
  rw [Real.log_div hdp.ne' (div_pos hbp ht).ne', Real.log_div hbp.ne' ht.ne',
    Real.log_div hdp.ne' hbp.ne']
  ring

lemma weight_factorization {n : ℕ} (m : ℕ) (g : (Fin n → ℝ) → ComplexGL2)
    (s x : ℂ) (u : Fin n → ℝ) :
    (2 * (Real.log (ratio (weyl * upperUnipotent x * g u)) : ℂ)) ^ m *
      Complex.exp (((4 / 3 : ℂ) + 2 * s) *
        (Real.log (ratio (weyl * upperUnipotent x * g u)) : ℂ)) =
    ((1 + Real.log (1 + ‖x‖ ^ 2) : ℝ) : ℂ) ^ m *
      Complex.exp (-((4 / 3 : ℂ) + 2 * s) * (Real.log (1 + ‖x‖ ^ 2) : ℂ)) *
        weight m g (((s, (1 + Real.log (1 + ‖x‖ ^ 2))⁻¹,
          Real.log (1 + ‖x‖ ^ 2) / (1 + Real.log (1 + ‖x‖ ^ 2))), normalizedRow x),u) := by
  have ht : 0 ≤ Real.log (1 + ‖x‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])
  have hL : (1 + Real.log (1 + ‖x‖ ^ 2) : ℝ) ≠ 0 := by positivity
  have hLc : ((1 + Real.log (1 + ‖x‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL
  rw [normalizedRow_log]
  unfold weight
  simp only [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_div]
  have hpoly : 2 * ((logRatio g (normalizedRow x,u) : ℂ) -
      (Real.log (1 + ‖x‖ ^ 2) : ℂ)) =
      ((1 + Real.log (1 + ‖x‖ ^ 2) : ℝ) : ℂ) *
        (2 * (((1 + Real.log (1 + ‖x‖ ^ 2) : ℝ) : ℂ)⁻¹ *
          (logRatio g (normalizedRow x,u) : ℂ) -
          (Real.log (1 + ‖x‖ ^ 2) : ℂ) / ((1 + Real.log (1 + ‖x‖ ^ 2) : ℝ) : ℂ))) := by
    field_simp
  rw [hpoly, mul_pow]
  rw [show ((4 / 3 : ℂ) + 2 * s) * ((logRatio g (normalizedRow x,u) : ℂ) -
      (Real.log (1 + ‖x‖ ^ 2) : ℂ)) =
      -((4 / 3 : ℂ) + 2 * s) * (Real.log (1 + ‖x‖ ^ 2) : ℂ) +
      ((4 / 3 : ℂ) + 2 * s) * (logRatio g (normalizedRow x,u) : ℂ) by ring,
    Complex.exp_add]
  ring

lemma factor_norm (m : ℕ) (s x : ℂ) :
    ‖((1 + Real.log (1 + ‖x‖ ^ 2) : ℝ) : ℂ) ^ m *
      Complex.exp (-((4 / 3 : ℂ) + 2 * s) * (Real.log (1 + ‖x‖ ^ 2) : ℂ))‖ =
      (1 + Real.log (1 + ‖x‖ ^ 2)) ^ m * envelope (4 / 3 + 2 * s.re) x := by
  have ht : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hlog : 0 ≤ Real.log (1 + ‖x‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Complex.norm_exp]
  unfold envelope
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos ht]
  congr 2
  simp
  ring

end ScalarCompactification

theorem compact_scalar_weight_jets (n j m : ℕ)
    (U K : Set (Fin n → ℝ)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (g : (Fin n → ℝ) → ComplexGL2)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => (g v : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s x : ℂ), ‖s‖ ≤ R →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun v =>
        (2 * (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ)) ^ m *
          Complex.exp (((4 / 3 : ℂ) + 2 * s) *
            (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ))) U ∧
      ∀ q ≤ j, ∀ u ∈ K,
        ‖iteratedFDeriv ℝ q (fun v =>
          (2 * (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ)) ^ m *
            Complex.exp (((4 / 3 : ℂ) + 2 * s) *
              (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ))) u‖ ≤
        A * (1 + Real.log (1 + ‖x‖ ^ 2)) ^ m * envelope (4 / 3 + 2 * s.re) x := by
  obtain ⟨A,hA,hbound⟩ := ScalarCompactification.compact_weight_jets j m U K hU hK hKU g hg R
  refine ⟨A,hA,?_⟩
  intro s x hs
  refine ⟨scalar_weight_contDiffOn m s x hg,?_⟩
  intro q hq u hu
  let t : ℝ := Real.log (1 + ‖x‖ ^ 2)
  have ht : 0 ≤ t := Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])
  have hL : 0 < 1 + t := by positivity
  have hb : (1+t)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr hL.le, inv_le_one_of_one_le₀ (by linarith)⟩
  have hz : t / (1+t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht hL.le, (div_le_one hL).mpr (by linarith)⟩
  let p : ScalarCompactification.Params :=
    ((s,(1+t)⁻¹,t/(1+t)),ScalarCompactification.normalizedRow x)
  let f : (Fin n → ℝ) → ℂ := fun v => ScalarCompactification.weight m g (p,v)
  let c : ℂ := ((1+t : ℝ) : ℂ)^m *
    Complex.exp (-((4/3 : ℂ) + 2*s) * (t : ℂ))
  have hp : (p,u) ∈ ScalarCompactification.domain U :=
    ⟨ScalarCompactification.unitRows_ne_zero (ScalarCompactification.normalizedRow_mem x),
      ⟨Set.mem_univ _,hKU hu⟩⟩
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) f u :=
    ((ScalarCompactification.weight_contDiffOn m U g hg).contDiffAt
      ((ScalarCompactification.domain_open U hU).mem_nhds hp)).comp u
      (contDiffAt_const.prodMk contDiffAt_id)
  have he : (fun v =>
      (2 * (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ)) ^ m *
        Complex.exp (((4 / 3 : ℂ) + 2 * s) *
          (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ))) = c • f := by
    funext v
    exact ScalarCompactification.weight_factorization m g s x v
  rw [he, iteratedFDeriv_const_smul_apply (hf.of_le (by simp)), norm_smul]
  have hbf : ‖iteratedFDeriv ℝ q f u‖ ≤ A :=
    hbound s ((1+t)⁻¹) (t/(1+t)) (ScalarCompactification.normalizedRow x)
      hs hb hz (ScalarCompactification.normalizedRow_mem x) q hq u hu
  apply (mul_le_mul_of_nonneg_left hbf (norm_nonneg c)).trans_eq
  rw [show ‖c‖ = (1+t)^m * envelope (4/3+2*s.re) x from
    ScalarCompactification.factor_norm m s x]
  dsimp [t]
  ring

end DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Complex.MixedParameterDerivativeFormula
section








section

namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

namespace ParameterJets

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem joints_spatial_jets_at (F : ℂ × E → V) (U : Set E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.univ ×ˢ U)) (n : ℕ)
    (p : ℂ × E) (hp : p.2 ∈ U) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × E =>
      iteratedFDeriv ℝ n (fun x => F (p.1, x)) p.2) p := by
  induction n generalizing p with
  | zero =>
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p
        (hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ _, hp⟩))
  | succ n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × E =>
        fderiv ℝ (iteratedFDeriv ℝ n (fun x => F (p.1, x))) p.2) p := by
      exact ((ih (p.1,p.2) hp).comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).fderiv
        (m := (⊤ : ℕ∞)) contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p hd

private lemma direction_commute (F : E → V) (x : E) (hF : ContDiffAt ℝ (⊤ : ℕ∞) F x)
    (a b : E) :
    fderiv ℝ (fun y => fderiv ℝ F y a) x b =
      fderiv ℝ (fun y => fderiv ℝ F y b) x a := by
  have hd := (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const a),
    fderiv_clm_apply hd (differentiableAt_const b)]
  simpa using hF.isSymmSndFDerivAt (by simp) b a

private lemma jet_succ (F : ℂ × E → V) (U : Set E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.univ ×ˢ U)) (n : ℕ)
    (p : ℂ × E) (hp : p.2 ∈ U) (m : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) (fun y => F (p.1,y)) p.2 m =
      fderiv ℝ (fun q : ℂ × E => iteratedFDeriv ℝ n (fun y => F (q.1,y)) q.2)
        p (0,m 0) (Fin.tail m) := by
  rw [iteratedFDeriv_succ_apply_left]
  have hh : HasFDerivAt (fun y => iteratedFDeriv ℝ n (fun z => F (p.1,z)) y)
      ((fderiv ℝ (fun q : ℂ × E => iteratedFDeriv ℝ n (fun y => F (q.1,y)) q.2) p).comp
        (ContinuousLinearMap.inr ℝ ℂ E)) p.2 := by
    convert ((joints_spatial_jets_at F U hU hF n p hp).differentiableAt (by simp)).hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)) using 1 <;> ext <;> rfl
  rw [hh.fderiv]
  rfl

theorem jet_parameter_direction_commute (F : ℂ × E → V) (U : Set E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.univ ×ˢ U)) (n : ℕ)
    (p : ℂ × E) (hp : p.2 ∈ U) (z : ℂ) :
    fderiv ℝ (fun q : ℂ × E => iteratedFDeriv ℝ n (fun y => F (q.1,y)) q.2)
      p (z,0) =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ F (p.1,y) (z,0)) p.2 := by
  induction n generalizing p with
  | zero =>
    ext m
    rw [← fderiv_continuousMultilinear_apply_const_apply
      ((joints_spatial_jets_at F U hU hF 0 p hp).differentiableAt (by simp))]
    simp only [iteratedFDeriv_zero_apply]
  | succ n ih =>
    let J := fun q : ℂ × E => iteratedFDeriv ℝ n (fun y => F (q.1,y)) q.2
    have hJ := joints_spatial_jets_at F U hU hF n p hp
    let P := fun q : ℂ × E => fderiv ℝ F q (z,0)
    have hP : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.univ ×ˢ U) := by
      exact (hF.fderiv_of_isOpen (isOpen_univ.prod hU) (by simp)).clm_apply contDiffOn_const
    ext m
    rw [← fderiv_continuousMultilinear_apply_const_apply
      ((joints_spatial_jets_at F U hU hF (n+1) p hp).differentiableAt (by simp))]
    have heq : (fun q : ℂ × E => iteratedFDeriv ℝ (n+1) (fun y => F (q.1,y)) q.2 m) =ᶠ[𝓝 p]
        (fun q => fderiv ℝ J q (0,m 0) (Fin.tail m)) := by
      filter_upwards [(isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ p.1, hp⟩] with q hq
      exact jet_succ F U hU hF n q hq.2 m
    rw [heq.fderiv_eq]
    rw [fderiv_continuousMultilinear_apply_const_apply
      (((hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp))]
    rw [direction_commute J p hJ (0,m 0) (z,0)]
    rw [← fderiv_continuousMultilinear_apply_const_apply
      (((hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp))]
    have heq' : (fun q : ℂ × E => fderiv ℝ J q (z,0) (Fin.tail m)) =ᶠ[𝓝 p]
        (fun q => iteratedFDeriv ℝ n (fun y => P (q.1,y)) q.2 (Fin.tail m)) := by
      filter_upwards [(isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ p.1, hp⟩] with q hq
      exact congrArg (fun c => c (Fin.tail m)) (ih q hq.2)
    rw [heq'.fderiv_eq]
    rw [fderiv_continuousMultilinear_apply_const_apply
      ((joints_spatial_jets_at P U hU hP n p hp).differentiableAt (by simp))]
    exact (jet_succ P U hU hP n p hp m).symm

theorem spatial_jet_hasDerivAt (F P : ℂ × E → ℂ) (U : Set E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.univ ×ˢ U))
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.univ ×ˢ U))
    (hd : ∀ t v, v ∈ U → HasDerivAt (fun s => F (s,v)) (P (t,v)) t)
    (n : ℕ) (t : ℂ) (u : E) (hu : u ∈ U) (a : Fin n → E) :
    HasDerivAt (fun s => iteratedFDeriv ℝ n (fun v => F (s,v)) u a)
      (iteratedFDeriv ℝ n (fun v => P (t,v)) u a) t := by
  let J := fun q : ℂ × E => iteratedFDeriv ℝ n (fun v => F (q.1,v)) q.2
  have hJ := joints_spatial_jets_at F U hU hF n (t,u) hu
  have hslice : HasFDerivAt (fun s => J (s,u))
      ((fderiv ℝ J (t,u)).comp (ContinuousLinearMap.inl ℝ ℂ E)) t := by
    convert (hJ.differentiableAt (by simp)).hasFDerivAt.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) u t)) using 1 <;> ext <;> rfl
  have heval : HasFDerivAt (fun s => J (s,u) a)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℂ a).comp
        ((fderiv ℝ J (t,u)).comp (ContinuousLinearMap.inl ℝ ℂ E))) t := by
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℂ a).hasFDerivAt.comp t hslice
  have hdir (z : ℂ) : fderiv ℝ (fun s => J (s,u) a) t z =
      z * iteratedFDeriv ℝ n (fun v => P (t,v)) u a := by
    rw [heval.fderiv]
    change fderiv ℝ J (t,u) (z,0) a = _
    rw [jet_parameter_direction_commute F U hU hF n (t,u) hu z]
    have he : (fun v => fderiv ℝ F (t,v) (z,0)) =ᶠ[𝓝 u] (fun v => z * P (t,v)) := by
      filter_upwards [hU.mem_nhds hu] with v hv
      have hs : HasFDerivAt (fun s => F (s,v))
          ((fderiv ℝ F (t,v)).comp (ContinuousLinearMap.inl ℝ ℂ E)) t := by
        convert ((hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ t,hv⟩)).differentiableAt (by simp)).hasFDerivAt.comp t
          ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) v t)) using 1 <;> ext <;> rfl
      have hh := congrArg (fun L : ℂ →L[ℝ] ℂ => L z)
        (hs.unique ((hd t v hv).hasFDerivAt.restrictScalars ℝ))
      simpa [ContinuousLinearMap.comp_apply, mul_comm] using hh
    rw [(he.iteratedFDeriv ℝ n).self_of_nhds]
    let L : ℂ →L[ℝ] ℂ := (z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    have hps : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => P (t,v)) u :=
      (hP.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨Set.mem_univ t, hu⟩)).comp u
        (contDiffAt_const.prodMk contDiffAt_id)
    exact congrArg (fun M => M a) (L.iteratedFDeriv_comp_left hps (by simp))
  have hcr : fderiv ℝ (fun s => J (s,u) a) t Complex.I =
      Complex.I • fderiv ℝ (fun s => J (s,u) a) t 1 := by
    rw [hdir, hdir]
    simp [smul_eq_mul]
  convert complexOfReal_hasDerivAt heval.differentiableAt hcr using 1
  change iteratedFDeriv ℝ n (fun v => P (t,v)) u a = fderiv ℝ (fun s => J (s,u) a) t 1
  rw [hdir, one_mul]

theorem operator_iteratedDeriv_of_family {n j : ℕ}
    (c : (q : Fin (j+1)) → (Fin q.val → Fin n) → (Fin n → ℝ) → ℂ)
    (F : ℕ → ℂ × (Fin n → ℝ) → ℂ) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hF : ∀ m, ContDiffOn ℝ (⊤ : ℕ∞) (F m) (Set.univ ×ˢ U))
    (hd : ∀ m t v, v ∈ U → HasDerivAt (fun s => F m (s,v)) (F (m+1) (t,v)) t)
    (m : ℕ) (t : ℂ) (u : Fin n → ℝ) (hu : u ∈ U) :
    iteratedDeriv m (fun s => operatorApply c (fun v => F 0 (s,v)) u) t =
      operatorApply c (fun v => F m (t,v)) u := by
  have hdop (k : ℕ) (s : ℂ) : HasDerivAt
      (fun s => operatorApply c (fun v => F k (s,v)) u)
      (operatorApply c (fun v => F (k+1) (s,v)) u) s := by
    unfold operatorApply
    apply HasDerivAt.fun_sum
    intro q hq
    apply HasDerivAt.fun_sum
    intro a ha
    exact (spatial_jet_hasDerivAt (F k) (F (k+1)) U hU (hF k) (hF (k+1)) (hd k)
      q.val s u hu (fun i => Pi.single (a i) (1 : ℝ))).const_mul (c q a u)
  have hh (k : ℕ) : iteratedDeriv k (fun s => operatorApply c (fun v => F 0 (s,v)) u) =
      (fun s => operatorApply c (fun v => F k (s,v)) u) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      exact (hdop k s).deriv
  exact congrFun (hh m) t

end ParameterJets

theorem parameter_weighted_section_hasDerivAt (k : ℕ) (φ : ComplexProjectiveLine → ℂ)
    (g : ComplexGL2) (s : ℂ) :
    HasDerivAt (fun t : ℂ =>
      (2 * (Real.log (ratio g) : ℂ)) ^ k * reconstructedSection t φ g)
      ((2 * (Real.log (ratio g) : ℂ)) ^ (k+1) * reconstructedSection s φ g) s := by
  have hd : HasDerivAt (fun t : ℂ => ((4 / 3 : ℂ) + 2 * t) *
      (Real.log (ratio g) : ℂ)) (2 * (Real.log (ratio g) : ℂ)) s := by
    simpa using (((hasDerivAt_id s).const_mul (2 : ℂ)).const_add (4 / 3 : ℂ)).mul_const
      (Real.log (ratio g) : ℂ)
  convert (hd.cexp.mul_const (φ (line g))).const_mul
      ((2 * (Real.log (ratio g) : ℂ)) ^ k) using 1
  · rfl
  change (2 * (Real.log (ratio g) : ℂ)) ^ (k+1) *
    (Complex.exp (((4 / 3 : ℂ) + 2 * s) * (Real.log (ratio g) : ℂ)) * φ (line g)) = _
  ring

theorem parameter_derivative_operator_formula (n j : ℕ)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (g : (Fin n → ℝ) → ComplexGL2)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => (g v : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (c : (q : Fin (j + 1)) → (Fin q.val → Fin n) → (Fin n → ℝ) → ℂ)
    (φ : ComplexProjectiveLine → ℂ)
    (hop : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity))
    (m : ℕ) (x s : ℂ) (u : Fin n → ℝ) (hu : u ∈ U) :
    iteratedDeriv m (fun t : ℂ => operatorApply c (fun v =>
      reconstructedSection t φ (weyl * upperUnipotent x * g v)) u) s =
    operatorApply c (fun v =>
      (2 * (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ)) ^ m *
        reconstructedSection s φ (weyl * upperUnipotent x * g v)) u := by
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => (weyl * upperUnipotent x * g v : Matrix (Fin 2) (Fin 2) ℂ)) U := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun v =>
      (weyl * upperUnipotent x : Matrix (Fin 2) (Fin 2) ℂ) *
        (g v : Matrix (Fin 2) (Fin 2) ℂ)) U
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    apply ContDiffOn.sum
    intro k _
    have he : ContDiff ℝ (⊤ : ℕ∞)
        (fun M : Matrix (Fin 2) (Fin 2) ℂ => M k j) := by fun_prop
    exact contDiffOn_const.mul (he.comp_contDiffOn hg)
  obtain ⟨B, hB, hsources⟩ := compact_projective_source_jets n 0 U ∅ hU
    isCompact_empty (Set.empty_subset U) g hg
  have hsource := (hsources φ hop hinf x).1
  have hlog := scalar_log_ratio_contDiffOn
    (g := fun v => weyl * upperUnipotent x * g v) hprod
  have hl : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin n → ℝ) =>
      (Real.log (ratio (weyl * upperUnipotent x * g p.2)) : ℂ)) (Set.univ ×ˢ U) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).comp
      contDiff_snd.contDiffOn (fun _ hp => hp.2)
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin n → ℝ) =>
      φ (line (weyl * upperUnipotent x * g p.2))) (Set.univ ×ˢ U) :=
    hsource.comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
  let F : ℕ → ℂ × (Fin n → ℝ) → ℂ := fun k p =>
    (2 * (Real.log (ratio (weyl * upperUnipotent x * g p.2)) : ℂ)) ^ k *
      reconstructedSection p.1 φ (weyl * upperUnipotent x * g p.2)
  have hF (k : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (F k) (Set.univ ×ˢ U) := by
    dsimp [F, reconstructedSection]
    exact ((contDiffOn_const.mul hl).pow k).mul
      ((((contDiffOn_const.add (contDiffOn_const.mul contDiff_fst.contDiffOn)).mul hl).cexp).mul hφ)
  have hd (k : ℕ) (t : ℂ) (v : Fin n → ℝ) (_hv : v ∈ U) :
      HasDerivAt (fun s => F k (s,v)) (F (k+1) (t,v)) t :=
    parameter_weighted_section_hasDerivAt k φ (weyl * upperUnipotent x * g v) t
  simpa only [F, pow_zero, one_mul] using
    ParameterJets.operator_iteratedDeriv_of_family c F U hU hF hd m s u hu

end DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

private lemma log_absorb (m : ℕ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) (hy : 1 ≤ y) :
    (1 + Real.log y) ^ m ≤ (1 + m / ε) ^ m * y ^ ε := by
  have hy0 : 0 ≤ y := le_trans zero_le_one hy
  have hypos : 0 < y := lt_of_lt_of_le one_pos hy
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [pow_zero, Nat.cast_zero, zero_div, add_zero, one_mul]
    exact Real.one_le_rpow hy hε.le
  · have hδpos : 0 < ε / m := div_pos hε (by exact_mod_cast hm)
    have hlog : 1 + Real.log y ≤ (1 + m / ε) * y ^ (ε / m) := by
      have h1 : Real.log y ≤ y ^ (ε / m) / (ε / m) := Real.log_le_rpow_div hy0 hδpos
      have h2 : y ^ (ε / m) / (ε / m) = (m / ε) * y ^ (ε / m) := by
        rw [div_eq_mul_inv, inv_div, mul_comm]
      rw [h2] at h1
      have h3 : (1 : ℝ) ≤ y ^ (ε / m) := Real.one_le_rpow hy hδpos.le
      nlinarith [h1, h3, Real.rpow_nonneg hy0 (ε / m)]
    have hL : 0 ≤ 1 + Real.log y := by
      have := Real.log_nonneg hy; linarith
    calc (1 + Real.log y) ^ m
        ≤ ((1 + m / ε) * y ^ (ε / m)) ^ m := pow_le_pow_left₀ hL hlog m
      _ = (1 + m / ε) ^ m * (y ^ (ε / m)) ^ m := by rw [mul_pow]
      _ = (1 + m / ε) ^ m * y ^ ε := by
            congr 1
            rw [← Real.rpow_natCast (y ^ (ε / m)) m, ← Real.rpow_mul hy0 (ε / m) m]
            congr 1
            field_simp

theorem logarithmic_envelope_absorption (m : ℕ) (a p : ℝ) (hp : p < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (t : ℝ) (x : ℂ), a ≤ t →
      (1 + Real.log (1 + ‖x‖ ^ 2)) ^ m * envelope t x ≤ D * envelope p x := by
  have hε : 0 < a - p := sub_pos.mpr hp
  refine ⟨(1 + m / (a - p)) ^ m, by positivity, ?_⟩
  intro t x hat
  set y : ℝ := 1 + ‖x‖ ^ 2 with hy
  have hy1 : 1 ≤ y := by
    rw [hy]; linarith [sq_nonneg (‖x‖ : ℝ)]
  have hypos : 0 < y := lt_of_lt_of_le one_pos hy1
  have hy0 : 0 ≤ y := hypos.le
  have hLnn : 0 ≤ (1 + Real.log y) ^ m := by
    apply pow_nonneg
    have := Real.log_nonneg hy1; linarith
  have hmain := log_absorb m hε y hy1
  rw [envelope, envelope, ← hy]
  calc (1 + Real.log y) ^ m * y ^ (-t)
      ≤ (1 + Real.log y) ^ m * y ^ (-a) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)) hLnn
    _ ≤ ((1 + m / (a - p)) ^ m * y ^ (a - p)) * y ^ (-a) :=
        mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hy0 (-a))
    _ = (1 + m / (a - p)) ^ m * y ^ (-p) := by
        have hexp : a - p + -a = -p := by ring
        rw [mul_assoc, ← Real.rpow_add hypos (a - p) (-a), hexp]

end DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

open scoped ContDiff

theorem finite_order_product_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (U : Set E) (hU : IsOpen U) (u : E) (hu : u ∈ U)
    (f h : E → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfj : ∀ q ≤ j, ‖iteratedFDeriv ℝ q f u‖ ≤ A)
    (hhj : ∀ q ≤ j, ‖iteratedFDeriv ℝ q h u‖ ≤ B) :
    ∀ q ≤ j, ‖iteratedFDeriv ℝ q (fun v => f v * h v) u‖ ≤
      (2 : ℝ) ^ j * A * B := by
  intro q hq
  have hW := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (s := U) (N := (⊤ : ℕ∞))
    hf hh hU.uniqueDiffOn hu (n := q)
    (by exact_mod_cast (le_top : (q : ℕ∞) ≤ ⊤))
  rw [iteratedFDerivWithin_of_isOpen q hU hu] at hW
  refine hW.trans ?_
  have hbinom : (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)) = (2 : ℝ) ^ q := by
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
    norm_num
  have hfactor :
      ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * A * B
        = (2 : ℝ) ^ q * A * B := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hbinom]
  have hstep :
      ∑ i ∈ Finset.range (q + 1),
          (q.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U u‖ *
            ‖iteratedFDerivWithin ℝ (q - i) h U u‖ ≤ (2 : ℝ) ^ q * A * B := by
    rw [← hfactor]
    refine Finset.sum_le_sum ?_
    intro i hi
    have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hqi : q - i ≤ q := Nat.sub_le _ _
    rw [iteratedFDerivWithin_of_isOpen i hU hu, iteratedFDerivWithin_of_isOpen (q - i) hU hu]
    have hc : (0 : ℝ) ≤ (q.choose i : ℝ) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hfj i (hiq.trans hq)) hc)
      (hhj (q - i) (hqi.trans hq))
      (norm_nonneg _) (mul_nonneg hc hA)
  refine hstep.trans ?_
  have hpow : (2 : ℝ) ^ q ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hq
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hA) hB

end DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant.MatrixWeighted

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open scoped ContDiff Matrix.Norms.Elementwise

namespace ReconstructionEstimates

open Set

theorem seminorm_bddAbove (j : ℕ) (φ : ComplexProjectiveLine → ℂ)
    (hφ₀ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen))
    (hφInf : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity)) :
    BddAbove ({0} ∪ {r : ℝ | ∃ q : ℕ, q ≤ j ∧ ∃ z : ℂ,
      z ∈ Metric.closedBall (0 : ℂ) 1 ∧
        (r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ∨
         r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖)}) := by
  let S : ℕ → Set ℝ := fun q =>
    (fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖) '' Metric.closedBall 0 1 ∪
    (fun z : ℂ => ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖) '' Metric.closedBall 0 1
  have hS : ∀ q, BddAbove (S q) := by
    intro q
    exact bddAbove_union.mpr ⟨
      (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
        ((hφ₀.continuous_iteratedFDeriv (by simp)).norm.continuousOn),
      (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
        ((hφInf.continuous_iteratedFDeriv (by simp)).norm.continuousOn)⟩
  have hB : BddAbove (⋃ q ∈ Set.Iic j, S q) :=
    (Set.finite_Iic j).bddAbove_biUnion.mpr (fun q _ => hS q)
  have hB' : BddAbove ({(0 : ℝ)} ∪ ⋃ q ∈ Set.Iic j, S q) :=
    bddAbove_union.mpr ⟨bddAbove_singleton, hB⟩
  refine hB'.mono ?_
  intro r hr
  rcases hr with hr | ⟨q, hq, z, hz, hr | hr⟩
  · exact Or.inl hr
  · right
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, Or.inl ⟨z, hz, hr.symm⟩⟩⟩
  · right
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, Or.inr ⟨z, hz, hr.symm⟩⟩⟩

theorem seminorm_nonneg (j : ℕ) (φ : ComplexProjectiveLine → ℂ)
    (hφ₀ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen))
    (hφInf : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity)) :
    0 ≤ seminorm j φ := by
  exact le_csSup (seminorm_bddAbove j φ hφ₀ hφInf) (Or.inl (Set.mem_singleton 0))

end ReconstructionEstimates

theorem compact_matrix_weighted_bound (n j : ℕ)
    (U K : Set (Fin n → ℝ)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (g : (Fin n → ℝ) → ComplexGL2)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => (g u : Matrix (Fin 2) (Fin 2) ℂ)) U)
    (c : (q : Fin (j + 1)) → (Fin q.val → Fin n) → (Fin n → ℝ) → ℂ)
    (hc : ∀ q a, ContDiffOn ℝ (⊤ : ℕ∞) (c q a) U)
    (m : ℕ) (R b p : ℝ) (hR : 0 ≤ R) (hp : p < 4 / 3 + 2 * b) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (s : ℂ) (φ : ComplexProjectiveLine → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveOpen) →
      ContDiff ℝ (⊤ : ℕ∞) (φ ∘ projectiveInfinity) →
      ∀ (x : ℂ) (u : Fin n → ℝ), ‖s‖ ≤ R → b ≤ s.re → u ∈ K →
        ‖iteratedDeriv m (fun t : ℂ => operatorApply c (fun v =>
          reconstructedSection t φ (weyl * upperUnipotent x * g v)) u) s‖ ≤
            C * seminorm N φ * envelope p x := by
  classical
  obtain ⟨L, hL, hcoeff⟩ := compact_coefficient_sum_bound U K hK hKU c hc
  obtain ⟨A, hA, hscalar⟩ := MatrixWeighted.compact_scalar_weight_jets
    n j m U K hU hK hKU g hg R hR
  obtain ⟨B, hB, hsource⟩ := MatrixWeighted.compact_projective_source_jets
    n j U K hU hK hKU g hg
  obtain ⟨D, hD, habsorb⟩ := MatrixWeighted.logarithmic_envelope_absorption
    m (4 / 3 + 2 * b) p hp
  refine ⟨L * (2 : ℝ) ^ j * A * B * D, j, by positivity, ?_⟩
  intro s φ hop hinf x u hs hbs hu
  have huU : u ∈ U := hKU hu
  have hsem : 0 ≤ seminorm j φ := seminorm_nonneg j φ hop hinf
  have henv (t : ℝ) : 0 ≤ envelope t x := by
    unfold envelope
    exact Real.rpow_nonneg (by positivity) _
  have henvs := henv (4 / 3 + 2 * s.re)
  have henvp := henv p
  have hlog : 0 ≤ (1 + Real.log (1 + ‖x‖ ^ 2)) ^ m := by
    apply pow_nonneg
    have : 0 ≤ Real.log (1 + ‖x‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])
    linarith
  let f : (Fin n → ℝ) → ℂ := fun v =>
    (2 * (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ)) ^ m *
      Complex.exp (((4 / 3 : ℂ) + 2 * s) *
        (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ))
  let h : (Fin n → ℝ) → ℂ := fun v => φ (line (weyl * upperUnipotent x * g v))
  obtain ⟨hf, hfj⟩ := hscalar s x hs
  obtain ⟨hh, hhj⟩ := hsource φ hop hinf x
  have hprod := MatrixWeighted.finite_order_product_bound j U hU u huU f h hf hh
    (A * (1 + Real.log (1 + ‖x‖ ^ 2)) ^ m * envelope (4 / 3 + 2 * s.re) x)
    (B * seminorm j φ) (by positivity) (by positivity)
    (fun q hq => hfj q hq u hu) (fun q hq => hhj q hq u hu)
  have hdecay := habsorb (4 / 3 + 2 * s.re) x (by linarith)
  have hjets : ∀ q : Fin (j + 1),
      ‖iteratedFDeriv ℝ q.val (fun v => f v * h v) u‖ ≤
        ((2 : ℝ) ^ j * A * B * D) * seminorm j φ * envelope p x := by
    intro q
    calc
      _ ≤ (2 : ℝ) ^ j *
          (A * (1 + Real.log (1 + ‖x‖ ^ 2)) ^ m * envelope (4 / 3 + 2 * s.re) x) *
          (B * seminorm j φ) := hprod q.val (by omega)
      _ = ((2 : ℝ) ^ j * A * B * seminorm j φ) *
          ((1 + Real.log (1 + ‖x‖ ^ 2)) ^ m * envelope (4 / 3 + 2 * s.re) x) := by ring
      _ ≤ ((2 : ℝ) ^ j * A * B * seminorm j φ) * (D * envelope p x) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = _ := by ring
  rw [MatrixWeighted.parameter_derivative_operator_formula n j U hU g hg c φ hop hinf m x s u huU]
  have heq : (fun v =>
      (2 * (Real.log (ratio (weyl * upperUnipotent x * g v)) : ℂ)) ^ m *
        reconstructedSection s φ (weyl * upperUnipotent x * g v)) =
      (fun v => f v * h v) := by
    funext v
    simp only [f, h, reconstructedSection, mul_assoc]
  rw [heq]
  calc
    _ ≤ (∑ q : Fin (j + 1), ∑ a : Fin q.val → Fin n, ‖c q a u‖) *
        (((2 : ℝ) ^ j * A * B * D) * seminorm j φ * envelope p x) :=
      norm_operatorApply_le c _ u _ hjets
    _ ≤ L * (((2 : ℝ) ^ j * A * B * D) * seminorm j φ * envelope p x) :=
      mul_le_mul_of_nonneg_right (hcoeff u hu) (by positivity)
    _ = _ := by ring

end DedekindZetaZeroFree.RepresentationTheory.KPComplexIntertwinerParameterMajorant

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.Complex.SU2CompactLift
section







noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace DedekindZetaZeroFree.KPActualReflectionData.StandardLocalSource
open KPCplxCharacterHaar

theorem complexSU2Embedding_continuous : Continuous complexSU2Embedding := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact continuous_subtype_val

end DedekindZetaZeroFree.KPActualReflectionData.StandardLocalSource

end

end
