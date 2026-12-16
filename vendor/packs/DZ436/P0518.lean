-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0507
public import DZ436.P0425
public import DZ436.P0534
public import DZ436.P0506
public import DZ436.P0479
public import DZ436.P0493
public import DZ436.P0454
public import DZ436.P0475
public import DZ436.P0481

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.IncomingCuspModes.ChartJets
section








noncomputable section
open scoped Classical NumberField BigOperators ContDiff
open Topology MeasureTheory

namespace DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

namespace ChartAnalyticHelpers
open KPContLocalNorm
section Mixed
variable {A E Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
set_option backward.isDefEq.respectTransparency.types false in
private lemma partial_eq (h : A → E → Y) (s : A) (z : E)
 (hh : DifferentiableAt ℝ (Function.uncurry h) (s,z)) :
 fderiv ℝ (h s) z = (fderiv ℝ (Function.uncurry h) (s,z)).comp (ContinuousLinearMap.inr ℝ A E) := by
 exact (hh.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv
set_option backward.isDefEq.respectTransparency.types false in
private lemma mixed_partial (h : A → E → Y) (s : A) (z : E)
 (hh : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry h) (s,z)) (v : A) (w : E) :
 (fderiv ℝ (fun t => fderiv ℝ (h t) z) s) v w =
 (fderiv ℝ (fun x => fderiv ℝ (fun t => h t x) s) z) w v := by
 let H := Function.uncurry h
 let D := fderiv ℝ H
 let L := ContinuousLinearMap.inl ℝ A E
 let R := ContinuousLinearMap.inr ℝ A E
 let CR := (ContinuousLinearMap.compL ℝ E (A × E) Y).flip R
 let CL := (ContinuousLinearMap.compL ℝ A (A × E) Y).flip L
 have hD : HasFDerivAt D (fderiv ℝ D (s,z)) (s,z) :=
   (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp) |>.hasFDerivAt
 have hs : (fun t => fderiv ℝ (h t) z) =ᶠ[𝓝 s]
     (fun t => CR (D (t,z))) := by
   have hn := (hh.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)
   filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hn] with t ht
   exact partial_eq h t z (ht.differentiableAt (by simp))
 have hz : (fun x => fderiv ℝ (fun t => h t x) s) =ᶠ[𝓝 z]
     (fun x => CL (D (s,x))) := by
   have hn := (hh.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)
   filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hn] with x hx
   have hd : HasFDerivAt H (D (s,x)) (s,x) := (hx.differentiableAt (by simp)).hasFDerivAt
   have hleft : HasFDerivAt (fun t : A => H (t,x)) (CL (D (s,x))) s :=
     by convert hd.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s x) using 1 <;> rfl
   exact hleft.fderiv
 have hsd := CR.hasFDerivAt.comp s (hD.comp s (hasFDerivAt_prodMk_left s z))
 have hzd := CL.hasFDerivAt.comp z (hD.comp z (hasFDerivAt_prodMk_right s z))
 have hsde := hsd.fderiv
 have hzde := hzd.fderiv
 dsimp only [Function.comp_def] at hsde hzde
 rw [hs.fderiv_eq, hz.fderiv_eq, hsde, hzde]
 exact (hh.isSymmSndFDerivAt (by simp)).eq (v,0) (0,w)

section Complex
variable [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
set_option backward.isDefEq.respectTransparency.types false in
private lemma partial_snd_hasDeriv (h k : ℂ → E → Y) (U : Set E) (hU : IsOpen U)
 (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Set.univ ×ˢ U))
 (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Set.univ ×ˢ U))
 (hd : ∀ s z, z ∈ U → HasDerivAt (fun t => h t z) (k s z) s)
 (s : ℂ) (z : E) (hz : z ∈ U) :
 HasDerivAt (fun t => fderiv ℝ (h t) z) (fderiv ℝ (k s) z) s := by
 have hlocal := hh.contDiffAt ((isOpen_univ.prod hU).mem_nhds (show (s,z) ∈ Set.univ ×ˢ U from ⟨Set.mem_univ s,hz⟩))
 have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
     (fun q : ℂ × E => h q.1 q.2) (s,z) := hlocal
 have hder : DifferentiableAt ℝ (fun t => fderiv ℝ (h t) z) s := by
   have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
       (Function.uncurry (fun t x => h t x)) (s,z) := hlocal
   exact (h2.fderiv (g := fun _ : ℂ => z) (m := (⊤ : ℕ∞)) contDiffAt_const (by simp)).differentiableAt (by simp)
 have heq : (ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℝ (k s) z)).restrictScalars ℝ =
     fderiv ℝ (fun t => fderiv ℝ (h t) z) s := by
   ext d w
   rw [mixed_partial h s z hlocal d w]
   have ht : (fun x => (fderiv ℝ (fun t => h t x) s) d) =ᶠ[𝓝 z]
       (fun x => d • k s x) := by
     filter_upwards [hU.mem_nhds hz] with x hx
     rw [((hd s x hx).hasFDerivAt.restrictScalars ℝ).fderiv]
     rfl
   have hp := (hk.contDiffAt ((isOpen_univ.prod hU).mem_nhds (show (s,z) ∈ Set.univ ×ˢ U from ⟨Set.mem_univ s,hz⟩))).comp
     z (contDiffAt_const.prodMk contDiffAt_id)
   have hf := hp.differentiableAt (by simp)
   have hswap : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun x t => h t x)) (z,s) :=
     hlocal.comp (z,s) (contDiff_snd.prodMk contDiff_fst).contDiffAt
   have happ := (ContinuousLinearMap.apply ℝ Y d).hasFDerivAt.comp z
     ((hswap.fderiv (g := fun _ : E => s) (m := (⊤ : ℕ∞)) contDiffAt_const (by simp)).differentiableAt (by simp)).hasFDerivAt
   have he : (fderiv ℝ (fun x => (fderiv ℝ (fun t => h t x) s) d) z) w =
       ((fderiv ℝ (fun x => fderiv ℝ (fun t => h t x) s) z) w) d := by
     have he := happ.fderiv
     dsimp only [Function.comp_def] at he
     convert congrArg (fun T : E →L[ℝ] Y => T w) he using 1 <;> rfl
   rw [← he, ht.fderiv_eq]
   have hf' : DifferentiableAt ℝ (k s) z := hf
   change (d • fderiv ℝ (k s) z) w = (fderiv ℝ (d • k s) z) w
   rw [fderiv_const_smul hf' d]
 exact hasFDerivAt_of_restrictScalars ℝ hder.hasFDerivAt heq
end Complex
end Mixed
section CompactDifferentiation
open scoped Topology
open Filter
variable {X Y : Type*} [UniformSpace X] [CompactSpace X]
 [NormedAddCommGroup Y] [NormedSpace ℂ Y]
set_option backward.isDefEq.respectTransparency.types false in
private lemma compact_hasDeriv (h k : ℂ → C(X,Y))
 (hk : Continuous (Function.uncurry (fun t x => k t x)))
 (hd : ∀ t x, HasDerivAt (fun r => h r x) (k t x) t) (s : ℂ) :
 HasDerivAt h (k s) s := by
 apply HasDerivAt.of_isLittleO
 rw [Asymptotics.isLittleO_iff]
 intro c hc
 have hu := Metric.tendstoUniformly_iff.mp (hk.tendstoUniformly (fun t x => k t x) s) c hc
 have hseg : ∀ᶠ t in 𝓝 s, ∀ r ∈ segment ℝ s t, ∀ x : X, ‖k r x - k s x‖ ≤ c := by
   have hs : ∀ᶠ t in 𝓝[Set.univ] s, ∀ x : X, ‖k t x - k s x‖ ≤ c := by
     simpa only [nhdsWithin_univ, dist_eq_norm_sub, norm_sub_rev] using hu.mono (fun t ht x => (ht x).le)
   simpa only [nhdsWithin_univ] using (convex_univ : Convex ℝ (Set.univ : Set ℂ)).eventually_nhdsWithin_segment (Set.mem_univ s) hs
 filter_upwards [hseg] with t ht
 apply (ContinuousMap.norm_le (h t - h s - (t-s) • k s) (mul_nonneg hc.le (norm_nonneg _))).mpr
 intro x
 have H := (convex_segment s t).norm_image_sub_le_of_norm_hasFDerivWithin_le'
   (f := fun r => h r x) (f' := fun r => ContinuousLinearMap.toSpanSingleton ℂ (k r x))
   (φ := ContinuousLinearMap.toSpanSingleton ℂ (k s x)) (C := c)
   (fun r _ => (hd r x).hasFDerivAt.hasFDerivWithinAt)
   (fun r hr => by
     have he : ContinuousLinearMap.toSpanSingleton ℂ (k r x) - ContinuousLinearMap.toSpanSingleton ℂ (k s x) =
       ContinuousLinearMap.toSpanSingleton ℂ (k r x - k s x) := by ext a; simp [smul_sub]
     rw [he, ContinuousLinearMap.norm_toSpanSingleton]
     exact ht r hr x)
   (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)
 simpa using H

end CompactDifferentiation
section Coordinates
 theorem joint_coordinate {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (h : ℂ → Space n → ℂ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Set.univ ×ˢ U))
    (l : List (Fin n)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℂ × Space n => coordinateDerivativeList l (h p.1) p.2) (Set.univ ×ˢ U) := by
  induction l with
  | nil => exact hh
  | cons i l ih =>
    intro p hp
    have hl := ih.contDiffAt ((isOpen_univ.prod hU).mem_nhds hp)
    have hc : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : (ℂ × Space n) × Space n => coordinateDerivativeList l (h q.1.1) q.2) (p,p.2) :=
      hl.comp (p,p.2) (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
    have hd := ContDiffAt.fderiv (f := fun q : ℂ × Space n => coordinateDerivativeList l (h q.1))
      (g := fun q : ℂ × Space n => q.2) (m := (⊤ : ℕ∞)) hc contDiff_snd.contDiffAt (by simp)
    exact (hd.clm_apply contDiffAt_const).contDiffWithinAt

private theorem coordinate_hasDeriv {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (h k : ℂ → Space n → ℂ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Set.univ ×ˢ U))
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Set.univ ×ˢ U))
    (hd : ∀ s x, x ∈ U → HasDerivAt (fun t => h t x) (k s x) s)
    (l : List (Fin n)) (s : ℂ) (x : Space n) (hx : x ∈ U) :
    HasDerivAt (fun t => coordinateDerivativeList l (h t) x)
      (coordinateDerivativeList l (k s) x) s := by
  induction l generalizing s x with
  | nil => exact hd s x hx
  | cons i l ih =>
    have H := partial_snd_hasDeriv (fun t x => coordinateDerivativeList l (h t) x)
      (fun t x => coordinateDerivativeList l (k t) x) U hU
      (joint_coordinate hU h hh l) (joint_coordinate hU k hk l) ih s x hx
    let ev : (Space n →L[ℝ] ℂ) →L[ℂ] ℂ :=
      { toFun := fun L => L (EuclideanSpace.single i 1)
        map_add' := by intro L M; rfl
        map_smul' := by intro c L; rfl
        cont := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous }
    exact ev.hasFDerivAt.comp_hasDerivAt s H

 def jet {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (K : Set (Space n)) (hKU : K ⊆ U) (m : ℕ) (h : ℂ → Space n → ℂ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Set.univ ×ˢ U)) (s : ℂ) : CompactJets K m :=
  fun α => ⟨fun x => coordinateDerivative α (h s) x,
    (((joint_coordinate hU h hh α.directions).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨Set.mem_univ _,hKU hx⟩))).restrict⟩

theorem compact_coordinate_hasDeriv {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (h k : ℂ → Space n → ℂ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Set.univ ×ˢ U))
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Set.univ ×ˢ U))
    (hd : ∀ s x, x ∈ U → HasDerivAt (fun t => h t x) (k s x) s)
    (K : Set (Space n)) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ J : ℂ → CompactJets K m, Differentiable ℂ J ∧
      ∀ s α (x : K), J s α x = coordinateDerivative α (h s) x := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let J := jet hU K hKU m h hh
  let D := jet hU K hKU m k hk
  refine ⟨J, ?_, fun s α x => rfl⟩
  have H (α : MultiIndex n m) (s : ℂ) : HasDerivAt (fun t => J t α) (D s α) s := by
    apply compact_hasDeriv (fun t => J t α) (fun t => D t α) _ _ s
    · exact (joint_coordinate hU k hk α.directions).continuousOn.comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun p => ⟨Set.mem_univ _,hKU p.2.property⟩)
    · intro t x
      exact coordinate_hasDeriv hU h k hh hk hd α.directions t x (hKU x.property)
  exact differentiable_pi.mpr (fun α s => (H α s).differentiableAt)

end Coordinates
private theorem spatial_coordinate_smooth {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (l : List (Fin n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) U := by
  induction l with
  | nil => exact hu
  | cons i l ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem coordinate_const_mul {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (c : ℂ)
    (l : List (Fin n)) : Set.EqOn (coordinateDerivativeList l (fun x => c * u x))
      (fun x => c * coordinateDerivativeList l u x) U := by
  induction l with
  | nil => intro x hx; rfl
  | cons i l ih =>
    intro x hx
    have hd : DifferentiableAt ℝ (coordinateDerivativeList l u) x :=
      ((spatial_coordinate_smooth hU u hu l).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have he : coordinateDerivativeList l (fun x => c * u x) =ᶠ[𝓝 x]
        (fun x => c * coordinateDerivativeList l u x) :=
      (hU.eventually_mem hx).mono (fun y hy => ih hy)
    change fderiv ℝ (coordinateDerivativeList l (fun x => c * u x)) x _ = _
    rw [he.fderiv_eq]
    simpa only [coordinateDerivativeList, ContinuousLinearMap.smul_apply, smul_eq_mul]
      using congrArg (fun L : Space n →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
        (fderiv_const_mul hd c)

private theorem coordinate_congr_on {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {u v : Space n → ℂ} (he : Set.EqOn u v U) (l : List (Fin n)) :
    Set.EqOn (coordinateDerivativeList l u) (coordinateDerivativeList l v) U := by
  induction l with
  | nil => exact he
  | cons i l ih =>
    intro x hx
    have hlocal : coordinateDerivativeList l u =ᶠ[𝓝 x] coordinateDerivativeList l v :=
      (hU.eventually_mem hx).mono (fun y hy => ih hy)
    exact congrArg (fun L : Space n →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) hlocal.fderiv_eq

private theorem affine_exponential_compactJets {n : ℕ} {U : Set (Space n)}
    (hU : IsOpen U) (t ψ₀ ψ₁ : Space n → ℂ)
    (ht : ContDiffOn ℝ (⊤ : ℕ∞) t U)
    (hψ₀ : ContDiffOn ℝ (⊤ : ℕ∞) ψ₀ U) (hψ₁ : ContDiffOn ℝ (⊤ : ℕ∞) ψ₁ U)
    (O : Set ℂ) (a : ℂ → ℂ) (ha : DifferentiableOn ℂ a O)
    (K : Set (Space n)) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ J : ℂ → CompactJets K m, DifferentiableOn ℂ J O ∧
      ∀ s ∈ O, ∀ α (x : K), J s α x = coordinateDerivative α
        (fun y => a s * (Complex.exp (s * t y) * (ψ₀ y + s * ψ₁ y))) x := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let h := fun s y => Complex.exp (s * t y) * (ψ₀ y + s * ψ₁ y)
  let k := fun s y => t y * h s y + Complex.exp (s * t y) * ψ₁ y
  have ht' := ht.comp contDiffOn_snd (fun p : ℂ × Space n => fun hp : p ∈ Set.univ ×ˢ U => hp.2)
  have h₀ := hψ₀.comp contDiffOn_snd (fun p : ℂ × Space n => fun hp : p ∈ Set.univ ×ˢ U => hp.2)
  have h₁ := hψ₁.comp contDiffOn_snd (fun p : ℂ × Space n => fun hp : p ∈ Set.univ ×ˢ U => hp.2)
  have hx : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℂ × Space n => Complex.exp (p.1 * t p.2))
      (Set.univ ×ˢ U) := Complex.contDiff_exp.comp_contDiffOn (contDiffOn_fst.mul ht')
  have hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Set.univ ×ˢ U) :=
    hx.mul (h₀.add (contDiffOn_fst.mul h₁))
  have hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Set.univ ×ˢ U) :=
    (ht'.mul hh).add (hx.mul h₁)
  have hd : ∀ s y, y ∈ U → HasDerivAt (fun r => h r y) (k s y) s := by
    intro s y hy
    have he := (((hasDerivAt_id s).mul_const (t y)).cexp).mul
      (hasDerivAt_const s (ψ₀ y) |>.add ((hasDerivAt_id s).mul_const (ψ₁ y)))
    convert he using 1
    · funext r; dsimp [h]
    · dsimp [k,h]; ring
  obtain ⟨J,hJ,hJspec⟩ := compact_coordinate_hasDeriv hU h k hh hk hd K hK hKU m
  refine ⟨fun s => a s • J s, ha.smul hJ.differentiableOn, ?_⟩
  intro s hs α x
  change a s * J s α x = _
  rw [hJspec]
  have hhs : ContDiffOn ℝ (⊤ : ℕ∞) (h s) U :=
    hh.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨Set.mem_univ _,hy⟩)
  exact (coordinate_const_mul hU _ hhs (a s) α.directions (hKU x.property)).symm

private theorem compact_family_holomorphic {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (O : Set ℂ) (hO : IsOpen O) (j : ℂ → C(X, ℂ))
    (hc : ContinuousOn (fun p : ℂ × X => j p.1 p.2) (O ×ˢ Set.univ))
    (hd : ∀ x : X, DifferentiableOn ℂ (fun z => j z x) O) :
    DifferentiableOn ℂ j O := by
  have hj : ContinuousOn j O := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    let a : O × X → ℂ × X := fun p => (p.1.val,p.2)
    have ha : Continuous a := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact hc.comp_continuous ha (fun p => ⟨p.1.property, Set.mem_univ _⟩)
  intro s hs
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hs)
  let R := r/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hclosed : Metric.closedBall s R ⊆ O :=
    (Metric.closedBall_subset_ball (by dsimp [R]; linarith)).trans hrO
  have hcircle : CircleIntegrable j s R :=
    (hj.mono (Metric.sphere_subset_closedBall.trans hclosed)).circleIntegrable hR.le
  let g : ℂ → C(X,ℂ) := fun w => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    circleIntegral (fun z => (z-w)⁻¹ • j z) s R
  have heq : Set.EqOn g j (Metric.ball s R) := by
    intro w hw
    ext x
    let L : C(X,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
    have hw' : w ∉ Metric.sphere s |R| := by
      rw [abs_of_pos hR]
      intro hh
      exact (ne_of_lt (Metric.mem_ball.mp hw)) hh
    have hi := hcircle.sub_zpow_smul (-1) hw'
    have hL : L (circleIntegral (fun z => (z-w)⁻¹ • j z) s R) =
        circleIntegral (fun z => (z-w)⁻¹ • j z x) s R := by
      rw [circleIntegral, circleIntegral, ← L.intervalIntegral_comp_comm (by simpa using hi.out)]
      simp only [map_smul]
      rfl
    change L ((2 * Real.pi * Complex.I : ℂ)⁻¹ • _) = _
    rw [map_smul, hL]
    exact (((hd x).mono hclosed).mono Metric.closure_ball_subset_closedBall).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  have hg : DifferentiableAt ℂ g s := by
    change DifferentiableAt ℂ (fun w => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      circleIntegral (fun z => (z-w)⁻¹ • j z) s R) s
    exact ((Complex.hasDerivAt_circleIntegral_sub_inv_smul (w := s) hcircle (by
      simpa [abs_of_pos hR] using (ne_of_gt hR).symm)).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt
  have he : g =ᶠ[𝓝 s] j := Filter.eventually_of_mem (Metric.ball_mem_nhds s hR) (fun w hw => heq hw)
  exact (hg.congr_of_eventuallyEq he.symm).differentiableWithinAt

private theorem compact_family_of_local {E : Type*} [TopologicalSpace E]
    (O : Set ℂ) (hO : IsOpen O) (U : Set E) (f : ℂ → E → ℂ)
    (hl : ∀ x ∈ U, ∃ (K : Set E) (hK : IsCompact K), x ∈ interior K ∧ K ⊆ U ∧
      (letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
       ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧ ∀ z ∈ O, ∀ y : K, j z y = f z y.val))
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) :
    letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
    ∃ j : ℂ → C(C,ℂ), DifferentiableOn ℂ j O ∧ ∀ z ∈ O, ∀ x : C, j z x = f z x.val := by
  have hc : ContinuousOn (fun p : ℂ × E => f p.1 p.2) (O ×ˢ U) := by
    intro p hp
    obtain ⟨K,hK,hpK,hKU,j,hj,heq⟩ := hl p.2 hp.2
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcont : ContinuousOn (fun q : ℂ × K => j q.1 q.2) (O ×ˢ Set.univ) :=
      continuous_eval.comp_continuousOn ((hj.continuousOn.comp continuous_fst.continuousOn
        (fun q (hq : q ∈ O ×ˢ (Set.univ : Set K)) => hq.1)).prodMk continuous_snd.continuousOn)
    have hfK : ContinuousOn (fun q : ℂ × E => f q.1 q.2) (O ×ˢ K) := by
      apply continuousOn_iff_continuous_restrict.mpr
      let a : (O ×ˢ K) → ℂ × K := fun q => (q.val.1, ⟨q.val.2,q.property.2⟩)
      have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      exact (hcont.comp_continuous ha (fun q => ⟨q.property.1, Set.mem_univ _⟩)).congr
        (fun q => heq q.val.1 q.property.1 ⟨q.val.2,q.property.2⟩)
    apply (hfK.continuousAt ?_).continuousWithinAt
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (hO.mem_nhds hp.1) (mem_interior_iff_mem_nhds.mp hpK)
  have hd : ∀ x ∈ U, DifferentiableOn ℂ (fun z => f z x) O := by
    intro x hx
    obtain ⟨K,hK,hxK,hKU,j,hj,heq⟩ := hl x hx
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let L : C(K,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ⟨x, interior_subset hxK⟩
    exact (L.differentiable.comp_differentiableOn hj).congr
      (fun z hz => (heq z hz ⟨x,interior_subset hxK⟩).symm)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hcC : ContinuousOn (fun p : ℂ × C => f p.1 p.2.val) (O ×ˢ Set.univ) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,hCU p.2.property⟩)
  have hslice : ∀ z ∈ O, Continuous (fun x : C => f z x.val) := by
    intro z hz
    exact hcC.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hz,Set.mem_univ _⟩)
  let j : ℂ → C(C,ℂ) := fun z => if hz : z ∈ O then ⟨fun x => f z x.val, hslice z hz⟩ else 0
  have hjval : ∀ z ∈ O, ∀ x : C, j z x = f z x.val := by
    intro z hz x
    simp only [j, dif_pos hz]
    rfl
  refine ⟨j,compact_family_holomorphic O hO j ?_ ?_,hjval⟩
  · exact hcC.congr (fun p hp => hjval p.1 hp.1 p.2)
  · intro x
    exact (hd x.val (hCU x.property)).congr (fun z hz => hjval z hz x)

private theorem chartJets_of_local_affine_exponential {n : ℕ} (B : LocalBall n)
    (O : Set ℂ) (hO : IsOpen O) (g : ℂ → Space n → ℂ)
    (hl : ∀ x ∈ B.carrier, ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧ V ⊆ B.carrier ∧
      ∃ t ψ₀ ψ₁ : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) t V ∧
        ContDiffOn ℝ (⊤ : ℕ∞) ψ₀ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) ψ₁ V ∧
        ∃ a : ℂ → ℂ, DifferentiableOn ℂ a O ∧
          ∀ s ∈ O, ∀ y ∈ V, g s y = a s * (Complex.exp (s * t y) * (ψ₀ y + s * ψ₁ y))) :
    KPCutoffSource.ChartSmoothHolomorphicOn B g O := by
  have hsp : ∀ s ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (g s) B.carrier := by
    intro s hs x hx
    obtain ⟨V,hV,hxV,hVB,t,ψ₀,ψ₁,ht,h₀,h₁,a,ha,heq⟩ := hl x hx
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => a s * (Complex.exp (s * t y) * (ψ₀ y + s * ψ₁ y))) V :=
      contDiffOn_const.mul ((Complex.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul ht)).mul (h₀.add (contDiffOn_const.mul h₁)))
    exact ((hc.contDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq
      ((hV.eventually_mem hxV).mono (fun y hy => heq s hs y hy))).contDiffWithinAt
  refine ⟨hsp,?_⟩
  intro C hC hCB m
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hj (α : MultiIndex n m) : ∃ J : ℂ → C(C,ℂ), DifferentiableOn ℂ J O ∧
      ∀ s ∈ O, ∀ x : C, J s x = coordinateDerivative α (g s) x := by
    apply compact_family_of_local O hO B.carrier (fun s x => coordinateDerivative α (g s) x) _ C hC hCB
    intro x hx
    obtain ⟨V,hV,hxV,hVB,t,ψ₀,ψ₁,ht,h₀,h₁,a,ha,heq⟩ := hl x hx
    obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hxV)
    let K := Metric.closedBall x (r/2)
    have hKV : K ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hrV
    have hK : IsCompact K := isCompact_closedBall _ _
    have hxK : x ∈ interior K := mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds x (by positivity))
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨J,hJ,hJspec⟩ := affine_exponential_compactJets hV t ψ₀ ψ₁ ht h₀ h₁ O a ha K hK hKV m
    refine ⟨K,hK,hxK,hKV.trans hVB,fun s => J s α,?_,?_⟩
    · exact (ContinuousLinearMap.proj α).differentiable.comp_differentiableOn hJ
    · intro s hs y
      rw [hJspec s hs α y]
      exact (coordinate_congr_on hV (fun y hy => heq s hs y hy) α.directions (hKV y.property)).symm
  choose J hJ hJspec using hj
  refine ⟨fun s α => J α s, differentiableOn_pi.mpr hJ, ?_⟩
  intro s hs α x
  exact hJspec α s hs x

end ChartAnalyticHelpers

section PointwiseHolomorphy
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (a : Cusps F ζ hζ C R P H U)

theorem incoming_scalar_coefficient_holomorphic (Ω : Set ℂ) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (fun s =>
      (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
        (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s (f s))).val 0) Ω := by
  let E : (rootsOfUnity 3 F → ℂ) →ₗ[ℂ] ℂ :=
    (KPContFlatCuspCoefficientTransition.zeroFiberEvaluation F ζ hζ C R P H U a).comp
      (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a)
  have hsheet : DifferentiableOn ℂ (fun s =>
      KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s (f s)) Ω := by
    apply differentiableOn_pi.mpr
    intro ε
    let g := (KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U a ε).val
    let ev : S →ₗ[ℂ] ℂ :=
      { toFun := fun v => (ι v).val.val.val g
        map_add' := by intro v w; simp only [map_add, Submodule.coe_add, Pi.add_apply]
        map_smul' := by intro c v; simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply] }
    have he := ev.toContinuousLinearMap.differentiable.comp_differentiableOn hf
    have hx := ((differentiableOn_id.mul_const
      (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)).cexp).mul he
    apply hx.congr
    intro s hs
    change KPContFlatCommonLevelKernel.L F ζ hζ U ι s (f s) g = _
    exact KPContFlatCommonLevelKernel.L_formula F ζ hζ U ι s (f s) g
  exact E.toContinuousLinearMap.differentiable.comp_differentiableOn hsheet

theorem incomingValue_scalar_formula (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (z : KPCuspCharts.Coordinates F) :
    incomingValue F ζ hζ C R P H U ι a s v z =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s z.2 *
        (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
          (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s v)).val 0 := by
  unfold incomingValue
  rw [KPContFlatCuspIncomingEvaluation.incoming_formula F ζ hζ C R P H U a ι s hs]
  change KPIncomingCasimir.heightFactor _ s z.2 *
    ((KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v).val z.1.2).val _ = _
  rw [((KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v).val z.1.2).property.2]
  rfl

theorem incomingValue_uniformizing_contDiff (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S) :
    ContDiff ℝ (⊤ : ℕ∞) (incomingValue F ζ hζ C R P H U ι a s v) := by
  have he : incomingValue F ζ hζ C R P H U ι a s v =
      (fun z : KPCuspCharts.Coordinates F =>
        KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s z.2 *
          (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
            (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s v)).val 0) :=
    funext (fun z => incomingValue_scalar_formula F ζ hζ C R P H U ι a s hs v z)
  rw [he]
  unfold KPIncomingCasimir.heightFactor
  have hcast : ContDiff ℝ (⊤ : ℕ∞) (fun z : KPCuspCharts.Coordinates F => (z.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (Complex.contDiff_exp.comp (contDiff_const.mul hcast)).mul contDiff_const

theorem incomingRealization_endLift_formula {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (level F ζ hζ C R P H U) R P H T)
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (x : Covered F ζ hζ C R P H U)
    (l : EndLift F ζ hζ C R P H U buffer x) :
    incomingRealization F ζ hζ C R P H U ι buffer s v x =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ l.sheet : ℂ) *
        incomingValue F ζ hζ C R P H U ι l.cusp s v l.coordinates := by
  have hx : Nonempty (EndLift F ζ hζ C R P H U buffer x) := ⟨l⟩
  change (if h : Nonempty (EndLift F ζ hζ C R P H U buffer x) then
    (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ (Classical.choice h).sheet : ℂ) *
      incomingValue F ζ hζ C R P H U ι (Classical.choice h).cusp s v (Classical.choice h).coordinates
    else 0) = _
  rw [dif_pos hx]
  exact actual_endLift_incoming_transport F ζ hζ C R P H U ι buffer s hs v x _ l

private theorem height_of_coveredPoint {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (level F ζ hζ C R P H U) R P H T)
    (ε : rootsOfUnity 3 F) (z : KPCuspCharts.Coordinates F) (hz : buffer.τ < z.2) :
    height F ζ hζ C R P H U buffer a (coveredPoint F ζ hζ C R P H U a ε z) = z.2 := by
  have hbase : KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
      (coveredPoint F ζ hζ C R P H U a ε z) =
      KPContActualCollarBuffer.chartLift F ζ hζ (level F ζ hζ C R P H U) R P H a z := by
    unfold coveredPoint
    rw [KPContSectorCoveredQuotientVocabulary.q_mk]
    apply Quotient.sound
    refine ⟨1, ε⁻¹, 1, ?_, ?_⟩
    · simp [KPContActualCollarBuffer.chartLift, KPContSectorSmoothFramesSupport.cuspPoint]
    · simp [KPContFlatCuspIncomingEvaluation.atlas, KPContActualCollarBuffer.chartLift]
  unfold height
  rw [hbase]
  exact buffer.height_coordinates a z hz

private theorem physical_incoming_local_formula {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (level F ζ hζ C R P H U) R P H T)
    (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
    (y : KPCuspGenuineMonodromy.SymmetricSpace F)
    (hy : Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
      (level F ζ hζ C R P H U)) (y,
        (H.atlas (level F ζ hζ C R P H U)).representative i) ∈
          ends F ζ hζ C R P H U buffer a) :
    ∃ V : Set (KPCuspGenuineMonodromy.SymmetricSpace F), IsOpen V ∧ y ∈ V ∧
      ∃ ε : rootsOfUnity 3 F, ∃ t : KPCuspGenuineMonodromy.SymmetricSpace F → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) t V ∧
        ∀ y' ∈ V, let x := Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
          (level F ζ hζ C R P H U)) (y', (H.atlas (level F ζ hζ C R P H U)).representative i);
          x ∈ ends F ζ hζ C R P H U buffer a ∧
          height F ζ hζ C R P H U buffer a x = t y' ∧
          ∀ s ∈ KPContinuation.spectralDomain, ∀ v : S,
            incomingRealization F ζ hζ C R P H U ι buffer s v x =
              (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
                (KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s (t y') *
                  (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
                    (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s v)).val 0) := by
  obtain ⟨V,hV,hyV,ε,z,hz,hlift⟩ := actual_end_local_smooth_lift F ζ hζ C R P H U buffer a i y hy
  refine ⟨V,hV,hyV,ε,fun y' => (z y').2,hz.snd,?_⟩
  intro y' hy'
  dsimp only
  obtain ⟨hhigh,hpoint⟩ := hlift y' hy'
  have hheight := height_of_coveredPoint F ζ hζ C R P H U a buffer ε (z y') hhigh
  rw [hpoint] at hheight
  have hmem : Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
      (level F ζ hζ C R P H U)) (y',
        (H.atlas (level F ζ hζ C R P H U)).representative i) ∈
          ends F ζ hζ C R P H U buffer a := by
    change KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
      (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
        (level F ζ hζ C R P H U)) (y', (H.atlas (level F ζ hζ C R P H U)).representative i)) ∈
      KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H buffer.τ a
    have hb : KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
      (coveredPoint F ζ hζ C R P H U a ε (z y')) =
      KPContActualCollarBuffer.chartLift F ζ hζ (level F ζ hζ C R P H U) R P H a (z y') := by
      unfold coveredPoint
      rw [KPContSectorCoveredQuotientVocabulary.q_mk]
      apply Quotient.sound
      refine ⟨1,ε⁻¹,1,?_,?_⟩ <;>
        simp [KPContSectorSmoothFramesSupport.cuspPoint, KPContFlatCuspIncomingEvaluation.atlas]
    rw [← hpoint,hb,← buffer.lift_range a]
    exact ⟨z y',hhigh,rfl⟩
  refine ⟨hmem,hheight,?_⟩
  intro s hs v
  rw [incomingRealization_endLift_formula F ζ hζ C R P H U ι buffer s hs v _
    (⟨a,ε,z y',hhigh,hpoint⟩ : EndLift F ζ hζ C R P H U buffer _)]
  rw [incomingValue_scalar_formula F ζ hζ C R P H U ι a s hs]

private theorem cutoff_multiplier_zero_below {T : ℝ} (χ : KPCutoffSource.SmoothCuspCutoff T)
    (d : ℕ) (b : Bool) (s : ℂ) (t : ℝ) (ht : t < T) :
    (if b then KPCutoffSource.incomingCommutatorMultiplier d χ.toFun s t
      else (χ.toFun t : ℂ)) = 0 := by
  have he : χ.toFun =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact χ.zero_below u hu.le
  have hd : deriv χ.toFun =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    simpa using he.deriv
  have hd₀ : deriv χ.toFun t = 0 := hd.eq_of_nhds
  have hd₂ : deriv (deriv χ.toFun) t = 0 := by
    simpa using hd.deriv_eq
  cases b <;> simp [KPCutoffSource.incomingCommutatorMultiplier, χ.zero_below t ht.le, hd₀, hd₂]

theorem incoming_cutoff_zero_germ {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (level F ζ hζ C R P H U) R P H T)
    (χ : KPCutoffSource.SmoothCuspCutoff T) (b : Bool)
    (x : Covered F ζ hζ C R P H U) (hx : x ∉ ends F ζ hζ C R P H U buffer a) :
    ∀ᶠ y in 𝓝 x, ∀ s : ℂ, ∀ v : S,
      (ends F ζ hζ C R P H U buffer a).indicator
        (fun y => (if b then KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
            χ.toFun s (height F ζ hζ C R P H U buffer a y)
          else (χ.toFun (height F ζ hζ C R P H U buffer a y) : ℂ)) *
          incomingRealization F ζ hζ C R P H U ι buffer s v y) y = 0 := by
  let q := KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
  let E := KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H buffer.τ a
  have hxE : q x ∉ E := hx
  have hq : Continuous q := KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ
    (level F ζ hζ C R P H U)
  by_cases hcl : q x ∈ closure E
  · have hfr : q x ∈ frontier E := by
      rw [frontier, (buffer.open_ends a).interior_eq]
      exact ⟨hcl,hxE⟩
    obtain ⟨V,hV,hxV,hVbound⟩ := buffer.boundary_height_buffer a (q x) hfr
    filter_upwards [hq.continuousAt.eventually (hV.mem_nhds hxV)] with y hy
    intro s v
    by_cases hyE : y ∈ ends F ζ hζ C R P H U buffer a
    · rw [Set.indicator_of_mem hyE]
      have ht : height F ζ hζ C R P H U buffer a y < T := hVbound (q y) hy hyE
      rw [cutoff_multiplier_zero_below χ _ b s _ ht, zero_mul]
    · exact Set.indicator_of_notMem hyE _
  · filter_upwards [hq.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hcl)] with y hy
    intro s v
    have hyE : y ∉ ends F ζ hζ C R P H U buffer a := fun h => hy (subset_closure h)
    exact Set.indicator_of_notMem hyE _

end PointwiseHolomorphy

theorem actual_incoming_cutoff_chart_jets
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (level F ζ hζ C R P H U) R P H T)
    (Ω : Set ℂ) (hopen : IsOpen Ω) (hΩspectral : Ω ⊆ KPContinuation.spectralDomain)
    (f : ℂ → S) (hf : DifferentiableOn ℂ f Ω) (hι : Function.Injective ι)
    (hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (a : Cusps F ζ hζ C R P H U)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (q : KPContCotangentActualOverlap.LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := level F ζ hζ C R P H U) (R := R) (P := P) (H := H) i)
    (b : Bool) (B : KPContLocalNorm.LocalBall (KPContCotangentActualOverlap.d F * 3)) :
    let c : KPContLocalNorm.Space (KPContCotangentActualOverlap.d F * 3) →
        KPContCotangentActualOverlap.M F :=
      fun x => WithLp.toLp 2 (fun ik => x (finProdFinEquiv ik))
    Metric.closedBall B.center B.radius ⊆ c ⁻¹' q.omega →
    KPCutoffSource.ChartSmoothHolomorphicOn B
      (fun s x =>
        (KPCuspGenuineMonodromy.chi F ζ hζ (q.splitting (c x)) : ℂ) *
          (ends F ζ hζ C R P H U buffer a).indicator
            (fun y =>
              (if b then KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
                  (χ a).toFun s (height F ζ hζ C R P H U buffer a y)
                else ((χ a).toFun (height F ζ hζ C R P H U buffer a y) : ℂ)) *
              incomingRealization F ζ hζ C R P H U ι buffer s (f s) y)
            (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
                (level F ζ hζ C R P H U))
              (q.kind.representative • KPContCotangentActualOverlap.labeledA q.places (c x),
                (H.atlas (level F ζ hζ C R P H U)).representative i))) Ω := by
  dsimp only
  intro hB
  let c : KPContLocalNorm.Space (KPContCotangentActualOverlap.d F * 3) → KPContCotangentActualOverlap.M F :=
    fun x => WithLp.toLp 2 (fun ik => x (finProdFinEquiv ik))
  let Y := fun x => q.kind.representative • KPContCotangentActualOverlap.labeledA q.places (c x)
  let Q := fun x => Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
    (level F ζ hζ C R P H U)) (Y x, (H.atlas (level F ζ hζ C R P H U)).representative i)
  let phase := fun x => (KPCuspGenuineMonodromy.chi F ζ hζ (q.splitting (c x)) : ℂ)
  let β := fun s => (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
    (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s (f s))).val 0
  have hβ : DifferentiableOn ℂ β Ω := incoming_scalar_coefficient_holomorphic F ζ hζ C R P H U ι a Ω f hf
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := by
    apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro ik
    exact (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv ik)).contDiff
  have hA : ContDiff ℝ (⊤ : ℕ∞)
      (fun x => KPContCotangentActualOverlap.labeledA q.places (c x)) := by
    apply contDiff_pi.mpr
    intro k
    exact ((contDiff_apply ℝ (fun _ => (ℂ × ℝ)) (q.places.symm k)).comp
      (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).contDiff).comp hc
  have hact : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspGenuineMonodromy.SymmetricSpace F => q.kind.representative • y) := by
    change ContDiff ℝ (⊤ : ℕ∞) (KPCuspSiegel.action F q.kind.representative)
    unfold KPCuspSiegel.action KPCuspSiegel.glAction
    exact (KPArch.productAction_contDiff _ _).of_le le_top
  have hY : ContDiff ℝ (⊤ : ℕ∞) Y := hact.comp hA
  have hQ : Continuous Q := continuous_quotient_mk'.comp (hY.continuous.prodMk continuous_const)
  have hdom : KPContLocalNorm.LocalBall.carrier B ⊆ c ⁻¹' q.omega :=
    Metric.ball_subset_closedBall.trans hB
  have hphaseLC : IsLocallyConstant (fun x : c ⁻¹' q.omega => phase x.val) :=
    (q.splitting_locallyConstant.comp_continuous
      ((hc.continuous.comp continuous_subtype_val).subtype_mk (fun x => x.property))).comp
        (fun ε => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ))
  apply ChartAnalyticHelpers.chartJets_of_local_affine_exponential B Ω hopen
  intro x hx
  have hph : phase =ᶠ[𝓝 x] (fun _ => phase x) := by
    have hdopen : IsOpen (c ⁻¹' q.omega) := q.isOpen_omega.preimage hc.continuous
    have hloc := hphaseLC.eventually_eq ⟨x,hdom hx⟩
    have he : phase =ᶠ[nhdsWithin x (c ⁻¹' q.omega)] (fun _ => phase x) := by
      rw [nhdsWithin_eq_map_subtype_coe (hdom hx)]
      exact hloc
    rwa [nhdsWithin_eq_nhds.mpr (hdopen.mem_nhds (hdom hx))] at he
  by_cases hxE : Q x ∈ ends F ζ hζ C R P H U buffer a
  · obtain ⟨W,hW,hxW,ε,t,ht,hform⟩ := physical_incoming_local_formula F ζ hζ C R P H U ι a buffer i (Y x) hxE
    obtain ⟨V,hVph,hV,hxV⟩ := eventually_nhds_iff.mp hph
    let L := B.carrier ∩ V ∩ Y ⁻¹' W
    have hL : IsOpen L := (Metric.isOpen_ball.inter hV).inter (hW.preimage hY.continuous)
    have hxL : x ∈ L := ⟨⟨hx,hxV⟩,hxW⟩
    let τ := fun y => t (Y y)
    have hτ : ContDiffOn ℝ (⊤ : ℕ∞) τ L := ht.comp hY.contDiffOn (fun y hy => hy.2)
    let e := fun y => Complex.exp (((Module.finrank ℚ F / 2 : ℕ) : ℂ) * ((4 : ℂ)/3) * (τ y : ℂ))
    let tc := fun y => (((Module.finrank ℚ F / 2 : ℕ) : ℂ) * 2) * (τ y : ℂ)
    let u₀ := fun y => if b then
      -(((Module.finrank ℚ F / 2 : ℕ) : ℂ)⁻¹) * ((deriv (deriv (χ a).toFun) (τ y) : ℝ) : ℂ) +
        2 * ((deriv (χ a).toFun (τ y) : ℝ) : ℂ) - 2 * ((4 : ℂ)/3) * ((deriv (χ a).toFun (τ y) : ℝ) : ℂ)
      else ((χ a).toFun (τ y) : ℂ)
    let u₁ := fun y => if b then -4 * ((deriv (χ a).toFun (τ y) : ℝ) : ℂ) else 0
    have hcast : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (τ y : ℂ)) L := Complex.ofRealCLM.contDiff.comp_contDiffOn hτ
    have hχ₀ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ((χ a).toFun (τ y) : ℂ)) L :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn ((χ a).smooth.comp_contDiffOn hτ)
    have hχ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ((deriv (χ a).toFun (τ y) : ℝ) : ℂ)) L :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiff_infty_iff_deriv.mp (χ a).smooth).2.comp_contDiffOn hτ)
    have hχ₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ((deriv (deriv (χ a).toFun) (τ y) : ℝ) : ℂ)) L :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (χ a).smooth).2).2.comp_contDiffOn hτ)
    have he : ContDiffOn ℝ (⊤ : ℕ∞) e L := Complex.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_const).mul hcast)
    have htc : ContDiffOn ℝ (⊤ : ℕ∞) tc L := contDiffOn_const.mul hcast
    have hu₀ : ContDiffOn ℝ (⊤ : ℕ∞) u₀ L := by
      cases b
      · exact hχ₀
      · exact ((contDiffOn_const.mul hχ₂).add (contDiffOn_const.mul hχ₁)).sub
          ((contDiffOn_const.mul contDiffOn_const).mul hχ₁)
    have hu₁ : ContDiffOn ℝ (⊤ : ℕ∞) u₁ L := by
      cases b
      · exact contDiffOn_const
      · exact contDiffOn_const.mul hχ₁
    refine ⟨L,hL,hxL,fun y hy => hy.1.1,tc,fun y => e y * u₀ y,fun y => e y * u₁ y,
      htc,he.mul hu₀,he.mul hu₁,fun s => phase x * (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * β s,
      ((differentiableOn_const _).mul (differentiableOn_const _)).mul hβ,?_⟩
    intro s hs y hy
    obtain ⟨hyE,hyheight,hyincoming⟩ := hform (Y y) hy.2
    change phase y * (ends F ζ hζ C R P H U buffer a).indicator _ (Q y) = _
    rw [Set.indicator_of_mem hyE,hyheight,hyincoming s (hΩspectral hs) (f s),hVph y hy.1.2]
    have hexp : KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s (τ y) =
        Complex.exp (s * tc y) * e y := by
      unfold KPIncomingCasimir.heightFactor
      dsimp [tc,e]
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    cases b <;> dsimp [u₀,u₁,β,τ] <;> (try unfold KPCutoffSource.incomingCommutatorMultiplier) <;> ring
  · have hzero := incoming_cutoff_zero_germ F ζ hζ C R P H U ι a buffer (χ a) b (Q x) hxE
    have hz := Filter.Tendsto.eventually hQ.continuousAt hzero
    obtain ⟨V,hVz,hV,hxV⟩ := eventually_nhds_iff.mp hz
    let L := B.carrier ∩ V
    refine ⟨L,Metric.isOpen_ball.inter hV,⟨hx,hxV⟩,fun y hy => hy.1,
      fun _ => 0,fun _ => 0,fun _ => 0,contDiffOn_const,contDiffOn_const,contDiffOn_const,
      fun _ => 0,differentiableOn_const _,?_⟩
    intro s hs y hy
    change phase y * (ends F ζ hζ C R P H U buffer a).indicator _ (Q y) = _
    rw [hVz y hy.2 s (f s)]
    simp

end DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.IncomingCuspModes.SmoothZeroExtension
section






noncomputable section
open scoped Classical NumberField ContDiff
open Topology

namespace DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)

private theorem zeroExt_coveredPoint_eq_central (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) :
    coveredPoint F ζ hζ C R P H U a ε z =
      KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε
        (coveredPoint F ζ hζ C R P H U a 1 z) := by
  simp [coveredPoint, KPContSectorCoveredQuotientVocabulary.z_mk, map_one]

private theorem zeroExt_coveredPoint_base (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) :
    KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
      (coveredPoint F ζ hζ C R P H U a ε z) =
      KPContActualCollarBuffer.chartLift F ζ hζ (level F ζ hζ C R P H U) R P H a z := by
  rw [zeroExt_coveredPoint_eq_central, KPContSectorCoveredQuotientVocabulary.q_z]
  simp [coveredPoint, KPContSectorCoveredQuotientVocabulary.q_mk,
    map_one, KPContActualCollarBuffer.chartLift,
    KPContSectorSmoothFramesSupport.cuspPoint, KPContFlatCuspIncomingEvaluation.atlas]

private theorem zeroExt_height_coveredPoint (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) (hz : B.τ < z.2) :
    height F ζ hζ C R P H U B a (coveredPoint F ζ hζ C R P H U a ε z) = z.2 := by
  unfold height
  rw [zeroExt_coveredPoint_base]
  exact B.height_coordinates a z hz

private theorem zeroExt_coveredPoint_mem_end (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) (hz : B.τ < z.2) :
    coveredPoint F ζ hζ C R P H U a ε z ∈ ends F ζ hζ C R P H U B a := by
  change KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
    (coveredPoint F ζ hζ C R P H U a ε z) ∈
      KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a
  rw [zeroExt_coveredPoint_base, ← B.lift_range a]
  exact ⟨z, hz, rfl⟩

 theorem coveredPoint_z_sheet (a : Cusps F ζ hζ C R P H U)
    (ε ε' : rootsOfUnity 3 F) (z : KPCuspCharts.Coordinates F) :
    coveredPoint F ζ hζ C R P H U a (ε * ε') z =
      KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε
        (coveredPoint F ζ hζ C R P H U a ε' z) := by
  have h1 := zeroExt_coveredPoint_eq_central F ζ hζ C R P H U a (ε * ε') z
  have h2 := zeroExt_coveredPoint_eq_central F ζ hζ C R P H U a ε' z
  have h3 : KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U)
        (ε * ε') (coveredPoint F ζ hζ C R P H U a 1 z) =
      KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε
        (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε'
          (coveredPoint F ζ hζ C R P H U a 1 z)) := by
    change (ε * ε') • (coveredPoint F ζ hζ C R P H U a 1 z) =
      ε • (ε' • (coveredPoint F ζ hζ C R P H U a 1 z))
    rw [mul_smul]
  rw [h1, h3, ← h2]

 def endLift_z {x : Covered F ζ hζ C R P H U}
    (l : EndLift F ζ hζ C R P H U B x) (ε : rootsOfUnity 3 F) :
    EndLift F ζ hζ C R P H U B
      (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε x) :=
  ⟨l.cusp, ε * l.sheet, l.coordinates, l.high,
    (coveredPoint_z_sheet F ζ hζ C R P H U l.cusp ε l.sheet l.coordinates).trans
      (congrArg (KPContSectorCoveredQuotientVocabulary.z F ζ hζ
        (level F ζ hζ C R P H U) ε) l.point)⟩

 theorem z_inv_z (ε : rootsOfUnity 3 F) (x : Covered F ζ hζ C R P H U) :
    KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε⁻¹
      (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε x) = x := by
  change ε⁻¹ • (ε • x) = x
  rw [← mul_smul, inv_mul_cancel, one_smul]

 def endLift_z_inv {x : Covered F ζ hζ C R P H U} (ε : rootsOfUnity 3 F)
    (l : EndLift F ζ hζ C R P H U B
      (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε x)) :
    EndLift F ζ hζ C R P H U B x :=
  z_inv_z F ζ hζ C R P H U ε x ▸ endLift_z F ζ hζ C R P H U B l ε⁻¹

private theorem incomingRealization_of_lift (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) {x : Covered F ζ hζ C R P H U} (l : EndLift F ζ hζ C R P H U B x) :
    incomingRealization F ζ hζ C R P H U ι B s v x =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ l.sheet : ℂ) *
        incomingValue F ζ hζ C R P H U ι l.cusp s v l.coordinates := by
  have hne : Nonempty (EndLift F ζ hζ C R P H U B x) := ⟨l⟩
  change (if h : Nonempty (EndLift F ζ hζ C R P H U B x) then _ else _) = _
  rw [dite_eq_left hne]
  exact actual_endLift_incoming_transport F ζ hζ C R P H U ι B s hs v x
    (Classical.choice hne) l

private theorem incomingRealization_z (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (x : Covered F ζ hζ C R P H U) (ε : rootsOfUnity 3 F) :
    incomingRealization F ζ hζ C R P H U ι B s v
        (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε x) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        incomingRealization F ζ hζ C R P H U ι B s v x := by
  by_cases hx : Nonempty (EndLift F ζ hζ C R P H U B x)
  · obtain ⟨l⟩ := hx
    rw [incomingRealization_of_lift F ζ hζ C R P H U ι B s hs v l,
      incomingRealization_of_lift F ζ hζ C R P H U ι B s hs v
        (endLift_z F ζ hζ C R P H U B l ε)]
    simp only [endLift_z, map_mul, Circle.coe_mul]
    ring
  · have hx' : ¬ Nonempty (EndLift F ζ hζ C R P H U B
        (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε x)) :=
      fun h => hx ⟨endLift_z_inv F ζ hζ C R P H U B ε (Classical.choice h)⟩
    change (if h : Nonempty (EndLift F ζ hζ C R P H U B
        (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε x))
        then _ else _) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        (if h : Nonempty (EndLift F ζ hζ C R P H U B x) then _ else _)
    rw [dite_eq_right hx', dite_eq_right hx, mul_zero]

theorem actual_incoming_smooth_zero_extension
    (a : Cusps F ζ hζ C R P H U) (s : ℂ)
    (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hzero : ∀ t, t ≤ T → φ t = 0) :
    ∃ g : KPContSectorSmoothFramesSupport.smoothCovered F ζ hζ
      (level F ζ hζ C R P H U),
      g.val.val = (ends F ζ hζ C R P H U B a).indicator
        (fun x => φ (height F ζ hζ C R P H U B a x) *
          incomingRealization F ζ hζ C R P H U ι B s v x) := by
  let Ffun : Covered F ζ hζ C R P H U → ℂ :=
    (ends F ζ hζ C R P H U B a).indicator
      (fun x => φ (height F ζ hζ C R P H U B a x) *
        incomingRealization F ζ hζ C R P H U ι B s v x)
  have hgen : ∀ (ε : rootsOfUnity 3 F) (y : Covered F ζ hζ C R P H U),
      Ffun (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε y) =
        (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * Ffun y := by
    intro ε y
    by_cases hy : y ∈ ends F ζ hζ C R P H U B a
    · have hzy : KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε y
          ∈ ends F ζ hζ C R P H U B a := by
        change KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
          (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε y)
            ∈ KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a
        rw [KPContSectorCoveredQuotientVocabulary.q_z]
        exact hy
      have hh : height F ζ hζ C R P H U B a
            (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε y) =
          height F ζ hζ C R P H U B a y := by
        unfold height
        rw [KPContSectorCoveredQuotientVocabulary.q_z]
      simp only [Ffun, Set.indicator_of_mem hy, Set.indicator_of_mem hzy, hh]
      rw [incomingRealization_z F ζ hζ C R P H U ι B s hs v y ε]
      ring
    · have hzy : KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε y
          ∉ ends F ζ hζ C R P H U B a := by
        intro h
        apply hy
        change KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U) y
          ∈ KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a
        change KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
          (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε y)
            ∈ KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a at h
        rwa [KPContSectorCoveredQuotientVocabulary.q_z] at h
      simp only [Ffun, Set.indicator_of_notMem hy, Set.indicator_of_notMem hzy, mul_zero]
  have hsec : KPContSectorSmoothFramesSupport.IsSmoothSections F ζ hζ
      (level F ζ hζ C R P H U) R P H
      (KPContSectorScalarLineAlgebra.S F ζ hζ (level F ζ hζ C R P H U) R P H
        ⟨Ffun, hgen⟩) := by
    intro i
    have hfun : (KPContSectorScalarLineAlgebra.S F ζ hζ (level F ζ hζ C R P H U) R P H
          ⟨Ffun, hgen⟩ i).val =
        fun x : KPFiniteCuspAtlas.SymmetricSpace F =>
          Ffun (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
            (level F ζ hζ C R P H U))
            (x, (H.atlas (level F ζ hζ C R P H U)).representative i)) := by
      funext x
      rw [KPContSectorScalarLineAlgebra.S_apply]
    rw [hfun, contDiff_iff_contDiffAt]
    intro x0
    have hqcont : Continuous (fun x : KPFiniteCuspAtlas.SymmetricSpace F =>
        KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
          (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
            (level F ζ hζ C R P H U))
            (x, (H.atlas (level F ζ hζ C R P H U)).representative i))) :=
      (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ
        (level F ζ hζ C R P H U)).comp
        (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const))
    by_cases hC : KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
          (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
            (level F ζ hζ C R P H U))
            (x0, (H.atlas (level F ζ hζ C R P H U)).representative i)) ∈
        interior (KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a)
    · rw [IsOpen.interior_eq (B.open_ends a)] at hC
      have hmem : Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
            (level F ζ hζ C R P H U))
            (x0, (H.atlas (level F ζ hζ C R P H U)).representative i) ∈
          ends F ζ hζ C R P H U B a := hC
      obtain ⟨V, hVopen, hx0V, ε, z, hz, hzV⟩ :=
        actual_end_local_smooth_lift F ζ hζ C R P H U B a i x0 hmem
      have hcongr : ∀ x ∈ V, Ffun (Quotient.mk
            (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
              (level F ζ hζ C R P H U))
            (x, (H.atlas (level F ζ hζ C R P H U)).representative i)) =
          φ ((z x).2) * ((KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
            incomingValue F ζ hζ C R P H U ι a s v (z x)) := by
        intro x hx
        obtain ⟨hzx, hzpx⟩ := hzV x hx
        have hF : Ffun (coveredPoint F ζ hζ C R P H U a ε (z x)) =
            φ (height F ζ hζ C R P H U B a (coveredPoint F ζ hζ C R P H U a ε (z x))) *
              incomingRealization F ζ hζ C R P H U ι B s v
                (coveredPoint F ζ hζ C R P H U a ε (z x)) := by
          simp only [Ffun,
            Set.indicator_of_mem (zeroExt_coveredPoint_mem_end F ζ hζ C R P H U B a ε (z x) hzx)]
        rw [← hzpx, hF, zeroExt_height_coveredPoint F ζ hζ C R P H U B a ε (z x) hzx,
          incomingRealization_of_lift F ζ hζ C R P H U ι B s hs v
            ⟨a, ε, z x, hzx, rfl⟩]
      have hz2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (z x).2) V :=
        (contDiff_snd (𝕜 := ℝ)).comp_contDiffOn hz
      have hmain : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => φ ((z x).2) * ((KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
            incomingValue F ζ hζ C R P H U ι a s v (z x))) V :=
        (hφ.comp_contDiffOn hz2).mul
          ((contDiffOn_const (c := (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ))).mul
            ((incomingValue_uniformizing_contDiff F ζ hζ C R P H U ι a s hs v).comp_contDiffOn hz))
      exact (hmain.congr hcongr).contDiffAt (hVopen.mem_nhds hx0V)
    · by_cases hA : KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
            (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
              (level F ζ hζ C R P H U))
              (x0, (H.atlas (level F ζ hζ C R P H U)).representative i)) ∈
          frontier (KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a)
      · obtain ⟨V, hVopen, hqV, hzb⟩ := B.boundary_height_buffer a
          (KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
            (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
              (level F ζ hζ C R P H U))
              (x0, (H.atlas (level F ζ hζ C R P H U)).representative i))) hA
        have hW : ∀ᶠ x in 𝓝 x0, Ffun (Quotient.mk
              (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
                (level F ζ hζ C R P H U))
              (x, (H.atlas (level F ζ hζ C R P H U)).representative i)) = 0 := by
          filter_upwards [(hVopen.preimage hqcont).mem_nhds hqV] with x hx
          by_cases hxe : Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
                (level F ζ hζ C R P H U))
                (x, (H.atlas (level F ζ hζ C R P H U)).representative i) ∈
              ends F ζ hζ C R P H U B a
          · have hh : height F ζ hζ C R P H U B a (Quotient.mk
                  (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
                    (level F ζ hζ C R P H U))
                  (x, (H.atlas (level F ζ hζ C R P H U)).representative i)) < T :=
              hzb _ hx hxe
            simp only [Ffun, Set.indicator_of_mem hxe, hzero _ hh.le, zero_mul]
          · simp only [Ffun, Set.indicator_of_notMem hxe]
        exact ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℂ))) hW
      · have hcl : KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
            (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
              (level F ζ hζ C R P H U))
              (x0, (H.atlas (level F ζ hζ C R P H U)).representative i)) ∉
            closure (KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a) := by
          intro hc
          rw [closure_eq_interior_union_frontier] at hc
          rcases hc with h | h
          · exact hC h
          · exact hA h
        have hW : ∀ᶠ x in 𝓝 x0, Ffun (Quotient.mk
              (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
                (level F ζ hζ C R P H U))
              (x, (H.atlas (level F ζ hζ C R P H U)).representative i)) = 0 := by
          have hopen : IsOpen {x : KPFiniteCuspAtlas.SymmetricSpace F |
              KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
                (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
                  (level F ζ hζ C R P H U))
                  (x, (H.atlas (level F ζ hζ C R P H U)).representative i)) ∉
                closure (KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U)
                  R P H B.τ a)} :=
            isClosed_closure.isOpen_compl.preimage hqcont
          filter_upwards [hopen.mem_nhds hcl] with x hx
          have hxe : Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
                (level F ζ hζ C R P H U))
                (x, (H.atlas (level F ζ hζ C R P H U)).representative i) ∉
              ends F ζ hζ C R P H U B a := fun he => hx (subset_closure he)
          simp only [Ffun, Set.indicator_of_notMem hxe]
        exact ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℂ))) hW
  exact ⟨⟨⟨Ffun, hgen⟩,
    (KPContSectorSmoothFramesSupport.smooth_iff F ζ hζ (level F ζ hζ C R P H U) R P H
      ⟨Ffun, hgen⟩).mpr hsec⟩, rfl⟩

end DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.SmoothDescent
section






noncomputable section
open scoped Classical NumberField BigOperators ContDiff
open Topology

namespace DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)

def cutoffScalar (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) : Covered F ζ hζ C R P H U → ℂ :=
  KPCutoffSource.cutoffSum (ends F ζ hζ C R P H U B) (height F ζ hζ C R P H U B)
    (fun a => (χ a).toFun) (incomingRealization F ζ hζ C R P H U ι B) f s

def commutatorScalar (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) : Covered F ζ hζ C R P H U → ℂ :=
  KPCutoffSource.commutatorSum (Module.finrank ℚ F / 2)
    (ends F ζ hζ C R P H U B) (height F ζ hζ C R P H U B)
    (fun a => (χ a).toFun) (incomingRealization F ζ hζ C R P H U ι B) f s

abbrev SmoothSections := KPContSectorSmoothFramesSupport.smoothSections F ζ hζ
  (level F ζ hζ C R P H U) R P H

def scalar (w : SmoothSections F ζ hζ C R P H U) : Covered F ζ hζ C R P H U → ℂ :=
  ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ (level F ζ hζ C R P H U)
    R P H).symm w).val.val

def lift (w : SmoothSections F ζ hζ C R P H U) : KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ :=
  scalar F ζ hζ C R P H U w ∘
    KPContSectorQuotientRelationsComparison.piTilde F ζ hζ (level F ζ hζ C R P H U)

def frameValue (w : SmoothSections F ζ hζ C R P H U)
    (a : Cusps F ζ hζ C R P H U) (z : KPCuspCharts.Coordinates F) : ℂ :=
  (KPContSectorSmoothFramesSupport.cuspCoefficient F ζ hζ (level F ζ hζ C R P H U)
    R P H w.val a.1 a.2 z : ℂ)

theorem coveredPoint_eq_central (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) :
    coveredPoint F ζ hζ C R P H U a ε z =
      KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε
        (coveredPoint F ζ hζ C R P H U a 1 z) := by
  simp [coveredPoint, KPContSectorCoveredQuotientVocabulary.z_mk,
    map_one]

theorem coveredPoint_base (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) :
    KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
      (coveredPoint F ζ hζ C R P H U a ε z) =
      KPContActualCollarBuffer.chartLift F ζ hζ (level F ζ hζ C R P H U) R P H a z := by
  rw [coveredPoint_eq_central, KPContSectorCoveredQuotientVocabulary.q_z]
  simp [coveredPoint, KPContSectorCoveredQuotientVocabulary.q_mk,
    map_one, KPContActualCollarBuffer.chartLift,
    KPContSectorSmoothFramesSupport.cuspPoint, KPContFlatCuspIncomingEvaluation.atlas]

theorem height_coveredPoint (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) (hz : B.τ < z.2) :
    height F ζ hζ C R P H U B a (coveredPoint F ζ hζ C R P H U a ε z) = z.2 := by
  unfold height
  rw [coveredPoint_base]
  exact B.height_coordinates a z hz

theorem coveredPoint_mem_end (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) (hz : B.τ < z.2) :
    coveredPoint F ζ hζ C R P H U a ε z ∈ ends F ζ hζ C R P H U B a := by
  change KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
    (coveredPoint F ζ hζ C R P H U a ε z) ∈
      KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a
  rw [coveredPoint_base, ← B.lift_range a]
  exact ⟨z, hz, rfl⟩

theorem ends_pairwise_disjoint : Pairwise (fun a b => Disjoint
    (ends F ζ hζ C R P H U B a) (ends F ζ hζ C R P H U B b)) := by
  intro a b hab
  exact (B.disjoint_ends hab).preimage _

theorem scalar_off_ends
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (x : Covered F ζ hζ C R P H U)
    (hx : ∀ a, x ∉ ends F ζ hζ C R P H U B a) :
    cutoffScalar F ζ hζ C R P H U ι B χ f s x = 0 ∧
      commutatorScalar F ζ hζ C R P H U ι B χ f s x = 0 := by
  simp [cutoffScalar, commutatorScalar, KPCutoffSource.cutoffSum,
    KPCutoffSource.commutatorSum, hx]

theorem cutoffScalar_tail
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (a : Cusps F ζ hζ C R P H U)
    (x : Covered F ζ hζ C R P H U) (hx : x ∈ ends F ζ hζ C R P H U B a)
    (ht : T + 1 ≤ height F ζ hζ C R P H U B a x) :
    cutoffScalar F ζ hζ C R P H U ι B χ f s x =
      incomingRealization F ζ hζ C R P H U ι B s (f s) x := by
  exact KPCutoffSource.cutoffSum_at_every_cusp _
    (ends_pairwise_disjoint F ζ hζ C R P H U B) _ χ _ f a s x hx ht

private theorem multiplier_zero_off_collar (d : ℕ) (χ : KPCutoffSource.SmoothCuspCutoff T)
    (s : ℂ) (t : ℝ) (ht : t ∉ Set.Icc T (T + 1)) :
    KPCutoffSource.incomingCommutatorMultiplier d χ.toFun s t = 0 := by
  have hw := Function.support_subset_iff'.mp
    (subset_trans subset_closure (KPCutoffSource.incoming_commutator_support d χ s 1)) t ht
  simpa [KPIncomingCasimir.heightFactor, Complex.exp_ne_zero] using hw

theorem commutatorScalar_covered_support
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) :
    tsupport (commutatorScalar F ζ hζ C R P H U ι B χ f s) ⊆
      KPContActualCollarBuffer.coveredCollars F ζ hζ (level F ζ hζ C R P H U)
        R P H B.τ T := by
  have hclosed : IsClosed (KPContActualCollarBuffer.coveredCollars F ζ hζ
      (level F ζ hζ C R P H U) R P H B.τ T) := by
    apply IsClosed.preimage (KPContSectorQuotientRelationsComparison.q_continuous
      F ζ hζ (level F ζ hζ C R P H U))
    exact isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  apply closure_minimal _ hclosed
  apply Function.support_subset_iff'.mpr
  intro x hx
  unfold commutatorScalar KPCutoffSource.commutatorSum
  apply Finset.sum_eq_zero
  intro a _
  split_ifs with ha
  · have ht : height F ζ hζ C R P H U B a x ∉ Set.Icc T (T + 1) := by
      intro ht
      apply hx
      apply Set.mem_iUnion.mpr
      refine ⟨a, subset_closure ?_⟩
      exact ⟨ha, ht⟩
    rw [multiplier_zero_off_collar _ (χ a) s _ ht, zero_mul]
  · rfl

private theorem cutoff_derivatives_zero_germ
    (a : Cusps F ζ hζ C R P H U) (χ : KPCutoffSource.SmoothCuspCutoff T)
    (x : Covered F ζ hζ C R P H U) (hx : x ∉ ends F ζ hζ C R P H U B a) :
    ∀ᶠ y in 𝓝 x, y ∈ ends F ζ hζ C R P H U B a →
      χ.toFun (height F ζ hζ C R P H U B a y) = 0 ∧
      deriv χ.toFun (height F ζ hζ C R P H U B a y) = 0 ∧
      deriv (deriv χ.toFun) (height F ζ hζ C R P H U B a y) = 0 := by
  let q := KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
  let E := KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a
  have hc : Continuous q := KPContSectorQuotientRelationsComparison.q_continuous _ _ _ _
  by_cases hxcl : q x ∈ closure E
  · have hxf : q x ∈ frontier E := by
      rw [frontier, (B.open_ends a).interior_eq]
      exact ⟨hxcl, hx⟩
    obtain ⟨V, hV, hxV, hz⟩ := B.boundary_zero_extension a (q x) hxf
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with y hy he
    have he' : q y ∈ KPContActualCollarBuffer.endSet F ζ hζ
      (level F ζ hζ C R P H U) R P H B.τ a := he
    simpa only [KPContActualCollarBuffer.zeroExtension, Set.indicator_of_mem he',
      KPContActualCutoffSmoothDescent.height, q] using hz χ (q y) hy
  · filter_upwards [hc.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hxcl)] with y hy he
    exact False.elim (hy (subset_closure he))

theorem cutoff_commutator_zero_germ
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (x : Covered F ζ hζ C R P H U)
    (hx : ∀ a, x ∉ ends F ζ hζ C R P H U B a) :
    ∀ᶠ y in 𝓝 x, cutoffScalar F ζ hζ C R P H U ι B χ f s y = 0 ∧
      commutatorScalar F ζ hζ C R P H U ι B χ f s y = 0 := by
  have hz := Filter.eventually_all.mpr (fun a =>
    cutoff_derivatives_zero_germ F ζ hζ C R P H U B a (χ a) x (hx a))
  filter_upwards [hz] with y hy
  constructor
  · unfold cutoffScalar KPCutoffSource.cutoffSum
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with he
    · dsimp only
      rw [(hy a he).1, Complex.ofReal_zero, zero_mul]
    · rfl
  · unfold commutatorScalar KPCutoffSource.commutatorSum
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with he
    · simp only [KPCutoffSource.incomingCommutatorMultiplier, (hy a he).2.1,
        (hy a he).2.2, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, sub_zero]
    · rfl

theorem cutoffScalar_on_end
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (a : Cusps F ζ hζ C R P H U)
    (x : Covered F ζ hζ C R P H U) (hx : x ∈ ends F ζ hζ C R P H U B a) :
    cutoffScalar F ζ hζ C R P H U ι B χ f s x =
      ((χ a).toFun (height F ζ hζ C R P H U B a x) : ℂ) *
        incomingRealization F ζ hζ C R P H U ι B s (f s) x := by
  unfold cutoffScalar KPCutoffSource.cutoffSum
  rw [Finset.sum_eq_single a]
  · simp [hx]
  · intro b _ hba
    have hb : x ∉ ends F ζ hζ C R P H U B b := fun hb =>
      Set.disjoint_left.mp (ends_pairwise_disjoint F ζ hζ C R P H U B hba) hb hx
    simp [hb]
  · simp

theorem commutatorScalar_on_end
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (a : Cusps F ζ hζ C R P H U)
    (x : Covered F ζ hζ C R P H U) (hx : x ∈ ends F ζ hζ C R P H U B a) :
    commutatorScalar F ζ hζ C R P H U ι B χ f s x =
      KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
        (χ a).toFun s (height F ζ hζ C R P H U B a x) *
        incomingRealization F ζ hζ C R P H U ι B s (f s) x := by
  unfold commutatorScalar KPCutoffSource.commutatorSum
  rw [Finset.sum_eq_single a]
  · simp [hx]
  · intro b _ hba
    have hb : x ∉ ends F ζ hζ C R P H U B b := fun hb =>
      Set.disjoint_left.mp (ends_pairwise_disjoint F ζ hζ C R P H U B hba) hb hx
    simp [hb]
  · simp

theorem endLift_iff_mem_end (x : Covered F ζ hζ C R P H U) :
    Nonempty (EndLift F ζ hζ C R P H U B x) ↔
      ∃ a, x ∈ ends F ζ hζ C R P H U B a := by
  constructor
  · rintro ⟨l⟩
    have hl := coveredPoint_mem_end F ζ hζ C R P H U B
      l.cusp l.sheet l.coordinates l.high
    rw [l.point] at hl
    exact ⟨l.cusp, hl⟩
  · rintro ⟨a, hx⟩
    change KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U) x ∈
      KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a at hx
    rw [← B.lift_range a] at hx
    obtain ⟨z, hz, he⟩ := hx
    have hq := (coveredPoint_base F ζ hζ C R P H U a 1 z).trans he
    obtain ⟨ε, hε⟩ := (KPContSectorQuotientRelationsComparison.q_eq_iff F ζ hζ
      (level F ζ hζ C R P H U) _ x).mp hq
    refine ⟨⟨a, ε, z, hz, ?_⟩⟩
    exact (coveredPoint_eq_central F ζ hζ C R P H U a ε z).trans hε.symm

theorem endLift_cusp_eq (x : Covered F ζ hζ C R P H U)
    (l m : EndLift F ζ hζ C R P H U B x) : l.cusp = m.cusp := by
  by_contra hne
  have hl := l.point ▸ coveredPoint_mem_end F ζ hζ C R P H U B
    l.cusp l.sheet l.coordinates l.high
  have hm := m.point ▸ coveredPoint_mem_end F ζ hζ C R P H U B
    m.cusp m.sheet m.coordinates m.high
  exact Set.disjoint_left.mp (ends_pairwise_disjoint F ζ hζ C R P H U B hne) hl hm

theorem endLift_height_eq (x : Covered F ζ hζ C R P H U)
    (l m : EndLift F ζ hζ C R P H U B x) : l.coordinates.2 = m.coordinates.2 := by
  have hl := height_coveredPoint F ζ hζ C R P H U B
    l.cusp l.sheet l.coordinates l.high
  have hm := height_coveredPoint F ζ hζ C R P H U B
    m.cusp m.sheet m.coordinates m.high
  rw [l.point] at hl
  rw [m.point, ← endLift_cusp_eq F ζ hζ C R P H U B x l m] at hm
  exact hl.symm.trans hm

theorem incomingValue_height_formula (a : Cusps F ζ hζ C R P H U)
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (z : KPCuspCharts.Coordinates F) :
    incomingValue F ζ hζ C R P H U ι a s v z =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s z.2 *
        ((KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v).val z.1.2).val
          (QuotientAddGroup.mk z.1.1) := by
  unfold incomingValue
  rw [KPContFlatCuspIncomingEvaluation.incoming_formula]
  rfl

theorem incomingRealization_eq_of_transport (s : ℂ) (v : S)
    (htransport : ∀ (x : Covered F ζ hζ C R P H U)
      (l m : EndLift F ζ hζ C R P H U B x),
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ l.sheet : ℂ) *
        incomingValue F ζ hζ C R P H U ι l.cusp s v l.coordinates =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ m.sheet : ℂ) *
        incomingValue F ζ hζ C R P H U ι m.cusp s v m.coordinates)
    (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) (hz : B.τ < z.2) :
    incomingRealization F ζ hζ C R P H U ι B s v
      (coveredPoint F ζ hζ C R P H U a ε z) =
        (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
          incomingValue F ζ hζ C R P H U ι a s v z := by
  let m : EndLift F ζ hζ C R P H U B (coveredPoint F ζ hζ C R P H U a ε z) :=
    ⟨a, ε, z, hz, rfl⟩
  have hm : Nonempty (EndLift F ζ hζ C R P H U B
      (coveredPoint F ζ hζ C R P H U a ε z)) := ⟨m⟩
  change (if h : Nonempty (EndLift F ζ hζ C R P H U B
      (coveredPoint F ζ hζ C R P H U a ε z)) then _ else _) = _
  rw [dif_pos hm]
  exact htransport _ (Classical.choice hm) m

theorem scalar_coveredPoint (w : SmoothSections F ζ hζ C R P H U)
    (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) :
    scalar F ζ hζ C R P H U w (coveredPoint F ζ hζ C R P H U a ε z) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        frameValue F ζ hζ C R P H U w a z := by
  let g := ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
    (level F ζ hζ C R P H U) R P H).symm w).val
  have hg : KPContSectorScalarLineAlgebra.S F ζ hζ
      (level F ζ hζ C R P H U) R P H g = w.val := by
    exact congrArg Subtype.val ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
      (level F ζ hζ C R P H U) R P H).apply_symm_apply w)
  have he := KPContSectorSmoothFramesSupport.phase_lift_formula F ζ hζ
    (level F ζ hζ C R P H U) R P H g a.1 ε
    (KPContSectorSmoothFramesSupport.cuspPoint F ζ hζ
      (level F ζ hζ C R P H U) R P H a.1 a.2 z)
  rw [hg] at he
  exact he

theorem cutoff_sheet_of_incoming
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (w : SmoothSections F ζ hζ C R P H U)
    (hw : scalar F ζ hζ C R P H U w = cutoffScalar F ζ hζ C R P H U ι B χ f s)
    (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) (hz : B.τ < z.2)
    (hin : incomingRealization F ζ hζ C R P H U ι B s (f s)
      (coveredPoint F ζ hζ C R P H U a ε z) =
        (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
          incomingValue F ζ hζ C R P H U ι a s (f s) z) :
    scalar F ζ hζ C R P H U w (coveredPoint F ζ hζ C R P H U a ε z) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        (((χ a).toFun z.2 : ℂ) * incomingValue F ζ hζ C R P H U ι a s (f s) z) := by
  rw [hw, cutoffScalar_on_end F ζ hζ C R P H U ι B χ f s a _
    (coveredPoint_mem_end F ζ hζ C R P H U B a ε z hz),
    height_coveredPoint F ζ hζ C R P H U B a ε z hz, hin]
  ring

theorem commutator_sheet_of_incoming
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (w : SmoothSections F ζ hζ C R P H U)
    (hw : scalar F ζ hζ C R P H U w = commutatorScalar F ζ hζ C R P H U ι B χ f s)
    (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) (hz : B.τ < z.2)
    (hin : incomingRealization F ζ hζ C R P H U ι B s (f s)
      (coveredPoint F ζ hζ C R P H U a ε z) =
        (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
          incomingValue F ζ hζ C R P H U ι a s (f s) z) :
    scalar F ζ hζ C R P H U w (coveredPoint F ζ hζ C R P H U a ε z) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        (KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
          (χ a).toFun s z.2 * incomingValue F ζ hζ C R P H U ι a s (f s) z) := by
  rw [hw, commutatorScalar_on_end F ζ hζ C R P H U ι B χ f s a _
    (coveredPoint_mem_end F ζ hζ C R P H U B a ε z hz),
    height_coveredPoint F ζ hζ C R P H U B a ε z hz, hin]
  ring

theorem cutoff_frame_of_incoming
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (w : SmoothSections F ζ hζ C R P H U)
    (hw : scalar F ζ hζ C R P H U w = cutoffScalar F ζ hζ C R P H U ι B χ f s)
    (a : Cusps F ζ hζ C R P H U) (z : KPCuspCharts.Coordinates F) (hz : B.τ < z.2)
    (hin : incomingRealization F ζ hζ C R P H U ι B s (f s)
      (coveredPoint F ζ hζ C R P H U a 1 z) =
        incomingValue F ζ hζ C R P H U ι a s (f s) z) :
    frameValue F ζ hζ C R P H U w a z =
      ((χ a).toFun z.2 : ℂ) * incomingValue F ζ hζ C R P H U ι a s (f s) z := by
  have h := cutoff_sheet_of_incoming F ζ hζ C R P H U ι B χ f s w hw a 1 z hz
    (by simpa using hin)
  rw [scalar_coveredPoint] at h
  simpa using h

theorem commutator_frame_of_incoming
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (w : SmoothSections F ζ hζ C R P H U)
    (hw : scalar F ζ hζ C R P H U w = commutatorScalar F ζ hζ C R P H U ι B χ f s)
    (a : Cusps F ζ hζ C R P H U) (z : KPCuspCharts.Coordinates F) (hz : B.τ < z.2)
    (hin : incomingRealization F ζ hζ C R P H U ι B s (f s)
      (coveredPoint F ζ hζ C R P H U a 1 z) =
        incomingValue F ζ hζ C R P H U ι a s (f s) z) :
    frameValue F ζ hζ C R P H U w a z =
      KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
        (χ a).toFun s z.2 * incomingValue F ζ hζ C R P H U ι a s (f s) z := by
  have h := commutator_sheet_of_incoming F ζ hζ C R P H U ι B χ f s w hw a 1 z hz
    (by simpa using hin)
  rw [scalar_coveredPoint] at h
  simpa using h

theorem incomingValue_contDiff (a : Cusps F ζ hζ C R P H U)
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S) :
    ContDiff ℝ (⊤ : ℕ∞) (incomingValue F ζ hζ C R P H U ι a s v) := by
  have he : incomingValue F ζ hζ C R P H U ι a s v =
      fun z : KPCuspCharts.Coordinates F =>
        KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s z.2 *
          KPContFlatCuspIncomingEvaluation.projectedScalar F ζ hζ C R P H U a
            (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s v) := by
    funext z
    rw [incomingValue_height_formula F ζ hζ C R P H U ι a s hs v z]
    rfl
  rw [he]
  unfold KPIncomingCasimir.heightFactor
  have hz : ContDiff ℝ (⊤ : ℕ∞) (fun z : KPCuspCharts.Coordinates F => (z.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (Complex.contDiff_exp.comp (contDiff_const.mul hz)).mul contDiff_const

theorem cutoff_local_contDiff
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (a : Cusps F ζ hζ C R P H U) (s : ℂ)
    (hs : s ∈ KPContinuation.spectralDomain) (v : S) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : KPCuspCharts.Coordinates F =>
      ((χ a).toFun z.2 : ℂ) * incomingValue F ζ hζ C R P H U ι a s v z) := by
  exact (Complex.ofRealCLM.contDiff.comp ((χ a).smooth.comp contDiff_snd)).mul
    (incomingValue_contDiff F ζ hζ C R P H U ι a s hs v)

theorem commutator_local_contDiff
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (a : Cusps F ζ hζ C R P H U) (s : ℂ)
    (hs : s ∈ KPContinuation.spectralDomain) (v : S) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : KPCuspCharts.Coordinates F =>
      KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
        (χ a).toFun s z.2 * incomingValue F ζ hζ C R P H U ι a s v z) := by
  have hfirst : ContDiff ℝ (⊤ : ℕ∞) (deriv (χ a).toFun) :=
    (contDiff_infty_iff_deriv.mp (χ a).smooth).2
  have hsecond : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (χ a).toFun)) :=
    (contDiff_infty_iff_deriv.mp hfirst).2
  have hc₁ := Complex.ofRealCLM.contDiff.comp (hfirst.comp
    (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : KPCuspCharts.Coordinates F → ℝ)))
  have hc₂ := Complex.ofRealCLM.contDiff.comp (hsecond.comp
    (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : KPCuspCharts.Coordinates F → ℝ)))
  exact (((contDiff_const.mul hc₂).add (contDiff_const.mul hc₁)).sub
    (contDiff_const.mul hc₁)).mul (incomingValue_contDiff F ζ hζ C R P H U ι a s hs v)

theorem incomingValue_stabilizer (a : Cusps F ζ hζ C R P H U)
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (g : KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a)
    (z : KPCuspCharts.Coordinates F) :
    (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ
      (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g) : ℂ) *
        incomingValue F ζ hζ C R P H U ι a s v z =
      incomingValue F ζ hζ C R P H U ι a s v z := by
  rw [incomingValue_height_formula F ζ hζ C R P H U ι a s hs v z]
  change _ * (_ * KPContFlatCuspIncomingEvaluation.projectedScalar F ζ hζ C R P H U a
    (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s v)) = _
  rw [mul_left_comm]
  exact congrArg (fun b => KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s z.2 * b)
    (KPContFlatCuspIncomingEvaluation.projectedScalar_stabilizer F ζ hζ C R P H U a ι s hs v g)

theorem section_support_of_commutator_formula
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (w : SmoothSections F ζ hζ C R P H U)
    (hw : scalar F ζ hζ C R P H U w = commutatorScalar F ζ hζ C R P H U ι B χ f s) :
    tsupport (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ
      (level F ζ hζ C R P H U) R P H w.val) ⊆
      KPContActualCollarBuffer.collars F ζ hζ (level F ζ hζ C R P H U) R P H B.τ T := by
  let g := ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
    (level F ζ hζ C R P H U) R P H).symm w).val
  have hg : KPContSectorScalarLineAlgebra.S F ζ hζ
      (level F ζ hζ C R P H U) R P H g = w.val := by
    exact congrArg Subtype.val ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
      (level F ζ hζ C R P H U) R P H).apply_symm_apply w)
  rw [← hg, KPContSectorSmoothFramesSupport.tsupport_sectionNorm]
  rintro x ⟨y, hy, rfl⟩
  have hy' : y ∈ tsupport (commutatorScalar F ζ hζ C R P H U ι B χ f s) := by
    change y ∈ tsupport (scalar F ζ hζ C R P H U w) at hy
    rwa [hw] at hy
  exact commutatorScalar_covered_support F ζ hζ C R P H U ι B χ f s hy'

def LiftCovariance (w : SmoothSections F ζ hζ C R P H U) : Prop :=
  (∀ (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) (ε : rootsOfUnity 3 F),
    lift F ζ hζ C R P H U w (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g)) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        lift F ζ hζ C R P H U w (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) ∧
  (∀ (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)
      (u : (level F ζ hζ C R P H U).toOpenSubgroup),
    lift F ζ hζ C R P H U w (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (g * (u.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ))) =
        lift F ζ hζ C R P H U w (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) ∧
  (∀ (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)
      (k : KPContSectorArchSphericalFibers.KInfinity F),
    lift F ζ hζ C R P H U w (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val)) =
        lift F ζ hζ C R P H U w (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))

private theorem split_cover (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :
    ∃ (a : KPSmoothActualFlowData.GInfinity F)
      (c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ),
      g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c := by
  let e := (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose
  obtain ⟨a, c, hac⟩ : ∃ a c, e.symm g = (a, c) := ⟨_, _, rfl⟩
  have h := e.apply_symm_apply g
  rw [hac] at h
  rw [(PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose_spec.1] at h
  refine ⟨a, ⟨c.val, ?_⟩, h.symm⟩
  change c.val ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ
  rw [← KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_finiteSubgroup_eq]
  exact c.property

private theorem central_comm_cover (ε : rootsOfUnity 3 F)
    (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :
    KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g =
      g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε := by
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) g).symm

theorem lift_covariance (w : SmoothSections F ζ hζ C R P H U) :
    LiftCovariance F ζ hζ C R P H U w := by
  constructor
  · intro g ε
    obtain ⟨a, c, rfl⟩ := split_cover F ζ hζ g
    have he : KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c) =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          (KPCuspGenuineMonodromy.central F ζ hζ ε * c) := by
      rw [← mul_assoc, central_comm_cover, mul_assoc]
      rfl
    simp only [lift, Function.comp_apply]
    rw [he]
    change scalar F ζ hζ C R P H U w
      (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ (level F ζ hζ C R P H U)
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            ((KPCuspGenuineMonodromy.central F ζ hζ ε * c :
              KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ) :
                KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)))) = _
    rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap,
      KPContSectorQuotientRelationsComparison.piTilde_quotientMap,
      ← KPContSectorCoveredQuotientVocabulary.z_mk]
    exact ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
      (level F ζ hζ C R P H U) R P H).symm w).val.property ε _
  · constructor
    · intro g u
      apply congrArg (scalar F ζ hζ C R P H U w)
      unfold KPContSectorQuotientRelationsComparison.piTilde
      apply congrArg (KPContSectorQuotientRelationsComparison.e F ζ hζ
        (level F ζ hζ C R P H U))
      rw [KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk,
        KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk]
      apply Eq.symm
      apply DoubleCoset.eq.mpr
      refine ⟨1, Subgroup.one_mem _, u.val, ?_, by simp⟩
      apply Subgroup.subset_closure
      exact Set.mem_union_right _ ⟨u.val, u.property, rfl⟩
    · intro g k
      apply congrArg (scalar F ζ hζ C R P H U w)
      unfold KPContSectorQuotientRelationsComparison.piTilde
      apply congrArg (KPContSectorQuotientRelationsComparison.e F ζ hζ
        (level F ζ hζ C R P H U))
      rw [KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk,
        KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk]
      apply Eq.symm
      apply DoubleCoset.eq.mpr
      refine ⟨1, Subgroup.one_mem _, KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val,
        ?_, by simp⟩
      apply Subgroup.subset_closure
      exact Set.mem_union_left _ ⟨k.val, k.property, rfl⟩

private theorem deriv_zero_below {A : ℝ} (φ : ℝ → ℝ)
    (hzero : ∀ t, t ≤ A → φ t = 0) (t : ℝ) (ht : t ≤ A) : deriv φ t = 0 := by
  have hc : HasDerivWithinAt φ 0 (Set.Iic t) t :=
    (hasDerivWithinAt_const t (Set.Iic t) (0 : ℝ)).congr
      (fun x hx => hzero x (le_trans hx ht)) (hzero t ht)
  exact hc.deriv_eq_zero (uniqueDiffWithinAt_Iic t)

private theorem incoming_multiplier_smooth (d : ℕ)
    (χ : KPCutoffSource.SmoothCuspCutoff T) (s : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (KPCutoffSource.incomingCommutatorMultiplier d χ.toFun s) := by
  have h₁ := (contDiff_infty_iff_deriv.mp χ.smooth).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have hc₁ := Complex.ofRealCLM.contDiff.comp h₁
  have hc₂ := Complex.ofRealCLM.contDiff.comp h₂
  exact ((contDiff_const.mul hc₂).add (contDiff_const.mul hc₁)).sub
    (contDiff_const.mul hc₁)

private theorem incoming_multiplier_zero_below (d : ℕ)
    (χ : KPCutoffSource.SmoothCuspCutoff T) (s : ℂ) (t : ℝ) (ht : t ≤ T) :
    KPCutoffSource.incomingCommutatorMultiplier d χ.toFun s t = 0 := by
  have h₁ := deriv_zero_below χ.toFun χ.zero_below t ht
  have h₂ := deriv_zero_below (deriv χ.toFun)
    (deriv_zero_below χ.toFun χ.zero_below) t ht
  simp [KPCutoffSource.incomingCommutatorMultiplier, h₁, h₂]

private theorem incoming_sum_smooth_section (s : ℂ)
    (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (φ : Cusps F ζ hζ C R P H U → ℝ → ℂ)
    (hφ : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (φ a))
    (hzero : ∀ a t, t ≤ T → φ a t = 0) :
    ∃ w : SmoothSections F ζ hζ C R P H U,
      scalar F ζ hζ C R P H U w = fun x => ∑ a,
        (ends F ζ hζ C R P H U B a).indicator
          (fun y => φ a (height F ζ hζ C R P H U B a y) *
            incomingRealization F ζ hζ C R P H U ι B s v y) x := by
  choose g hg using (fun a => actual_incoming_smooth_zero_extension
    F ζ hζ C R P H U ι B a s hs v (φ a) (hφ a) (hzero a))
  refine ⟨KPContSectorSmoothFramesSupport.smoothS F ζ hζ
    (level F ζ hζ C R P H U) R P H (∑ a, g a), ?_⟩
  unfold scalar
  rw [LinearEquiv.symm_apply_apply]
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun a _ => congrFun (hg a) x)

private theorem cutoff_commutator_sections_exist
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (f : ℂ → S) (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) :
    (∃ w : SmoothSections F ζ hζ C R P H U,
      scalar F ζ hζ C R P H U w = cutoffScalar F ζ hζ C R P H U ι B χ f s) ∧
    (∃ w : SmoothSections F ζ hζ C R P H U,
      scalar F ζ hζ C R P H U w = commutatorScalar F ζ hζ C R P H U ι B χ f s) := by
  constructor
  · obtain ⟨w, hw⟩ := incoming_sum_smooth_section F ζ hζ C R P H U ι B s hs (f s)
      (fun a t => ((χ a).toFun t : ℂ))
      (fun a => Complex.ofRealCLM.contDiff.comp (χ a).smooth)
      (fun a t ht => by simp [(χ a).zero_below t ht])
    refine ⟨w, hw.trans ?_⟩
    funext x
    simp only [cutoffScalar, KPCutoffSource.cutoffSum, Set.indicator_apply]
  · obtain ⟨w, hw⟩ := incoming_sum_smooth_section F ζ hζ C R P H U ι B s hs (f s)
      (fun a => KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
        (χ a).toFun s)
      (fun a => incoming_multiplier_smooth _ (χ a) s)
      (fun a => incoming_multiplier_zero_below _ (χ a) s)
    refine ⟨w, hw.trans ?_⟩
    funext x
    simp only [commutatorScalar, KPCutoffSource.commutatorSum, Set.indicator_apply]

structure Descent (Ω : Set ℂ) (f : ℂ → S)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T) where
  cutoff : ℂ → SmoothSections F ζ hζ C R P H U
  commutator : ℂ → SmoothSections F ζ hζ C R P H U
  cutoff_formula : ∀ s ∈ Ω, scalar F ζ hζ C R P H U (cutoff s) =
    cutoffScalar F ζ hζ C R P H U ι B χ f s
  commutator_formula : ∀ s ∈ Ω, scalar F ζ hζ C R P H U (commutator s) =
    commutatorScalar F ζ hζ C R P H U ι B χ f s

  cutoff_lift : ∀ s ∈ Ω, ∀ x,
    lift F ζ hζ C R P H U (cutoff s) x =
      KPCutoffSource.cutoffSum (ends F ζ hζ C R P H U B) (height F ζ hζ C R P H U B)
        (fun a => (χ a).toFun) (incomingRealization F ζ hζ C R P H U ι B) f s
        (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ (level F ζ hζ C R P H U) x)
  commutator_lift : ∀ s ∈ Ω, ∀ x,
    lift F ζ hζ C R P H U (commutator s) x =
      KPCutoffSource.commutatorSum (Module.finrank ℚ F / 2)
        (ends F ζ hζ C R P H U B) (height F ζ hζ C R P H U B)
        (fun a => (χ a).toFun) (incomingRealization F ζ hζ C R P H U ι B) f s
        (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ (level F ζ hζ C R P H U) x)

  incoming_lift_formula : ∀ s ∈ Ω, ∀ (v : S) a ε z, B.τ < z.2 →
    incomingRealization F ζ hζ C R P H U ι B s v
      (coveredPoint F ζ hζ C R P H U a ε z) =
        (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
          incomingValue F ζ hζ C R P H U ι a s v z
  incoming_height_formula : ∀ (s : ℂ) (hs : s ∈ Ω) (hΩ : Ω ⊆ KPContinuation.spectralDomain)
      (v : S) a z,
    incomingValue F ζ hζ C R P H U ι a s v z =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s z.2 *
        ((KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s (hΩ hs) v).val
          z.1.2).val (QuotientAddGroup.mk z.1.1)
  cutoff_frame : ∀ s ∈ Ω, ∀ a z, B.τ < z.2 →
    frameValue F ζ hζ C R P H U (cutoff s) a z =
      ((χ a).toFun z.2 : ℂ) * incomingValue F ζ hζ C R P H U ι a s (f s) z
  commutator_frame : ∀ s ∈ Ω, ∀ a z, B.τ < z.2 →
    frameValue F ζ hζ C R P H U (commutator s) a z =
      KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
        (χ a).toFun s z.2 * incomingValue F ζ hζ C R P H U ι a s (f s) z
  cutoff_sheet : ∀ s ∈ Ω, ∀ a ε z, B.τ < z.2 →
    scalar F ζ hζ C R P H U (cutoff s) (coveredPoint F ζ hζ C R P H U a ε z) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        (((χ a).toFun z.2 : ℂ) * incomingValue F ζ hζ C R P H U ι a s (f s) z)
  commutator_sheet : ∀ s ∈ Ω, ∀ a ε z, B.τ < z.2 →
    scalar F ζ hζ C R P H U (commutator s) (coveredPoint F ζ hζ C R P H U a ε z) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        (KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
          (χ a).toFun s z.2 * incomingValue F ζ hζ C R P H U ι a s (f s) z)
  covariance : ∀ s ∈ Ω, LiftCovariance F ζ hζ C R P H U (cutoff s) ∧
    LiftCovariance F ζ hζ C R P H U (commutator s)
  off_ends : ∀ s ∈ Ω, ∀ x, (∀ a, x ∉ ends F ζ hζ C R P H U B a) →
    scalar F ζ hζ C R P H U (cutoff s) x = 0 ∧
      scalar F ζ hζ C R P H U (commutator s) x = 0
  support : ∀ s ∈ Ω, tsupport
    (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ (level F ζ hζ C R P H U)
      R P H (commutator s).val) ⊆
        KPContActualCollarBuffer.collars F ζ hζ (level F ζ hζ C R P H U) R P H B.τ T
  covered_support : ∀ s ∈ Ω, tsupport (scalar F ζ hζ C R P H U (commutator s)) ⊆
    KPContActualCollarBuffer.coveredCollars F ζ hζ (level F ζ hζ C R P H U) R P H B.τ T
  tail : ∀ s ∈ Ω, ∀ a x, x ∈ ends F ζ hζ C R P H U B a →
    T + 1 ≤ height F ζ hζ C R P H U B a x →
      scalar F ζ hζ C R P H U (cutoff s) x =
        incomingRealization F ζ hζ C R P H U ι B s (f s) x
  tail_frame : ∀ s ∈ Ω, ∀ a z, B.τ < z.2 → T + 1 ≤ z.2 →
    frameValue F ζ hζ C R P H U (cutoff s) a z =
      incomingValue F ζ hζ C R P H U ι a s (f s) z

end DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cutoff_smooth_descent
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (_hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H)
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (f : ℂ → S) (hf : DifferentiableOn ℂ f Ω)
    (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
      KPCutoffSource.SmoothCuspCutoff T) :
    Nonempty (KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι B Ω f χ) := by
  classical
  let cutoff (s : ℂ) : KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U :=
    if hs : s ∈ Ω then Classical.choose
      (KPContActualCutoffSmoothDescent.cutoff_commutator_sections_exist
        F ζ hζ C R P H U ι B χ f s (hΩ hs)).1 else 0
  let commutator (s : ℂ) : KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U :=
    if hs : s ∈ Ω then Classical.choose
      (KPContActualCutoffSmoothDescent.cutoff_commutator_sections_exist
        F ζ hζ C R P H U ι B χ f s (hΩ hs)).2 else 0
  have hc : ∀ s ∈ Ω, KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (cutoff s) =
      KPContActualCutoffSmoothDescent.cutoffScalar F ζ hζ C R P H U ι B χ f s := by
    intro s hs
    dsimp only [cutoff]
    rw [dif_pos hs]
    exact Classical.choose_spec (KPContActualCutoffSmoothDescent.cutoff_commutator_sections_exist
      F ζ hζ C R P H U ι B χ f s (hΩ hs)).1
  have hm : ∀ s ∈ Ω, KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (commutator s) =
      KPContActualCutoffSmoothDescent.commutatorScalar F ζ hζ C R P H U ι B χ f s := by
    intro s hs
    dsimp only [commutator]
    rw [dif_pos hs]
    exact Classical.choose_spec (KPContActualCutoffSmoothDescent.cutoff_commutator_sections_exist
      F ζ hζ C R P H U ι B χ f s (hΩ hs)).2
  have hin : ∀ s ∈ Ω, ∀ (v : S) a ε z, B.τ < z.2 →
      KPContActualCutoffSmoothDescent.incomingRealization F ζ hζ C R P H U ι B s v
        (KPContActualCutoffSmoothDescent.coveredPoint F ζ hζ C R P H U a ε z) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        KPContActualCutoffSmoothDescent.incomingValue F ζ hζ C R P H U ι a s v z := by
    intro s hs v a ε z hz
    exact KPContActualCutoffSmoothDescent.incomingRealization_eq_of_transport
      F ζ hζ C R P H U ι B s v
      (KPContActualCutoffSmoothDescent.actual_endLift_incoming_transport
        F ζ hζ C R P H U ι B s (hΩ hs) v) a ε z hz
  have hcf : ∀ s ∈ Ω, ∀ a z, B.τ < z.2 →
      KPContActualCutoffSmoothDescent.frameValue F ζ hζ C R P H U (cutoff s) a z =
        ((χ a).toFun z.2 : ℂ) *
          KPContActualCutoffSmoothDescent.incomingValue F ζ hζ C R P H U ι a s (f s) z := by
    intro s hs a z hz
    exact KPContActualCutoffSmoothDescent.cutoff_frame_of_incoming
      F ζ hζ C R P H U ι B χ f s (cutoff s) (hc s hs) a z hz
      (by simpa using hin s hs (f s) a 1 z hz)
  refine ⟨{
    cutoff := cutoff
    commutator := commutator
    cutoff_formula := hc
    commutator_formula := hm
    cutoff_lift := ?_
    commutator_lift := ?_
    incoming_lift_formula := hin
    incoming_height_formula := ?_
    cutoff_frame := hcf
    commutator_frame := ?_
    cutoff_sheet := ?_
    commutator_sheet := ?_
    covariance := ?_
    off_ends := ?_
    support := ?_
    covered_support := ?_
    tail := ?_
    tail_frame := ?_ }⟩
  · intro s hs x
    exact congrFun (hc s hs) _
  · intro s hs x
    exact congrFun (hm s hs) _
  · intro s hs hΩ' v a z
    exact KPContActualCutoffSmoothDescent.incomingValue_height_formula
      F ζ hζ C R P H U ι a s (hΩ' hs) v z
  · intro s hs a z hz
    exact KPContActualCutoffSmoothDescent.commutator_frame_of_incoming
      F ζ hζ C R P H U ι B χ f s (commutator s) (hm s hs) a z hz
      (by simpa using hin s hs (f s) a 1 z hz)
  · intro s hs a ε z hz
    exact KPContActualCutoffSmoothDescent.cutoff_sheet_of_incoming
      F ζ hζ C R P H U ι B χ f s (cutoff s) (hc s hs) a ε z hz
      (hin s hs (f s) a ε z hz)
  · intro s hs a ε z hz
    exact KPContActualCutoffSmoothDescent.commutator_sheet_of_incoming
      F ζ hζ C R P H U ι B χ f s (commutator s) (hm s hs) a ε z hz
      (hin s hs (f s) a ε z hz)
  · intro s hs
    exact ⟨KPContActualCutoffSmoothDescent.lift_covariance F ζ hζ C R P H U (cutoff s),
      KPContActualCutoffSmoothDescent.lift_covariance F ζ hζ C R P H U (commutator s)⟩
  · intro s hs x hx
    rw [hc s hs, hm s hs]
    exact KPContActualCutoffSmoothDescent.scalar_off_ends F ζ hζ C R P H U ι B χ f s x hx
  · intro s hs
    exact KPContActualCutoffSmoothDescent.section_support_of_commutator_formula
      F ζ hζ C R P H U ι B χ f s (commutator s) (hm s hs)
  · intro s hs
    rw [hm s hs]
    exact KPContActualCutoffSmoothDescent.commutatorScalar_covered_support
      F ζ hζ C R P H U ι B χ f s
  · intro s hs a x hx ht
    rw [hc s hs]
    exact KPContActualCutoffSmoothDescent.cutoffScalar_tail
      F ζ hζ C R P H U ι B χ f s a x hx ht
  · intro s hs a z hz ht
    rw [hcf s hs a z hz, (χ a).one_above z.2 ht, Complex.ofReal_one, one_mul]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Hyperbolic.Laplacian.IsometryNaturality
section






noncomputable section
open scoped ContDiff BigOperators
open Filter Topology
namespace DedekindZetaZeroFree.KPContArchLaplacianNaturality
open HyperbolicChart
 def realGrad (d : ℕ) (f : Space d → ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 (fun ik => (if ik.2 = 2 then 1 else Real.exp (2 * x (ik.1,2))) *
    fderiv ℝ f x (coordinateVector d ik.1 ik.2))
private theorem vector_expansion (d : ℕ) (u : Space d) :
    (∑ i : Fin d, ∑ k : Fin 3, u (i,k) • coordinateVector d i k) = u := by
  ext j
  simp [coordinateVector, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply]
  rw [Finset.sum_eq_single j.1]
  · rw [Finset.sum_eq_single j.2]
    · simp
    · intro k _ hk
      simp [hk, Ne.symm hk, Prod.ext_iff]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro k _
    simp [hi, Ne.symm hi, Prod.ext_iff]
  · simp
private theorem realGrad_duality (d : ℕ) (f : Space d → ℝ) (x u : Space d) :
    metric d x (realGrad d f x) u = fderiv ℝ f x u := by
  have he (i : Fin d) : Real.exp (-2 * x (i,2)) * Real.exp (2 * x (i,2)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 1 <;> ring
  conv_rhs => rw [← vector_expansion d u]
  rw [map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  unfold metric realGrad
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp only [WithLp.ofLp_toLp, if_pos (show (2 : Fin 3) = 2 from rfl), ite_true,
    if_neg (by decide : ¬((0 : Fin 3) = 2)), if_neg (by decide : ¬((1 : Fin 3) = 2)), one_mul]
  calc _ = fderiv ℝ f x (coordinateVector d i 2) * u (i,2) +
      (Real.exp (-2 * x (i,2)) * Real.exp (2 * x (i,2))) *
        (fderiv ℝ f x (coordinateVector d i 0) * u (i,0) + fderiv ℝ f x (coordinateVector d i 1) * u (i,1)) := by ring
       _ = _ := by rw [he]; ring
private theorem realGrad_smooth (d : ℕ) (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (realGrad d f) := by
  apply (contDiff_piLp 2).mpr
  intro k
  dsimp only [realGrad, WithLp.ofLp_toLp]
  apply ContDiff.mul
  · split_ifs <;> fun_prop
  · exact (hf.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
private theorem metric_separates (d : ℕ) (x v w : Space d)
    (h : ∀ u, metric d x v u = metric d x w u) : v = w := by
  have he : ∀ u, inner ℝ (CotangentLogCoframe.C d x v) (CotangentLogCoframe.C d x u) =
      inner ℝ (CotangentLogCoframe.C d x w) (CotangentLogCoframe.C d x u) := by
    intro u
    simpa only [CotangentLogCoframe.inner_C] using h u
  apply (CotangentLogCoframe.C d x).injective
  apply ext_inner_right ℝ
  intro u
  simpa [CotangentLogCoframe.H] using he (CotangentLogCoframe.H d x u)
private theorem realGrad_pushforward (d : ℕ) (ψ : Space d → Space d)
    (hψ : ContDiff ℝ ∞ ψ) (hm : ∀ x u v, metric d (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) = metric d x u v)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    realGrad d f (ψ x) = fderiv ℝ ψ x (realGrad d (f ∘ ψ) x) := by
  have hi : Function.Injective (fderiv ℝ ψ x) := by
    intro u v huv
    apply metric_separates d x u v
    intro w
    rw [← hm x u w, ← hm x v w, huv]
  have hs : Function.Surjective (fderiv ℝ ψ x) := LinearMap.injective_iff_surjective.mp hi
  apply metric_separates d (ψ x)
  intro w
  obtain ⟨u,rfl⟩ := hs w
  rw [hm, realGrad_duality, realGrad_duality]
  rw [fderiv_comp x (hf.differentiable (by simp) _) (hψ.differentiable (by simp) _)]
  rfl
private theorem projected_laplacian (d : ℕ) (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f)
    (L : ℂ →L[ℝ] ℝ) (x : Space d) :
    L (laplacian d f x) =
      ∑ i : Fin d, (-(fderiv ℝ (fun y => realGrad d (L ∘ f) y (i,2)) x (coordinateVector d i 2)) +
        2 * realGrad d (L ∘ f) x (i,2) -
        fderiv ℝ (fun y => realGrad d (L ∘ f) y (i,0)) x (coordinateVector d i 0) -
        fderiv ℝ (fun y => realGrad d (L ∘ f) y (i,1)) x (coordinateVector d i 1)) := by
  have hfd (y : Space d) : DifferentiableAt ℝ f y := hf.differentiable (by simp) y
  have hfirst (i : Fin d) (k : Fin 3) (y : Space d) :
      fderiv ℝ (L ∘ f) y (coordinateVector d i k) = L (fderiv ℝ f y (coordinateVector d i k)) := by
    rw [fderiv_comp y L.differentiableAt (hfd y), L.fderiv]
    rfl
  have hs (i : Fin d) (k : Fin 3) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (coordinateVector d i k)) x := by
    exact ((hf.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable (by norm_num) x
  have hsecond (i : Fin d) (k : Fin 3) :
      fderiv ℝ (fun y => fderiv ℝ (L ∘ f) y (coordinateVector d i k)) x (coordinateVector d i k) =
        L (fderiv ℝ (fun y => fderiv ℝ f y (coordinateVector d i k)) x (coordinateVector d i k)) := by
    simp_rw [hfirst]
    rw [show (fun y => L (fderiv ℝ f y (coordinateVector d i k))) =
      L ∘ (fun y => fderiv ℝ f y (coordinateVector d i k)) from rfl,
      fderiv_comp x L.differentiableAt (hs i k), L.fderiv]
    rfl
  have hL : ContDiff ℝ ∞ (L ∘ f) := L.contDiff.comp hf
  have hLf (i : Fin d) (k : Fin 3) : DifferentiableAt ℝ
      (fun y => fderiv ℝ (L ∘ f) y (coordinateVector d i k)) x :=
    ((hL.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable (by norm_num) x
  have hprod (i : Fin d) (k : Fin 3) (hk : k ≠ 2) :
      fderiv ℝ (fun y => Real.exp (2*y (i,2)) * fderiv ℝ (L ∘ f) y (coordinateVector d i k)) x (coordinateVector d i k) =
        Real.exp (2*x (i,2)) * L (fderiv ℝ (fun y => fderiv ℝ f y (coordinateVector d i k)) x (coordinateVector d i k)) := by
    have hE : DifferentiableAt ℝ (fun y : Space d => Real.exp (2*y (i,2))) x := by fun_prop
    have he : fderiv ℝ (fun y : Space d => Real.exp (2*y (i,2))) x (coordinateVector d i k) = 0 := by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (i,2)).hasFDerivAt (x := x)).const_mul 2
      have hc' : HasFDerivAt (fun y : Space d => 2*y (i,2)) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (i,2)) x := hc
      rw [hc'.exp.fderiv]
      simp [coordinateVector, hk, Ne.symm hk]
    rw [fderiv_fun_mul hE (hLf i k)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      he, mul_zero, add_zero, hsecond]
  unfold laplacian coordinateDerivative
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h0 : (fun y => realGrad d (L ∘ f) y (i,0)) =
      fun y => Real.exp (2*y (i,2)) * fderiv ℝ (L ∘ f) y (coordinateVector d i 0) := by funext y; simp [realGrad]
  have h1 : (fun y => realGrad d (L ∘ f) y (i,1)) =
      fun y => Real.exp (2*y (i,2)) * fderiv ℝ (L ∘ f) y (coordinateVector d i 1) := by funext y; simp [realGrad]
  have h2 : (fun y => realGrad d (L ∘ f) y (i,2)) =
      fun y => fderiv ℝ (L ∘ f) y (coordinateVector d i 2) := by funext y; simp [realGrad]
  rw [h0, h1, h2, hprod i 0 (by decide), hprod i 1 (by decide), hsecond]
  have hm (a : ℝ) (z : ℂ) : L ((a : ℂ) * z) = a * L z := by
    rw [show (a : ℂ) * z = a • z by simp [Complex.real_smul], map_smul]; rfl
  simp only [map_sub, map_neg, hm, realGrad, WithLp.ofLp_toLp, ite_true, one_mul, hfirst]
  simp only [map_add, map_neg, hm]
  have h2mul (z : ℂ) : L (2 * z) = 2 * L z := hm 2 z
  rw [h2mul]
  ring
private theorem real_isometry_laplacian (d : ℕ) (ψ : Space d → Space d) (hψ : ContDiff ℝ ∞ ψ)
    (hm : ∀ x u v, metric d (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) = metric d x u v)
    (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    laplacian d (f ∘ ψ) x = laplacian d f (ψ x) := by
  have hproj (L : ℂ →L[ℝ] ℝ) : L (laplacian d (f ∘ ψ) x) = L (laplacian d f (ψ x)) := by
    rw [projected_laplacian d (f ∘ ψ) (hf.comp hψ) L x, projected_laplacian d f hf L (ψ x)]
    apply Eq.symm
    apply real_divergence_isometry d ψ (realGrad d (L ∘ (f ∘ ψ))) (realGrad d (L ∘ f)) x
      (hψ.contDiffAt.of_le (by simp))
      ((realGrad_smooth d _ (L.contDiff.comp (hf.comp hψ))).contDiffAt)
      ((realGrad_smooth d _ (L.contDiff.comp hf)).contDiffAt)
      (Filter.Eventually.of_forall (fun y => hm y))
    exact Filter.Eventually.of_forall (fun y => realGrad_pushforward d ψ hψ hm (L ∘ f) (L.contDiff.comp hf) y)
  exact Complex.ext (hproj Complex.reCLM) (hproj Complex.imCLM)
 def act (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) : Space d → Space d :=
    fun x => (CotangentLogCoframe.A d).symm (KPArch.productAction d g (CotangentLogCoframe.A d x))
 theorem act_smooth (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) : ContDiff ℝ ∞ (act d g) := by
  exact (CotangentLogCoframe.A d).symm.contDiff.comp
    (((KPArch.productAction_contDiff d g).of_le (show (⊤ : ℕ∞) ≤ (⊤ : ℕ∞ω) from le_top)).comp
      (CotangentLogCoframe.A d).contDiff)
 theorem act_metric (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x u v : Space d) : metric d (act d g x) (fderiv ℝ (act d g) x u) (fderiv ℝ (act d g) x v) = metric d x u v := by
  have hquad (w : Space d) : metric d (act d g x) (fderiv ℝ (act d g) x w) (fderiv ℝ (act d g) x w) = metric d x w w := by
    have hder := (CotangentLogCoframe.A d).symm.hasFDerivAt.comp x
      (((KPArch.productAction_contDiff d g).differentiable (by simp) (CotangentLogCoframe.A d x)).hasFDerivAt.comp x
        (CotangentLogCoframe.A d).hasFDerivAt)
    change HasFDerivAt (act d g) _ x at hder
    rw [← CotangentLogCoframe.metric_A, hder.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      act, ContinuousLinearEquiv.apply_symm_apply]
    exact (KPArch.metric_invariant d g (CotangentLogCoframe.A d x)
      (CotangentLogCoframe.A d w)).trans (CotangentLogCoframe.metric_A d x w)
  have hpol (y a b : Space d) : metric d y (a+b) (a+b) = metric d y a a + 2*metric d y a b + metric d y b b := by
    unfold metric
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he := hquad (u+v)
  rw [map_add, hpol, hpol, hquad, hquad] at he
  linarith
private theorem local_bridge (d : ℕ) (f : KPArch.Space d → ℂ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    KPContActualSphericalFlatStage.localLaplacian d f (CotangentLogCoframe.A d x) =
      laplacian d (f ∘ CotangentLogCoframe.A d) x := by
  have h := KPContArchLaplacianCoordinateBridge.bridge_equiv d d (Equiv.refl _) f hf x
  have ha : (fun k => CotangentLogCoframe.A d x k) = CotangentLogCoframe.A d x := funext (fun _ => rfl)
  have hf' : (fun y => f (fun k => CotangentLogCoframe.A d y k)) = f ∘ CotangentLogCoframe.A d := by
    funext y
    congr 1
  simp only [Equiv.refl_symm, Equiv.refl_apply] at h
  rw [ha, hf'] at h
  exact h

open DedekindZetaZeroFree

theorem localLaplacian_congr {d : ℕ} {f g : KPArch.Space d → ℂ}
    {x : KPArch.Space d} (h : f =ᶠ[nhds x] g) :
    KPContActualSphericalFlatStage.localLaplacian d f x =
      KPContActualSphericalFlatStage.localLaplacian d g x := by
  unfold KPContActualSphericalFlatStage.localLaplacian
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hd : (fun y => ((KPArch.volumeDensity d y * KPContActualSphericalFlatStage.inverseMetricWeight d y i j : ℝ) : ℂ) *
      fderiv ℝ f y (KPContActualSphericalFlatStage.coordinateDirection d i j)) =ᶠ[nhds x]
      (fun y => ((KPArch.volumeDensity d y * KPContActualSphericalFlatStage.inverseMetricWeight d y i j : ℝ) : ℂ) *
      fderiv ℝ g y (KPContActualSphericalFlatStage.coordinateDirection d i j)) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  rw [hd.fderiv_eq]

theorem localLaplacian_const_mul (d : ℕ) (f : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : KPArch.Space d) (c : ℂ) :
    KPContActualSphericalFlatStage.localLaplacian d (fun y => c * f y) x =
      c * KPContActualSphericalFlatStage.localLaplacian d f x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hcf2 : ContDiff ℝ 2 (fun y => c * f y) := contDiff_const.mul hf2
  have he (h : KPArch.Space d → ℂ) (hh : ContDiff ℝ 2 h) :=
    KPContFlatCuspCasimirSpecialization.Δloc_coordinate_expression d h hh x
  change KPContFlatCuspCasimirSpecialization.Δloc d (fun y => c * f y) x = c * KPContFlatCuspCasimirSpecialization.Δloc d f x
  rw [he _ hcf2, he _ hf2, Finset.mul_sum]
  have hd (y : KPArch.Space d) : DifferentiableAt ℝ f y := hf2.differentiable (by norm_num) y
  have hfirst (y : KPArch.Space d) (u : KPArch.Space d) :
      fderiv ℝ (fun y => c * f y) y u = c * fderiv ℝ f y u := by
    rw [fderiv_const_mul (hd y) c]
    rfl
  have hsecond (u : KPArch.Space d) :
      fderiv ℝ (fun y => fderiv ℝ (fun y => c * f y) y u) x u =
        c * fderiv ℝ (fun y => fderiv ℝ f y u) x u := by
    simp_rw [hfirst]
    have hs : DifferentiableAt ℝ (fun y => fderiv ℝ f y u) x := by fun_prop
    rw [fderiv_const_mul hs c]
    rfl
  apply Finset.sum_congr rfl
  intro i _
  simp only [hsecond]
  simp only [hfirst, smul_eq_mul]
  ring

theorem pullback (d : ℕ)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (f : KPArch.Space d → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : KPArch.Space d) :
    KPContActualSphericalFlatStage.localLaplacian d
      (fun y => f (KPArch.productAction d g y)) x =
        KPContActualSphericalFlatStage.localLaplacian d f
          (KPArch.productAction d g x) := by
  let y := (CotangentLogCoframe.A d).symm x
  have ha : CotangentLogCoframe.A d y = x := (CotangentLogCoframe.A d).apply_symm_apply x
  have hb : CotangentLogCoframe.A d (act d g y) = KPArch.productAction d g x := by simp [act,ha]
  have hfg : ContDiff ℝ ∞ (fun y => f (KPArch.productAction d g y)) :=
    hf.comp ((KPArch.productAction_contDiff d g).of_le (show (⊤ : ℕ∞) ≤ (⊤ : ℕ∞ω) from le_top))
  rw [← ha]
  rw [local_bridge d (fun y => f (KPArch.productAction d g y)) hfg]
  rw [ha, ← hb, local_bridge d f hf]
  have he : ((fun y => f (KPArch.productAction d g y)) ∘ CotangentLogCoframe.A d) =
      (f ∘ CotangentLogCoframe.A d) ∘ act d g := by funext z; simp [act,Function.comp_def]
  rw [he]
  exact real_isometry_laplacian d (act d g) (act_smooth d g) (act_metric d g)
    (f ∘ CotangentLogCoframe.A d) (hf.comp (CotangentLogCoframe.A d).contDiff) y

theorem equivariant (d : ℕ)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (f : KPArch.Space d → ℂ) (x : KPArch.Space d) (c : ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : (fun y => f (KPArch.productAction d g y)) =ᶠ[nhds x]
      fun y => c * f y) :
    KPContActualSphericalFlatStage.localLaplacian d f (KPArch.productAction d g x) =
      c * KPContActualSphericalFlatStage.localLaplacian d f x := by
  have h1 : KPContActualSphericalFlatStage.localLaplacian d
        (fun y => f (KPArch.productAction d g y)) x =
      KPContActualSphericalFlatStage.localLaplacian d f
        (KPArch.productAction d g x) :=
    pullback d g f hf x
  rw [← h1]
  exact (localLaplacian_congr hc).trans (localLaplacian_const_mul d f hf x c)

end DedekindZetaZeroFree.KPContArchLaplacianNaturality

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.LocalCommutatorEquation
section








noncomputable section
open scoped Classical NumberField BigOperators ContDiff
open Topology

namespace DedekindZetaZeroFree.KPContActualCutoffLocalCommutator

open KPContActualCutoffSmoothDescent

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

abbrev d := Module.finrank ℚ F / 2

private theorem smooth_height (d : ℕ) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : KPArch.Space d => KPArch.height (z i)) := by
  exact (contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)).exp
private theorem smooth_density (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (KPArch.volumeDensity d) := by
  unfold KPArch.volumeDensity
  apply contDiff_prod
  intro i _
  exact ((smooth_height d i).inv (fun z => Real.exp_ne_zero _)).pow 2
private theorem density_ne_zero (d : ℕ) (z : KPArch.Space d) :
    KPArch.volumeDensity d z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact pow_ne_zero _ (inv_ne_zero (Real.exp_ne_zero _))
 theorem smooth_laplacian (d : ℕ) (f : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (KPContActualSphericalFlatStage.localLaplacian d f) := by
  unfold KPContActualSphericalFlatStage.localLaplacian
  apply ContDiff.neg
  apply ContDiff.mul
  · exact (Complex.ofRealCLM.contDiff.comp (smooth_density d)).inv
      (fun z => Complex.ofReal_ne_zero.mpr (density_ne_zero d z))
  · apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    have hw : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : KPArch.Space d => KPContActualSphericalFlatStage.inverseMetricWeight d y i j) := by
      unfold KPContActualSphericalFlatStage.inverseMetricWeight
      split_ifs
      · exact contDiff_const
      · exact (smooth_height d i).pow 2
    have hc := (Complex.ofRealCLM.contDiff.comp ((smooth_density d).mul hw)).mul
      ((hf.fderiv_right (by simp)).clm_apply
        (contDiff_const (c := KPContActualSphericalFlatStage.coordinateDirection d i j)))
    exact (hc.fderiv_right (by simp)).clm_apply contDiff_const

 def meanCLM (d : ℕ) : KPArch.Space d →L[ℝ] ℝ :=
  (d : ℝ)⁻¹ • ∑ i : Fin d, (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.proj i)
private theorem meanCLM_apply (d : ℕ) (z : KPArch.Space d) :
    meanCLM d z = KPCuspLogShape.meanHeight d z := by
  simp [meanCLM, KPCuspLogShape.meanHeight, div_eq_mul_inv, mul_comm]
private theorem mean_direction (d : ℕ) (i : Fin d) (j : Fin 3) :
    meanCLM d (KPContFlatCuspCasimirSpecialization.coordinateDirection d i j) =
      if j = 2 then (d : ℝ)⁻¹ else 0 := by
  rw [meanCLM_apply]
  have he (a : ℂ × ℝ) : (∑ x : Fin d, ((Pi.single i a : KPArch.Space d) x).2) = a.2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  fin_cases j <;> simp [KPCuspLogShape.meanHeight,
    KPContFlatCuspCasimirSpecialization.coordinateDirection, he]
private theorem radial_arch (d : ℕ) (hd : d ≠ 0) (w : ℝ → ℂ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (z : KPArch.Space d) :
    KPContActualSphericalFlatStage.localLaplacian d
      (fun y => w (KPCuspLogShape.meanHeight d y)) z =
      KPIncomingCasimir.radialLaplacian d w (KPCuspLogShape.meanHeight d z) := by
  have hmeq : ⇑(meanCLM d) = KPCuspLogShape.meanHeight d := funext (meanCLM_apply d)
  have hmean : ContDiff ℝ (⊤ : ℕ∞) (KPCuspLogShape.meanHeight d) :=
    hmeq ▸ (meanCLM d).contDiff
  have hdw : Differentiable ℝ w := hw.differentiable (by simp)
  have hdw' : Differentiable ℝ (deriv w) :=
    (hw.of_le (by simp)).differentiable_deriv_two
  have hfirst (i : Fin d) (j : Fin 3) (y : KPArch.Space d) :
      fderiv ℝ (fun y => w (KPCuspLogShape.meanHeight d y)) y
        (KPContFlatCuspCasimirSpecialization.coordinateDirection d i j) =
      if j = 2 then ((d : ℝ)⁻¹ : ℂ) * deriv w (KPCuspLogShape.meanHeight d y) else 0 := by
    have hm := (meanCLM d).hasFDerivAt (x := y)
    rw [hmeq] at hm
    have hh := (hdw (KPCuspLogShape.meanHeight d y)).hasDerivAt.hasFDerivAt.comp y hm
    change HasFDerivAt (fun y => w (KPCuspLogShape.meanHeight d y)) _ y at hh
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      mean_direction, smul_eq_mul, Complex.real_smul]
    split_ifs <;> simp [mul_comm]
  have hsecond (i : Fin d) (j : Fin 3) :
      fderiv ℝ (fun y => fderiv ℝ (fun y => w (KPCuspLogShape.meanHeight d y)) y
        (KPContFlatCuspCasimirSpecialization.coordinateDirection d i j)) z
        (KPContFlatCuspCasimirSpecialization.coordinateDirection d i j) =
      if j = 2 then ((d : ℝ)⁻¹ : ℂ)^2 * deriv (deriv w) (KPCuspLogShape.meanHeight d z) else 0 := by
    simp_rw [hfirst]
    split_ifs with hj
    · have hm := (meanCLM d).hasFDerivAt (x := z)
      rw [hmeq] at hm
      have hh := ((hdw' (KPCuspLogShape.meanHeight d z)).hasDerivAt.hasFDerivAt.comp z hm).const_mul ((d : ℝ)⁻¹ : ℂ)
      change HasFDerivAt (fun y => ((d : ℝ)⁻¹ : ℂ) * deriv w (KPCuspLogShape.meanHeight d y)) _ z at hh
      rw [hh.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, mean_direction, hj, if_true,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    · simp
  change KPContFlatCuspCasimirSpecialization.Δloc d _ z = _
  have hsm : ContDiff ℝ 2 (fun y => w (KPCuspLogShape.meanHeight d y)) := by
    simpa only [Function.comp_def] using (hw.comp hmean).of_le (by simp)
  rw [KPContFlatCuspCasimirSpecialization.Δloc_coordinate_expression d _ hsm z]
  simp_rw [hsecond]
  simp only [hfirst]
  simp only [Fin.reduceEq, if_true, if_false, zero_add, mul_zero, sub_zero,
    smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold KPIncomingCasimir.radialLaplacian
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  push_cast
  field_simp
  <;> ring

private theorem localLaplacian_congr (d : ℕ) (f g : KPArch.Space d → ℂ)
    (z : KPArch.Space d) (he : f =ᶠ[nhds z] g) :
    KPContActualSphericalFlatStage.localLaplacian d f z =
      KPContActualSphericalFlatStage.localLaplacian d g z := by
  unfold KPContActualSphericalFlatStage.localLaplacian
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hd := he.eventuallyEq_nhds.mono (fun y hy => hy.fderiv_eq (𝕜 := ℝ))
  have hc : (fun y => ((KPArch.volumeDensity d y *
        KPContActualSphericalFlatStage.inverseMetricWeight d y i j : ℝ) : ℂ) *
        fderiv ℝ f y (KPContActualSphericalFlatStage.coordinateDirection d i j)) =ᶠ[nhds z]
      (fun y => ((KPArch.volumeDensity d y *
        KPContActualSphericalFlatStage.inverseMetricWeight d y i j : ℝ) : ℂ) *
        fderiv ℝ g y (KPContActualSphericalFlatStage.coordinateDirection d i j)) :=
    hd.mono (fun y hy => by dsimp only; rw [hy])
  exact congrArg (fun A : KPArch.Space d →L[ℝ] ℂ =>
    A (KPContActualSphericalFlatStage.coordinateDirection d i j)) hc.fderiv_eq

private theorem localLaplacian_zero (n : ℕ) :
    KPContActualSphericalFlatStage.localLaplacian n 0 = 0 := by
  funext z
  unfold KPContActualSphericalFlatStage.localLaplacian
  simp only [fderiv_zero, Pi.zero_apply, ContinuousLinearMap.zero_apply, mul_zero]
  simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, Finset.sum_const_zero,
    mul_zero, neg_zero]

def Δloc (w : SmoothSections F ζ hζ C R P H U) :
    SmoothSections F ζ hζ C R P H U :=
  ⟨fun i => ⟨fun z => KPContActualSphericalFlatStage.localLaplacian
    (KPCuspLogShape.dimension F) (w.val i).val z, by
      refine ⟨?_, ?_⟩
      · intro z
        rcases (H.atlas (level F ζ hζ C R P H U)).line i |>.rank with hzero | htop
        · have hwzero : (w.val i).val = 0 := by
            funext y
            have hy := (w.val i).property.1 y
            rwa [hzero] at hy
          rw [hwzero]
          simp only [KPContActualSphericalFlatStage.localLaplacian, fderiv_zero,
            Pi.zero_apply, ContinuousLinearMap.zero_apply, mul_zero,
            fderiv_const, Finset.sum_const_zero, neg_zero]
          simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, Finset.sum_const_zero,
            mul_zero, neg_zero]
          exact (KPCuspGenuineMonodromy.scalarFiber F ζ hζ
            (level F ζ hζ C R P H U)).zero_mem
        · rw [htop]
          trivial
      · intro γ z
        obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective
          (γ : KPCuspArithmetic.PGL2 F)
        let g : Fin (KPCuspLogShape.dimension F) → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
          fun j => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F j).embedding A
        have ha (y : KPArch.Space (KPCuspLogShape.dimension F)) :
            KPArch.productAction _ g y = (γ : KPCuspArithmetic.PGL2 F) • y := by
          change _ = KPCuspSiegel.action F _ y
          rw [← hA, KPCuspSiegel.action_mk]
          rfl
        have hc : (fun y => (w.val i).val (KPArch.productAction _ g y)) =ᶠ[nhds z]
            fun y => (KPCuspGenuineMonodromy.chi F ζ hζ
              ((H.atlas (level F ζ hζ C R P H U)).line i |>.rho γ) : ℂ) * (w.val i).val y := by
          apply Filter.Eventually.of_forall
          intro y
          dsimp only
          rw [ha]
          exact (w.val i).property.2 γ y
        have he := KPContArchLaplacianNaturality.equivariant _ g _ z _ (w.property i) hc
        rw [ha] at he
        exact he⟩,
      fun i => smooth_laplacian _ _ (w.property i)⟩

private theorem rational_laplacian (γ : KPCuspArithmetic.PGL2 F)
    (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualSphericalFlatStage.localLaplacian _ (fun y => f (γ • y)) z =
      KPContActualSphericalFlatStage.localLaplacian _ f (γ • z) := by
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  let g := fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A
  have ha (y : KPArch.Space (KPCuspLogShape.dimension F)) :
      KPArch.productAction _ g y = γ • y := by
    change _ = KPCuspSiegel.action F _ y
    rw [← hA, KPCuspSiegel.action_mk]
    rfl
  have he := KPContArchLaplacianNaturality.pullback _ g f hf z
  simpa only [ha] using he

theorem localLaplacian_chart
    (w : SmoothSections F ζ hζ C R P H U)
    (a : KPContActualSectorSmoothTestModules.ActualChart
      (U := level F ζ hζ C R P H U) (H := H))
    (x : KPContCotangentOverlapRationalBranches.omega a) :
    KPContActualSectorSmoothTestModules.sectionFields
      (Δloc F ζ hζ C R P H U w).val a x =
    HyperbolicChart.laplacian (d F)
      (KPContActualSectorTestDifferentialDescent.liftExtension a
        (KPContActualSectorSmoothTestModules.sectionFields w.val a)) x.val := by
  let A := KPContCotangentActualOverlap.labeledA
    (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
  have he : KPContActualSectorTestDifferentialDescent.liftExtension a
      (KPContActualSectorSmoothTestModules.sectionFields w.val a) =ᶠ[nhds x.val]
        fun y => (w.val a.component).val (A y) := by
    have ho : IsOpen (KPContCotangentOverlapRationalBranches.omega a) :=
      a.domain_open.preimage KPContActualGlobalGreen.contDiff_labeledA.continuous
    filter_upwards [ho.mem_nhds x.property] with y hy
    simp only [KPContActualSectorTestDifferentialDescent.liftExtension, dif_pos hy]
    simp [KPContActualSectorSmoothTestModules.sectionFields,
      KPContCotangentActualOverlap.LiftedChart.coefficient,
      KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
      KPContCotangentActualOverlap.ChartKind.representative, A]
  rw [KPCuspCutoffGraphApproximation.laplacian_congr_nhds (d F) he]
  have hb := KPContArchLaplacianCoordinateBridge.bridge_equiv (d F)
    (KPCuspLogShape.dimension F) (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
    (w.val a.component).val (w.property a.component) x.val
  simp only [KPContActualSectorSmoothTestModules.sectionFields,
    KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
    KPContCotangentActualOverlap.ChartKind.representative, map_one, Units.val_one,
    one_mul, one_smul]
  exact hb

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (hΩ : Ω ⊆ KPContinuation.spectralDomain)
variable (f : ℂ → S)
variable (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (D : Descent F ζ hζ C R P H U ι B Ω f χ)

private theorem cutoff_zero_nhds (a : Cusps F ζ hζ C R P H U)
    (χ : KPCutoffSource.SmoothCuspCutoff T)
    (x : Covered F ζ hζ C R P H U) (hx : x ∉ ends F ζ hζ C R P H U B a) :
    ∀ᶠ y in nhds x, y ∈ ends F ζ hζ C R P H U B a →
      χ.toFun (height F ζ hζ C R P H U B a y) = 0 ∧
      deriv χ.toFun (height F ζ hζ C R P H U B a y) = 0 ∧
      deriv (deriv χ.toFun) (height F ζ hζ C R P H U B a y) = 0 := by
  let q := KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
  let E := KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a
  have hc : Continuous q := KPContSectorQuotientRelationsComparison.q_continuous _ _ _ _
  by_cases hxcl : q x ∈ closure E
  · have hxf : q x ∈ frontier E := by
      rw [frontier, (B.open_ends a).interior_eq]
      exact ⟨hxcl, hx⟩
    obtain ⟨V, hV, hxV, hz⟩ := B.boundary_zero_extension a (q x) hxf
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with y hy he
    have he' : q y ∈ KPContActualCollarBuffer.endSet F ζ hζ
        (level F ζ hζ C R P H U) R P H B.τ a := he
    simpa only [KPContActualCollarBuffer.zeroExtension, Set.indicator_of_mem he',
      KPContActualCutoffSmoothDescent.height, q]
      using hz χ (q y) hy
  · filter_upwards [hc.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxcl)] with y hy he
    exact False.elim (hy (subset_closure he))
private theorem cutoff_commutator_zero_nhds (s : ℂ) (hs : s ∈ Ω)
    (x : Covered F ζ hζ C R P H U) (hx : ∀ a, x ∉ ends F ζ hζ C R P H U B a) :
    ∀ᶠ y in nhds x,
      scalar F ζ hζ C R P H U (D.cutoff s) y = 0 ∧
      scalar F ζ hζ C R P H U (D.commutator s) y = 0 := by
  have hz : ∀ᶠ y in nhds x, ∀ a, y ∈ ends F ζ hζ C R P H U B a →
      (χ a).toFun (height F ζ hζ C R P H U B a y) = 0 ∧
      deriv (χ a).toFun (height F ζ hζ C R P H U B a y) = 0 ∧
      deriv (deriv (χ a).toFun) (height F ζ hζ C R P H U B a y) = 0 :=
    Filter.eventually_all.mpr (fun a => cutoff_zero_nhds F ζ hζ C R P H U B a (χ a) x (hx a))
  filter_upwards [hz] with y hy
  rw [D.cutoff_formula s hs, D.commutator_formula s hs]
  constructor
  · unfold cutoffScalar KPCutoffSource.cutoffSum
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with he
    · dsimp only
      rw [(hy a he).1, Complex.ofReal_zero, zero_mul]
    · rfl
  · unfold commutatorScalar KPCutoffSource.commutatorSum
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with he
    · simp only [KPCutoffSource.incomingCommutatorMultiplier,
        (hy a he).2.1, (hy a he).2.2, Complex.ofReal_zero, mul_zero, add_zero, sub_self, zero_mul]
    · rfl

private theorem scalar_phase_value (w : SmoothSections F ζ hζ C R P H U)
    (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
    (ε : rootsOfUnity 3 F) (z : KPCuspGenuineMonodromy.SymmetricSpace F) :
    scalar F ζ hζ C R P H U w
      (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
        (level F ζ hζ C R P H U)) (z, KPCuspGenuineMonodromy.central F ζ hζ ε *
          (H.atlas (level F ζ hζ C R P H U)).representative i)) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * (w.val i).val z := by
  have he := KPContSectorSmoothFramesSupport.phase_lift_formula F ζ hζ
    (level F ζ hζ C R P H U) R P H
    ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
      (level F ζ hζ C R P H U) R P H).symm w).val i ε z
  change scalar F ζ hζ C R P H U w _ = _ at he
  have hrec : KPContSectorScalarLineAlgebra.S F ζ hζ
      (level F ζ hζ C R P H U) R P H
      ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
        (level F ζ hζ C R P H U) R P H).symm w).val = w.val :=
    congrArg Subtype.val ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
      (level F ζ hζ C R P H U) R P H).apply_symm_apply w)
  rw [hrec] at he
  exact he

private theorem scalar_laplacian_zero_of_zero_nhds
    (w : SmoothSections F ζ hζ C R P H U)
    (x : Covered F ζ hζ C R P H U)
    (hx : scalar F ζ hζ C R P H U w =ᶠ[nhds x] 0) :
    scalar F ζ hζ C R P H U (Δloc F ζ hζ C R P H U w) x = 0 := by
  obtain ⟨⟨i,p⟩, hp⟩ :=
    (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ
      (level F ζ hζ C R P H U) R P H).surjective x
  obtain ⟨⟨m,z⟩, rfl⟩ := Quotient.exists_rep p
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective
    (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
      (level F ζ hζ C R P H U)) m
  change (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ
    (level F ζ hζ C R P H U) R P H) ⟨i, Quotient.mk _
      (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ
        (level F ζ hζ C R P H U) ε, z)⟩ = x at hp
  rw [KPContSectorPhaseComponentCharts.componentHomeomorph_mk] at hp
  let Q := fun y : KPArch.Space (KPCuspLogShape.dimension F) =>
    Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
      (level F ζ hζ C R P H U)) (y, KPCuspGenuineMonodromy.central F ζ hζ ε *
        (H.atlas (level F ζ hζ C R P H U)).representative i)
  have hc : Continuous Q := continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
  have hh : (fun y => (w.val i).val y) =ᶠ[nhds z] 0 := by
    have htz : Filter.Tendsto Q (nhds z) (nhds x) := by
      have h := hc.continuousAt (x := z)
      change Filter.Tendsto Q (nhds z) (nhds (Q z)) at h
      change Q z = x at hp
      rwa [hp] at h
    have he := hx.comp_tendsto htz
    filter_upwards [he] with y hy
    have hv := scalar_phase_value F ζ hζ C R P H U w i ε y
    change scalar F ζ hζ C R P H U w (Q y) = 0 at hy
    rw [hv] at hy
    exact (mul_eq_zero.mp hy).resolve_left (by
      exact Units.ne_zero (KPCuspGenuineMonodromy.chi F ζ hζ ε))
  rw [← hp, scalar_phase_value]
  change (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
    KPContActualSphericalFlatStage.localLaplacian _ (w.val i).val z = 0
  rw [localLaplacian_congr _ _ 0 z hh, localLaplacian_zero]
  exact mul_zero _

private theorem cutoff_laplacian_commutator_zero_nhds (s : ℂ) (hs : s ∈ Ω)
    (x : Covered F ζ hζ C R P H U) (hx : ∀ a, x ∉ ends F ζ hζ C R P H U B a) :
    ∃ V ∈ nhds x, ∀ y ∈ V,
      scalar F ζ hζ C R P H U (D.cutoff s) y = 0 ∧
      scalar F ζ hζ C R P H U (Δloc F ζ hζ C R P H U (D.cutoff s)) y = 0 ∧
      scalar F ζ hζ C R P H U (D.commutator s) y = 0 := by
  have he := cutoff_commutator_zero_nhds F ζ hζ C R P H U ι B Ω f χ D s hs x hx
  obtain ⟨V, hz, hV, hxV⟩ := mem_nhds_iff.mp he
  refine ⟨V, hV.mem_nhds hxV, ?_⟩
  intro y hy
  refine ⟨(hz hy).1, ?_, (hz hy).2⟩
  apply scalar_laplacian_zero_of_zero_nhds
  filter_upwards [hV.mem_nhds hy] with z hzV
  exact (hz hzV).1

private theorem incomingValue_radial (a : Cusps F ζ hζ C R P H U)
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (z : KPCuspCharts.Coordinates F) :
    incomingValue F ζ hζ C R P H U ι a s v z =
      KPIncomingCasimir.heightFactor (d F) s z.2 *
        KPContFlatCuspIncomingEvaluation.projectedScalar F ζ hζ C R P H U a
          (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s v) := by
  rw [incomingValue_height_formula F ζ hζ C R P H U ι a s hs v z,
    KPContFlatCuspIncomingEvaluation.b_formula,
    KPContFlatCuspIncomingEvaluation.zeroProjection_formula]

include B in
private theorem radial_cutoff_equation (a : Cusps F ζ hζ C R P H U)
    (s : ℂ) (hs : s ∈ Ω) (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    let t := KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z
    let b := KPContFlatCuspIncomingEvaluation.projectedScalar F ζ hζ C R P H U a
      (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s (f s))
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      (fun y => KPCutoffSource.radialCutoff (d F) (χ a).toFun s b
        (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) y)) z -
      KPContinuation.spectralCoordinate (d F : ℤ) s *
        KPCutoffSource.radialCutoff (d F) (χ a).toFun s b t =
      KPCutoffSource.incomingCommutatorMultiplier (d F) (χ a).toFun s t *
        (KPIncomingCasimir.heightFactor (d F) s t * b) := by
  dsimp only
  rw [radial_arch _ (Nat.ne_of_gt B.positive_dimension) _
    (KPCutoffSource.radialCutoff_smooth _ (χ a) _ _) z]
  conv_lhs => arg 1; arg 1; rw [B.dimension_formula]
  exact KPCutoffSource.radialCutoff_equation _
    (B.dimension_formula ▸ B.positive_dimension) (χ a) _ _ _

include hΩ in
private theorem cutoff_cusp_laplacian (s : ℂ) (hs : s ∈ Ω)
    (a : Cusps F ζ hζ C R P H U) (p : KPCuspCharts.Coordinates F) (hp : B.τ < p.2) :
    frameValue F ζ hζ C R P H U (Δloc F ζ hζ C R P H U (D.cutoff s)) a p -
      KPContinuation.spectralCoordinate (d F : ℤ) s *
        frameValue F ζ hζ C R P H U (D.cutoff s) a p =
      frameValue F ζ hζ C R P H U (D.commutator s) a p := by
  let b := KPContFlatCuspIncomingEvaluation.projectedScalar F ζ hζ C R P H U a
    (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s (f s))
  let γ := ((H.atlas (level F ζ hζ C R P H U)).cuspAtlas a.1).representative a.2
  let Q := KPCuspCharts.toArchHomeomorph F B.positive_dimension
  have hg : (fun y : KPArch.Space (KPCuspLogShape.dimension F) =>
      ((D.cutoff s).val a.1).val (γ • y)) =ᶠ[nhds (KPCuspCharts.toArch F p)]
      fun y => KPCutoffSource.radialCutoff (d F) (χ a).toFun s b
        (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) y) := by
    have ho : IsOpen {y : KPArch.Space (KPCuspLogShape.dimension F) | B.τ < (Q.symm y).2} :=
      isOpen_lt continuous_const (continuous_snd.comp Q.symm.continuous)
    have hm : KPCuspCharts.toArch F p ∈ {y | B.τ < (Q.symm y).2} := by
      change B.τ < (Q.symm (Q p)).2
      simpa using hp
    filter_upwards [ho.mem_nhds hm] with y hy
    have h := D.cutoff_frame s hs a (Q.symm y) hy
    rw [incomingValue_radial F ζ hζ C R P H U ι a s (hΩ hs) (f s) (Q.symm y)] at h
    have hQ : KPCuspCharts.toArch F (Q.symm y) = y := Q.apply_symm_apply y
    change ((D.cutoff s).val a.1).val (γ • KPCuspCharts.toArch F (Q.symm y)) = _ at h
    rw [hQ] at h
    change ((D.cutoff s).val a.1).val (γ • y) =
      ((χ a).toFun (KPCuspLogShape.meanHeight _ y) : ℂ) *
        KPIncomingCasimir.heightFactor (d F) s (KPCuspLogShape.meanHeight _ y) * b
    change ((D.cutoff s).val a.1).val (γ • y) =
      ((χ a).toFun (KPCuspLogShape.meanHeight _ y) : ℂ) *
        (KPIncomingCasimir.heightFactor (d F) s (KPCuspLogShape.meanHeight _ y) * b) at h
    exact h.trans (mul_assoc _ _ _).symm
  have hr := rational_laplacian F γ ((D.cutoff s).val a.1).val
    ((D.cutoff s).property a.1) (KPCuspCharts.toArch F p)
  have he := localLaplacian_congr _ _ _ (KPCuspCharts.toArch F p) hg
  rw [hr] at he
  change frameValue F ζ hζ C R P H U (Δloc F ζ hζ C R P H U (D.cutoff s)) a p = _ at he
  rw [he, D.cutoff_frame s hs a p hp, D.commutator_frame s hs a p hp,
    incomingValue_radial F ζ hζ C R P H U ι a s (hΩ hs) (f s) p]
  have ht := KPCuspCharts.toArch_meanHeight F B.positive_dimension p
  have hx := radial_cutoff_equation F ζ hζ C R P H U ι B Ω f χ a s hs
    (KPCuspCharts.toArch F p)
  dsimp only at hx
  rw [ht] at hx
  simpa only [KPCutoffSource.radialCutoff, b, mul_assoc] using hx

private theorem scalar_cusp_value (w : SmoothSections F ζ hζ C R P H U)
    (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (p : KPCuspCharts.Coordinates F) :
    scalar F ζ hζ C R P H U w (coveredPoint F ζ hζ C R P H U a ε p) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * frameValue F ζ hζ C R P H U w a p :=
  scalar_phase_value F ζ hζ C R P H U w a.1 ε
    (KPContSectorSmoothFramesSupport.cuspPoint F ζ hζ
      (level F ζ hζ C R P H U) R P H a.1 a.2 p)

include hΩ in
private theorem scalar_equation (s : ℂ) (hs : s ∈ Ω)
    (x : Covered F ζ hζ C R P H U) :
    scalar F ζ hζ C R P H U (Δloc F ζ hζ C R P H U (D.cutoff s)) x -
      KPContinuation.spectralCoordinate (d F : ℤ) s *
        scalar F ζ hζ C R P H U (D.cutoff s) x =
      scalar F ζ hζ C R P H U (D.commutator s) x := by
  by_cases hx : ∃ a, x ∈ ends F ζ hζ C R P H U B a
  · obtain ⟨l⟩ := (endLift_iff_mem_end F ζ hζ C R P H U B x).mpr hx
    rw [← l.point]
    simp only [scalar_cusp_value]
    have he := cutoff_cusp_laplacian F ζ hζ C R P H U ι B Ω hΩ f χ D
      s hs l.cusp l.coordinates l.high
    calc _ = (KPCuspGenuineMonodromy.chi F ζ hζ l.sheet : ℂ) *
        (frameValue F ζ hζ C R P H U (Δloc F ζ hζ C R P H U (D.cutoff s))
          l.cusp l.coordinates - KPContinuation.spectralCoordinate (d F : ℤ) s *
          frameValue F ζ hζ C R P H U (D.cutoff s) l.cusp l.coordinates) := by ring
      _ = _ := congrArg _ he
  · have hn : ∀ a, x ∉ ends F ζ hζ C R P H U B a := fun a ha => hx ⟨a, ha⟩
    obtain ⟨V, hV, hz⟩ := cutoff_laplacian_commutator_zero_nhds F ζ hζ C R P H U
      ι B Ω f χ D s hs x hn
    obtain ⟨hC, hΔ, hh⟩ := hz x (mem_of_mem_nhds hV)
    rw [hC, hΔ, hh, mul_zero, sub_self]

include hΩ in
private theorem section_equation (s : ℂ) (hs : s ∈ Ω) :
    Δloc F ζ hζ C R P H U (D.cutoff s) -
      KPContinuation.spectralCoordinate (d F : ℤ) s • D.cutoff s = D.commutator s := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  have he := scalar_equation F ζ hζ C R P H U ι B Ω hΩ f χ D s hs
    (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
      (level F ζ hζ C R P H U)) (z, (H.atlas (level F ζ hζ C R P H U)).representative i))
  have hp (w : SmoothSections F ζ hζ C R P H U) :
      scalar F ζ hζ C R P H U w
        (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
          (level F ζ hζ C R P H U)) (z, (H.atlas (level F ζ hζ C R P H U)).representative i)) =
        (w.val i).val z := by
    simpa using scalar_phase_value F ζ hζ C R P H U w i 1 z
  simp only [hp] at he
  exact he

structure Properties : Prop where

  equation : ∀ s ∈ Ω,
    Δloc F ζ hζ C R P H U (D.cutoff s) -
      KPContinuation.spectralCoordinate (d F : ℤ) s • D.cutoff s = D.commutator s

  chart_equation : ∀ (s : ℂ), s ∈ Ω →
    ∀ (a : KPContActualSectorSmoothTestModules.ActualChart
      (U := level F ζ hζ C R P H U) (H := H))
      (x : KPContCotangentOverlapRationalBranches.omega a),
    HyperbolicChart.laplacian (d F)
      (KPContActualSectorTestDifferentialDescent.liftExtension a
        (KPContActualSectorSmoothTestModules.sectionFields (D.cutoff s).val a)) x.val -
      KPContinuation.spectralCoordinate (d F : ℤ) s *
        KPContActualSectorSmoothTestModules.sectionFields (D.cutoff s).val a x =
      KPContActualSectorSmoothTestModules.sectionFields (D.commutator s).val a x

  end_equation : ∀ (s : ℂ) (hs : s ∈ Ω) (a : Cusps F ζ hζ C R P H U)
      (z : KPCuspCharts.Coordinates F), B.τ < z.2 →
    frameValue F ζ hζ C R P H U (Δloc F ζ hζ C R P H U (D.cutoff s)) a z -
      KPContinuation.spectralCoordinate (d F : ℤ) s *
        frameValue F ζ hζ C R P H U (D.cutoff s) a z =
    KPCutoffSource.incomingCommutatorMultiplier (d F) (χ a).toFun s z.2 *
      (Complex.exp ((d F : ℂ) * ((4 : ℂ) / 3 + 2 * s) * (z.2 : ℂ)) *
        ((KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s (hΩ hs)
          (f s)).val z.1.2).val (QuotientAddGroup.mk z.1.1))

  off_ends_locally : ∀ s ∈ Ω, ∀ x : Covered F ζ hζ C R P H U,
    (∀ a, x ∉ ends F ζ hζ C R P H U B a) →
    ∃ V ∈ nhds x, ∀ y ∈ V,
      scalar F ζ hζ C R P H U (D.cutoff s) y = 0 ∧
      scalar F ζ hζ C R P H U (Δloc F ζ hζ C R P H U (D.cutoff s)) y = 0 ∧
      scalar F ζ hζ C R P H U (D.commutator s) y = 0

end DedekindZetaZeroFree.KPContActualCutoffLocalCommutator

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cutoff_local_commutator
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (_hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H)
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (f : ℂ → S) (hf : DifferentiableOn ℂ f Ω)
    (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
      KPCutoffSource.SmoothCuspCutoff T)
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι B Ω f χ) :
    KPContActualCutoffLocalCommutator.Properties F ζ hζ C R P H U ι B Ω hΩ f χ D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact KPContActualCutoffLocalCommutator.section_equation F ζ hζ C R P H U
      ι B Ω hΩ f χ D
  · intro s hs a x
    rw [← KPContActualCutoffLocalCommutator.localLaplacian_chart]
    have he := KPContActualCutoffLocalCommutator.section_equation F ζ hζ C R P H U
      ι B Ω hΩ f χ D s hs
    have hv := congrArg (fun w : KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U =>
      KPContActualSectorSmoothTestModules.sectionFields w.val a x) he
    simp only [KPContActualSectorSmoothTestModules.sectionFields,
      KPContCotangentActualOverlap.LiftedChart.coefficient,
      KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
      KPContCotangentActualOverlap.ChartKind.representative, map_one, Units.val_one,
      one_mul, one_smul] at hv ⊢
    exact hv
  · intro s hs a z hz
    have he := KPContActualCutoffLocalCommutator.cutoff_cusp_laplacian F ζ hζ C R P H U
      ι B Ω hΩ f χ D s hs a z hz
    refine he.trans ?_
    rw [D.commutator_frame s hs a z hz,
      KPContActualCutoffSmoothDescent.incomingValue_height_formula F ζ hζ C R P H U
        ι a s (hΩ hs) (f s) z]
    rfl
  · exact KPContActualCutoffLocalCommutator.cutoff_laplacian_commutator_zero_nhds F ζ hζ
      C R P H U ι B Ω f χ D

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.ProductCasimir
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open scoped Matrix.Norms.Operator Classical
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric
open KPSmoothActualFlowData
open KPMsGreenFlux.FramedConormal.NativeShellStokes.IwasawaFieldJets
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming matrix_path_components → matrix_path_components
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming normSq_hasDerivAt → normSq_hasDerivAt
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes.IwasawaFieldJets renaming horizontalNumerator_hasDerivAt → horizontalNumerator_hasDerivAt
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes.IwasawaFieldJets renaming bottomDenominator_hasDerivAt → bottomDenominator_hasDerivAt

 abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
 def curve (i : Fin 6) (t : ℝ) : Mat := NormedSpace.exp ((t : ℂ) • basisMatrix i)

private theorem curve_entries (i : Fin 6) (r s : Fin 2) :
    HasDerivAt (fun t : ℝ => curve i t r s) (basisMatrix i r s) 0 := by
  simpa [curve] using matrix_path_components (1 : Mat) (basisMatrix i) r s

private theorem curve_mul_entries (i j : Fin 6) (r s : Fin 2) :
    HasDerivAt (fun t : ℝ => (curve i t * basisMatrix j) r s)
      ((basisMatrix i * basisMatrix j) r s) 0 := by
  convert ((curve_entries i r 0).mul_const (basisMatrix j 0 s)).add
      ((curve_entries i r 1).mul_const (basisMatrix j 1 s)) using 1 <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply] <;> rfl

 def numeratorSecond (i j : Fin 6) : ℂ :=
  (basisMatrix j 0 0) * star (basisMatrix i 1 0) +
    (basisMatrix i 0 0) * star (basisMatrix j 1 0) +
    star ((basisMatrix i * basisMatrix j) 1 0) +
    (basisMatrix i * basisMatrix j) 0 1 +
    basisMatrix j 0 1 * star (basisMatrix i 1 1) +
    basisMatrix i 0 1 * star (basisMatrix j 1 1)

private theorem numerator_second (i j : Fin 6) :
    HasDerivAt (fun t => horizontalNumeratorJet (curve i t) j)
      (numeratorSecond i j) 0 := by
  have h := curve_entries i
  have k := curve_mul_entries i j
  have hd := (((k 0 0).mul (h 1 0).star).add ((h 0 0).mul (k 1 0).star)).add
    (((k 0 1).mul (h 1 1).star).add ((h 0 1).mul (k 1 1).star))
  convert hd using 1
  · rfl
  · simp [numeratorSecond, curve, Matrix.one_apply]; ring

 def denominatorSecond (i j : Fin 6) : ℝ :=
  ![-4 * (basisMatrix i 1 1).re, 0,
    2 * (basisMatrix i 1 0).re, -2 * (basisMatrix i 1 0).im,
    2 * (basisMatrix i 1 0).re, 2 * (basisMatrix i 1 0).im] j

private theorem denominator_second (i j : Fin 6) :
    HasDerivAt (fun t => bottomDenominatorJet (curve i t) j)
      (denominatorSecond i j) 0 := by
  have h := curve_entries i
  have hn := ((normSq_hasDerivAt (h 1 0)).sub (normSq_hasDerivAt (h 1 1))).const_mul 2
  have hp := (h 1 0).mul (h 1 1).star
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hp).const_mul 2
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hp).const_mul 2
  fin_cases j
  · convert hn using 1 <;> simp [bottomDenominatorJet, denominatorSecond, curve, Matrix.one_apply] <;> ring
  · simpa [bottomDenominatorJet, denominatorSecond] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [bottomDenominatorJet, denominatorSecond, curve, Matrix.one_apply] using hr
  · convert hi.neg using 1 <;> simp [bottomDenominatorJet, denominatorSecond, curve, Matrix.one_apply, Pi.neg_apply] <;> rfl
  · simpa [bottomDenominatorJet, denominatorSecond, curve, Matrix.one_apply] using hr
  · simpa [bottomDenominatorJet, denominatorSecond, curve, Matrix.one_apply] using hi

 def horizontalSecond (i j : Fin 6) : ℂ :=
  numeratorSecond i j - horizontalNumeratorJet (1 : Mat) i * (bottomDenominatorJet (1 : Mat) j : ℂ)
    - horizontalNumeratorJet (1 : Mat) j * (bottomDenominatorJet (1 : Mat) i : ℂ)

 def verticalSecond (i j : Fin 6) : ℝ :=
  -denominatorSecond i j + bottomDenominatorJet (1 : Mat) j * bottomDenominatorJet (1 : Mat) i

private theorem horizontal_second (i j : Fin 6) :
    HasDerivAt (fun t => horizontalFieldJet (curve i t) j) (horizontalSecond i j) 0 := by
  have hN : HasDerivAt (fun t => horizontalNumerator (curve i t))
      (horizontalNumeratorJet (1 : Mat) i) 0 := by
    simpa [curve] using horizontalNumerator_hasDerivAt (1 : Mat) i
  have hD : HasDerivAt (fun t => (bottomDenominator (curve i t) : ℂ))
      (bottomDenominatorJet (1 : Mat) i : ℂ) 0 := by
    simpa [curve] using (bottomDenominator_hasDerivAt (1 : Mat) i).ofReal_comp
  have hDj := (denominator_second i j).ofReal_comp
  have hd := (((numerator_second i j).mul hD).sub (hN.mul hDj)).div (hD.pow 2)
    (by norm_num [curve, bottomDenominator])
  convert hd using 1
  · rfl
  · simp [horizontalSecond, curve, bottomDenominator, horizontalNumerator]; ring

private theorem vertical_second (i j : Fin 6) :
    HasDerivAt (fun t => verticalFieldJet (curve i t) j) (verticalSecond i j) 0 := by
  have hD : HasDerivAt (fun t => bottomDenominator (curve i t))
      (bottomDenominatorJet (1 : Mat) i) 0 := by
    simpa [curve] using bottomDenominator_hasDerivAt (1 : Mat) i
  have hd := (denominator_second i j).neg.div hD (by norm_num [curve, bottomDenominator])
  convert hd using 1
  · rfl
  · simp [verticalSecond, curve, bottomDenominator]

 def tangent (i : Fin 6) : KPArch.H3 :=
  (horizontalFieldJet (1 : Mat) i, verticalFieldJet (1 : Mat) i)

 def acceleration (i j : Fin 6) : KPArch.H3 :=
  (horizontalSecond i j, verticalSecond i j)

def localD (i : Fin 6) (f : Matrix.GeneralLinearGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : ℂ :=
  deriv (fun t : ℝ => f (g * matrixExponential ((t : ℂ) • basisMatrix i))) 0

 theorem localD_first (φ : KPArch.H3 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (i : Fin 6) :
    localD i (fun a => φ (KPArch.action a (0,0))) g =
      fderiv ℝ φ (KPArch.action g (0,0)) (horizontalFieldJet g i, verticalFieldJet g i) := by
  have h := ((hφ.differentiable (by simp)) (KPArch.action g (0,0))).hasFDerivAt
  have hz : g * matrixExponential (((0 : ℝ) : ℂ) • basisMatrix i) = g := by
    apply Units.ext
    simp [matrixExponential]
  have hb := actual_six_field_hasDerivAt g i
  have hd := (show HasFDerivAt φ (fderiv ℝ φ (KPArch.action g (0,0)))
      (KPArch.action (g * matrixExponential (((0 : ℝ) : ℂ) • basisMatrix i)) (0,0)) by
        simpa only [hz] using h).comp_hasDerivAt 0 hb
  simpa only [localD, Function.comp_def, hz] using hd.deriv

private theorem localD_second (φ : KPArch.H3 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (i j : Fin 6) :
    localD i (localD j (fun a => φ (KPArch.action a (0,0)))) 1 =
      fderiv ℝ (fderiv ℝ φ) (0,0) (tangent i) (tangent j) +
        fderiv ℝ φ (0,0) (acceleration i j) := by
  have hfirst : localD j (fun a => φ (KPArch.action a (0,0))) =
      fun a => fderiv ℝ φ (KPArch.action a (0,0))
        (horizontalFieldJet a j, verticalFieldJet a j) :=
    funext (fun a => localD_first φ hφ a j)
  rw [hfirst]
  have hb := actual_six_field_hasDerivAt (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) i
  have hfd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (by simp) : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ)).differentiable (by simp)
  have hz : KPArch.action (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) (0,0) = (0,0) :=
    (KPArch.action_laws 1 1 (0,0)).1
  have h0 : matrixExponential (((0 : ℝ) : ℂ) • basisMatrix i) = 1 := by
    apply Units.ext
    simp [matrixExponential]
  simp only [one_mul] at hb
  have hfd0 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (0,0))
      (KPArch.action (matrixExponential (((0 : ℝ) : ℂ) • basisMatrix i)) (0,0)) := by
    rw [h0, hz]
    exact (hfd (0,0)).hasFDerivAt
  have hdf := hfd0.comp_hasDerivAt 0 hb
  have hv : HasDerivAt (fun t : ℝ =>
      (horizontalFieldJet (matrixExponential ((t : ℂ) • basisMatrix i)) j,
       verticalFieldJet (matrixExponential ((t : ℂ) • basisMatrix i)) j))
      (acceleration i j) 0 := by
    exact (horizontal_second i j).prodMk (vertical_second i j)
  have hd := hdf.clm_apply hv
  have h0 : matrixExponential (((0 : ℝ) : ℂ) • basisMatrix i) = 1 := by
    apply Units.ext
    simp [matrixExponential]
  simpa only [localD, one_mul, Function.comp_def, h0, hz, tangent, acceleration, add_comm, Units.val_one] using hd.deriv

private theorem contraction
    (Q : KPArch.H3 →L[ℝ] KPArch.H3 →L[ℝ] ℂ) (L : KPArch.H3 →L[ℝ] ℂ) :
    -((1 : ℂ) / 4) *
      (Q (tangent 0) (tangent 0) + L (acceleration 0 0) -
       (Q (tangent 1) (tangent 1) + L (acceleration 1 1)) +
       2 * (Q (tangent 2) (tangent 4) + L (acceleration 2 4) +
         (Q (tangent 4) (tangent 2) + L (acceleration 4 2)) -
         (Q (tangent 3) (tangent 5) + L (acceleration 3 5)) -
         (Q (tangent 5) (tangent 3) + L (acceleration 5 3)))) =
      -Q (0,1) (0,1) - Q (1,0) (1,0) - Q (Complex.I,0) (Complex.I,0) +
        2 * L (0,1) := by
  have h2 : ((0,2) : KPArch.H3) = (2 : ℝ) • (0,1) := by ext <;> norm_num
  have hn2 : ((0,-2) : KPArch.H3) = (-2 : ℝ) • (0,1) := by ext <;> norm_num
  have hi : ((-Complex.I,0) : KPArch.H3) = -(Complex.I,0) := by ext <;> simp
  norm_num [tangent, acceleration, horizontalSecond, verticalSecond, numeratorSecond,
    denominatorSecond, horizontalFieldJet, verticalFieldJet, horizontalNumeratorJet,
    horizontalNumerator, bottomDenominatorJet, bottomDenominator, basisMatrix, sl2Matrix,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h2, hn2, hi, map_smul, map_neg, smul_apply, neg_apply, Complex.real_smul]
  norm_num
  have hzero : ((0,0) : KPArch.H3) = 0 := rfl
  simp only [hzero, map_zero, zero_apply]
  ring

 theorem basepoint_casimir (φ : KPArch.H3 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    -((1 : ℂ) / 4) *
      (localD 0 (localD 0 (fun a => φ (KPArch.action a (0,0)))) 1 -
       localD 1 (localD 1 (fun a => φ (KPArch.action a (0,0)))) 1 +
       2 * (localD 2 (localD 4 (fun a => φ (KPArch.action a (0,0)))) 1 +
         localD 4 (localD 2 (fun a => φ (KPArch.action a (0,0)))) 1 -
         localD 3 (localD 5 (fun a => φ (KPArch.action a (0,0)))) 1 -
         localD 5 (localD 3 (fun a => φ (KPArch.action a (0,0)))) 1)) =
      -fderiv ℝ (fderiv ℝ φ) (0,0) (0,1) (0,1) -
        fderiv ℝ (fderiv ℝ φ) (0,0) (1,0) (1,0) -
        fderiv ℝ (fderiv ℝ φ) (0,0) (Complex.I,0) (Complex.I,0) +
        2 * fderiv ℝ φ (0,0) (0,1) := by
  simp_rw [localD_second φ hφ]
  exact contraction _ _

private theorem second_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (by simp) : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f)).differentiable (by simp)) x
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hh := congrArg (fun A : E →L[ℝ] ℂ => A v) he.fderiv
  simpa using hh

 theorem first_precomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (L : KPArch.H3 →L[ℝ] E)
    (x v : KPArch.H3) :
    fderiv ℝ (f ∘ L) x v = fderiv ℝ f (L x) (L v) := by
  rw [fderiv_comp x ((hf.differentiable (by simp)) (L x)) L.differentiableAt]
  simp

private theorem second_precomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (L : KPArch.H3 →L[ℝ] E)
    (x v w : KPArch.H3) :
    fderiv ℝ (fderiv ℝ (f ∘ L)) x v w = fderiv ℝ (fderiv ℝ f) (L x) (L v) (L w) := by
  rw [← second_apply (f ∘ L) (hf.comp L.contDiff) x v w]
  simp_rw [first_precomp f hf L]
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y (L w)) (L x) := by
    have hh : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact (((hh.differentiable (by simp)) (L x)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (L w) (L x))).differentiableAt
  change fderiv ℝ ((fun y => fderiv ℝ f y (L w)) ∘ L) x v = _
  rw [fderiv_comp x hd L.differentiableAt]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
  exact second_apply f hf (L x) (L v) (L w)

def localCasimir (f : Matrix.GeneralLinearGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : ℂ :=
  -((1 : ℂ) / 4) * (localD 0 (localD 0 f) g - localD 1 (localD 1 f) g +
    2 * (localD 2 (localD 4 f) g + localD 4 (localD 2 f) g -
      localD 3 (localD 5 f) g - localD 5 (localD 3 f) g))

def productCasimir (d : ℕ) (f : KPArch.Space d → ℂ)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) : ℂ :=
  ∑ i : Fin d, localCasimir
    (fun a => f (fun k => KPArch.action (Function.update g i a k) (0,0))) (g i)

 theorem product_basepoint_casimir (d : ℕ) (f : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    productCasimir d f (fun _ => 1) =
      KPContActualSphericalFlatStage.localLaplacian d f 0 := by
  change productCasimir d f (fun _ => 1) = KPContFlatCuspCasimirSpecialization.Δloc d f 0
  rw [KPContFlatCuspCasimirSpecialization.Δloc_coordinate_expression d f (hf.of_le (by simp))]
  unfold productCasimir
  apply Finset.sum_congr rfl
  intro i _
  let L : KPArch.H3 →L[ℝ] KPArch.Space d := ContinuousLinearMap.single ℝ (fun _ : Fin d => KPArch.H3) i
  have he (a : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      (fun k => KPArch.action (Function.update (fun _ : Fin d => (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ)) i a k) (0,0)) =
        L (KPArch.action a (0,0)) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [L]
    · simp [L, Function.update_of_ne hk, Pi.single_eq_of_ne hk, (KPArch.action_laws 1 1 (0,0)).1]
  simp_rw [he]
  rw [show localCasimir (fun a => f (L (KPArch.action a (0,0)))) 1 =
      -fderiv ℝ (fderiv ℝ (f ∘ L)) (0,0) (0,1) (0,1) -
        fderiv ℝ (fderiv ℝ (f ∘ L)) (0,0) (1,0) (1,0) -
        fderiv ℝ (fderiv ℝ (f ∘ L)) (0,0) (Complex.I,0) (Complex.I,0) +
        2 * fderiv ℝ (f ∘ L) (0,0) (0,1) from basepoint_casimir (f ∘ L) (hf.comp L.contDiff)]
  rw [second_precomp f hf L, second_precomp f hf L, second_precomp f hf L, first_precomp f hf L]
  simp only [KPArch.height, Pi.zero_apply, Prod.snd_zero, Real.exp_zero, one_pow,
    Complex.ofReal_one, one_smul, smul_eq_mul]
  simp_rw [second_apply f hf]
  have h0 : L (0,0) = 0 := L.map_zero
  rw [h0]
  simp only [KPContFlatCuspCasimirSpecialization.coordinateDirection, ↓reduceIte,
    show L (0,1) = Pi.single i (0,1) from rfl,
    show L (1,0) = Pi.single i (1,0) from rfl,
    show L (Complex.I,0) = Pi.single i (Complex.I,0) from rfl]
  norm_num
  ring

 theorem localD_left (i : Fin 6) (f : Matrix.GeneralLinearGroup (Fin 2) ℂ → ℂ)
    (a g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    localD i (fun x => f (a*x)) g = localD i f (a*g) := by
  simp only [localD, mul_assoc]

private theorem localCasimir_left (f : Matrix.GeneralLinearGroup (Fin 2) ℂ → ℂ)
    (a g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    localCasimir (fun x => f (a*x)) g = localCasimir f (a*g) := by
  have h (i : Fin 6) : localD i (fun x => f (a*x)) = fun x => localD i f (a*x) :=
    funext (localD_left i f a)
  unfold localCasimir
  simp only [h, localD_left]

private theorem productCasimir_pullback (d : ℕ) (f : KPArch.Space d → ℂ)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    productCasimir d (fun y => f (KPArch.productAction d g y)) (fun _ => 1) =
      productCasimir d f g := by
  unfold productCasimir
  apply Finset.sum_congr rfl
  intro i _
  have he (a : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      KPArch.productAction d g
          (fun k => KPArch.action (Function.update (fun _ : Fin d => (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ)) i a k) (0,0)) =
        fun k => KPArch.action (Function.update g i (g i * a) k) (0,0) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [KPArch.productAction, Function.update_self]
      exact (KPArch.action_laws (g i) a (0,0)).2.symm
    · simp only [KPArch.productAction, Function.update_of_ne hk,
        (KPArch.action_laws 1 1 (0,0)).1]
  simp_rw [he]
  exact (localCasimir_left
    (fun a => f (fun k => KPArch.action (Function.update g i a k) (0,0))) (g i) 1).trans
      (by rw [mul_one])

 theorem product_casimir (d : ℕ) (f : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    productCasimir d f g = KPContActualSphericalFlatStage.localLaplacian d f
      (fun i => KPArch.action (g i) (0,0)) := by
  rw [← productCasimir_pullback]
  have hb := product_basepoint_casimir d (f ∘ KPArch.productAction d g)
    (hf.comp ((KPArch.productAction_contDiff d g).of_le (by simp)))
  simp only [Function.comp_def] at hb
  rw [hb]
  exact KPContArchLaplacianNaturality.pullback d g f hf 0

end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.ArchimedeanCasimir
section






noncomputable section
open scoped Classical NumberField BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric
open KPSmoothActualFlowData
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming flow_apply → flow_apply
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes.IwasawaFieldJets renaming pgl_action_out → pgl_action_out

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def archRight (w : NumberField.InfinitePlace F) (j : Fin 6)
    (f : GInfinity F → ℂ) (a : GInfinity F) : ℂ :=
  deriv (fun t : ℝ => f (a * flow F (w,j) t)) 0

def archCasimir (f : GInfinity F → ℂ) (a : GInfinity F) : ℂ :=
  ∑ w : NumberField.InfinitePlace F, -((1 : ℂ) / 4) *
    (archRight F w 0 (archRight F w 0 f) a - archRight F w 1 (archRight F w 1 f) a +
      2 * (archRight F w 2 (archRight F w 4 f) a + archRight F w 4 (archRight F w 2 f) a -
        archRight F w 3 (archRight F w 5 f) a - archRight F w 5 (archRight F w 3 f) a))

include ζ hζ

private theorem arch_twice (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ)
    (a : GInfinity F) (i : Fin (KPCuspLogShape.dimension F)) (j k : Fin 6) :
    archRight F (KPCusp.complexPlace F i) j
      (archRight F (KPCusp.complexPlace F i) k (f ∘ KPMsFixedHaarDisintegration.archBasepoint F)) a =
    localD j (localD k (fun b => f (fun v => KPArch.action
      (Function.update (fun v => (a (KPCusp.complexPlace F v)).out) i b v) (0,0))))
      (a (KPCusp.complexPlace F i)).out := by
  unfold archRight localD
  congr 1
  funext t
  congr 1
  funext u
  apply congrArg f
  funext v
  change KPArch.action (((a * flow F (KPCusp.complexPlace F i,j) t) *
      flow F (KPCusp.complexPlace F i,k) u) (KPCusp.complexPlace F v)).out (0,0) = _
  simp only [Pi.mul_apply, flow_apply]
  by_cases hv : v = i
  · subst v
    simp only [↓reduceIte, Function.update_self]
    have hm : Matrix.ProjGenLinGroup.mk (a (KPCusp.complexPlace F i)).out =
        a (KPCusp.complexPlace F i) := Quotient.out_eq _
    conv_lhs => rw [← hm, ← map_mul, ← map_mul]
    exact pgl_action_out _ _
  · have hp : KPCusp.complexPlace F v ≠ KPCusp.complexPlace F i := by
      intro he
      apply hv
      exact (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).symm.injective he
    simp only [hp, ↓reduceIte, mul_one, Function.update_of_ne hv]

 theorem arch_casimir (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : GInfinity F) :
    archCasimir F (f ∘ KPMsFixedHaarDisintegration.archBasepoint F) a =
      KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) f
        (KPMsFixedHaarDisintegration.archBasepoint F a) := by
  change _ = KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) f
    (fun i => KPArch.action (a (KPCusp.complexPlace F i)).out (0,0))
  rw [← product_casimir _ f hf (fun i => (a (KPCusp.complexPlace F i)).out)]
  unfold archCasimir productCasimir
  rw [← (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  change -((1 : ℂ) / 4) * _ = _
  simp only [show (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).symm i =
    KPCusp.complexPlace F i from rfl, arch_twice F ζ hζ, localCasimir]

 theorem original_slice_casimir
    (h : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (e : (GInfinity F × KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ) ≃ₜ*
      KPGlobalTorusFunctionData.G F ζ hζ)
    (he : ∀ a c, e (a,c) = archimedeanInsertion F ζ hζ a * c.val)
    (c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ)
    (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hslice : ∀ b, h (e (b,c)) = f (KPMsFixedHaarDisintegration.archBasepoint F b))
    (a : GInfinity F) :
    KPMsGreenFlux.casimir F ζ hζ h (e (a,c)) =
      KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) f
        (KPMsFixedHaarDisintegration.archBasepoint F a) := by
  have hright (q : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
      (w : NumberField.InfinitePlace F) (j : Fin 6) (b : GInfinity F) :
      KPMsGreenFlux.rightDerivative F ζ hζ w j q (e (b,c)) =
        archRight F w j (fun x => q (e (x,c))) b := by
    unfold KPMsGreenFlux.rightDerivative archRight
    congr 1
    funext t
    congr 1
    have hi : e (flow F (w,j) t,1) = archimedeanInsertion F ζ hζ (flow F (w,j) t) := by
      rw [he]; simp
    rw [← hi, ← map_mul]
    simp
  have hcas : KPMsGreenFlux.casimir F ζ hζ h (e (a,c)) =
      archCasimir F (fun b => h (e (b,c))) a := by
    unfold KPMsGreenFlux.casimir archCasimir
    simp_rw [hright]
  rw [hcas, show (fun b => h (e (b,c))) = f ∘ KPMsFixedHaarDisintegration.archBasepoint F
    from funext hslice]
  exact arch_casimir F ζ hζ f hf a

end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalMetric

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.HolomorphicFunctions.SmoothFamilies.UniformJetCauchyConvergence
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.ContourLift

open KPContLocalNorm
open scoped NNReal

theorem scalar_jet_cauchy_uniform {n : ℕ} (B : LocalBall n)
    (O : Set ℂ) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier)
    (hjets : Raw.JetContinuousOn B f O)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hclosed : Metric.closedBall c ρ ⊆ O)
    (hhol : ∀ (m : ℕ) (α : MultiIndex n m) (x : Space n), x ∈ B.carrier →
      DifferentiableOn ℂ (fun z => coordinateDerivative α (f z) x) (Metric.ball c ρ))
    (K : Set (Space n)) (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (m : ℕ) (r : ℝ) (hr : 0 ≤ r) (hrρ : r < ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall c r,
      ∀ α : MultiIndex n m, ∀ x : K,
        ‖(∑ j ∈ Finset.range M, (z - c) ^ j *
          ((cauchyPowerSeries (fun w => coordinateDerivative α (f w) x) c ρ j)
            (fun _ => (1 : ℂ)))) - coordinateDerivative α (f z) x‖ < ε := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let J : ℂ → CompactJets K m := fun z =>
    if hz : z ∈ O then fun α =>
      ⟨fun x => coordinateDerivative α (f z) x,
        ((finite_coordinate_derivative_smooth B (hf z hz) α.directions).continuousOn.mono
          hKB).restrict⟩ else 0
  have hJ : ContinuousOn J O := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply Metric.continuous_iff.mpr
    intro z₀ η hη
    obtain ⟨δ, hδ, hb⟩ := hjets z₀ z₀.property K hK hKB m η hη
    refine ⟨δ, hδ, ?_⟩
    intro z hz
    rw [dist_eq_norm]
    apply (pi_norm_lt_iff hη).mpr
    intro α
    apply (ContinuousMap.norm_lt_iff _ hη).mpr
    intro x
    change ‖J z α x - J z₀ α x‖ < η
    simp only [J, dif_pos z.property, dif_pos z₀.property]
    change ‖coordinateDerivative α (f z) x - coordinateDerivative α (f z₀) x‖ < η
    have he := finite_coordinate_derivative_sub B (hf z z.property) (hf z₀ z₀.property)
      α.directions (hKB x.property)
    change coordinateDerivative α (fun y => f z y - f z₀ y) x =
      coordinateDerivative α (f z) x - coordinateDerivative α (f z₀) x at he
    rw [← he]
    exact hb z z.property hz α x
  have hscalar (α : MultiIndex n m) (x : K) :
      ContinuousOn (fun z => coordinateDerivative α (f z) x) O := by
    let L : CompactJets K m →L[ℂ] ℂ :=
      (ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.proj α)
    exact (L.continuous.comp_continuousOn hJ).congr (by
      intro z hz
      change coordinateDerivative α (f z) x = J z α x
      simp only [J, dif_pos hz]
      rfl)
  have hcirc : Continuous (fun θ => J (circleMap c ρ θ)) :=
    hJ.comp_continuous (continuous_circleMap c ρ)
      (fun θ => hclosed (Metric.sphere_subset_closedBall (circleMap_mem_sphere c hρ.le θ)))
  let A : ℝ := (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖J (circleMap c ρ θ)‖
  have hcoef (j : ℕ) (α : MultiIndex n m) (x : K) :
      ‖(cauchyPowerSeries (fun w => coordinateDerivative α (f w) x) c ρ j)
        (fun _ => (1 : ℂ))‖ ≤ A * ρ⁻¹ ^ j := by
    have hscirc : Continuous (fun θ => coordinateDerivative α (f (circleMap c ρ θ)) x) :=
      (hscalar α x).comp_continuous (continuous_circleMap c ρ)
        (fun θ => hclosed (Metric.sphere_subset_closedBall (circleMap_mem_sphere c hρ.le θ)))
    have hb : ∀ θ, ‖coordinateDerivative α (f (circleMap c ρ θ)) x‖ ≤
        ‖J (circleMap c ρ θ)‖ := by
      intro θ
      have hz := hclosed (Metric.sphere_subset_closedBall (circleMap_mem_sphere c hρ.le θ))
      calc
        _ = ‖J (circleMap c ρ θ) α x‖ := by simp only [J, dif_pos hz]; rfl
        _ ≤ ‖J (circleMap c ρ θ) α‖ := ContinuousMap.norm_coe_le_norm _ x
        _ ≤ _ := norm_le_pi_norm _ α
    calc
      _ ≤ ‖cauchyPowerSeries (fun w => coordinateDerivative α (f w) x) c ρ j‖ := by
        simpa using (cauchyPowerSeries (fun w => coordinateDerivative α (f w) x) c ρ j).le_opNorm
          (fun _ => (1 : ℂ))
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi,
          ‖coordinateDerivative α (f (circleMap c ρ θ)) x‖) * ρ⁻¹ ^ j := by
        simpa [abs_of_pos hρ] using norm_cauchyPowerSeries_le
          (fun w => coordinateDerivative α (f w) x) c ρ j
      _ ≤ A * ρ⁻¹ ^ j := by
        dsimp [A]
        gcongr
        exact intervalIntegral.integral_mono_on (by positivity) (hscirc.norm.intervalIntegrable _ _)
          (hcirc.norm.intervalIntegrable _ _) (fun θ _ => hb θ)
  let X := Metric.closedBall c r × MultiIndex n m × K
  let g : ℕ → X → ℂ := fun j p => (p.1.val - c) ^ j *
    (cauchyPowerSeries (fun w => coordinateDerivative p.2.1 (f w) p.2.2) c ρ j)
      (fun _ => (1 : ℂ))
  have hmajor : ∀ j p, ‖g j p‖ ≤ A * (r / ρ) ^ j := by
    intro j p
    have hz : ‖p.1.val - c‖ ≤ r := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp p.1.property
    dsimp [g]
    rw [norm_mul, norm_pow]
    calc
      _ ≤ r ^ j * ‖(cauchyPowerSeries
          (fun w => coordinateDerivative p.2.1 (f w) p.2.2) c ρ j) (fun _ => (1 : ℂ))‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz j) (norm_nonneg _)
      _ ≤ r ^ j * (A * ρ⁻¹ ^ j) :=
        mul_le_mul_of_nonneg_left (hcoef j p.2.1 p.2.2) (pow_nonneg hr j)
      _ = A * (r / ρ) ^ j := by rw [div_eq_mul_inv, mul_pow]; ring
  have hs : Summable (fun j => A * (r / ρ) ^ j) :=
    (summable_geometric_of_lt_one (div_nonneg hr hρ.le)
      ((div_lt_one hρ).mpr hrρ)).mul_left A
  have hsum (p : X) : (∑' j, g j p) = coordinateDerivative p.2.1 (f p.1.val) p.2.2 := by
    let R : ℝ≥0 := ⟨ρ, hρ.le⟩
    have hd : DiffContOnCl ℂ (fun z => coordinateDerivative p.2.1 (f z) p.2.2)
        (Metric.ball c (R : ℝ)) := by
      refine ⟨hhol m p.2.1 p.2.2 (hKB p.2.2.property), ?_⟩
      exact ((hscalar p.2.1 p.2.2).mono hclosed).mono
        (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
    have hp := hd.hasFPowerSeriesOnBall (show 0 < R from hρ)
    have hz : p.1.val ∈ Metric.eball c (R : ENNReal) := by
      rw [Metric.eball_coe]
      exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp p.1.property).trans_lt hrρ)
    have ht := hp.hasSum_sub hz
    convert ht.tsum_eq using 1
    congr 1
    funext j
    dsimp [g]
    simp [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, mul_comm, R]
    exact Or.inl rfl
  have hu := tendstoUniformly_tsum_nat hs hmajor
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hu) ε hε)
  refine ⟨N, ?_⟩
  intro M hM z hz α x
  have hh := hN M hM (⟨z, hz⟩, α, x)
  rw [hsum] at hh
  simpa only [dist_eq_norm, norm_sub_rev, g] using hh

end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.ContourLift

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.HolomorphicFunctions.SmoothFamilies.HilbertCauchyCoefficientLifting
section







section

noncomputable section

namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.ContourLift

open MeasureTheory KPContLocalNorm

private theorem cauchy_map {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (g : ℂ → E) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (j : ℕ) (hg : CircleIntegrable g c r) :
    L ((cauchyPowerSeries g c r j) (fun _ => (1 : ℂ))) =
      (cauchyPowerSeries (fun z => L (g z)) c r j) (fun _ => (1 : ℂ)) := by
  have hne : c ∉ Metric.sphere c |r| := by
    simp [Metric.mem_sphere, abs_of_pos hr, (ne_of_gt hr).symm]
  have hi := hg.sub_zpow_smul (-(j : ℤ) - 1) hne
  have hi' : CircleIntegrable (fun z => (z - c)⁻¹ ^ j • (z - c)⁻¹ • g z) c r := by
    convert hi using 1
    funext z
    rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by omega]
    rw [zpow_neg, zpow_natCast]
    simp [smul_smul, pow_succ, mul_inv_rev, mul_comm]
  rw [cauchyPowerSeries_apply, cauchyPowerSeries_apply, map_smul]
  simp only [one_div]
  have hm : L (∮ z in C(c, r), (z - c)⁻¹ ^ j • (z - c)⁻¹ • g z) =
      ∮ z in C(c, r), L ((z - c)⁻¹ ^ j • (z - c)⁻¹ • g z) := by
    rw [circleIntegral, circleIntegral, ← L.intervalIntegral_comp_comm hi'.out]
    simp only [map_smul]
  rw [hm]
  simp only [map_smul]

private theorem cauchy_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g h : ℂ → E) (c : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (he : Set.EqOn g h (Metric.sphere c r)) (j : ℕ) :
    (cauchyPowerSeries g c r j) (fun _ => (1 : ℂ)) =
      (cauchyPowerSeries h c r j) (fun _ => (1 : ℂ)) := by
  rw [cauchyPowerSeries_apply, cauchyPowerSeries_apply]
  congr 1
  apply circleIntegral.integral_congr hr
  intro z hz
  dsimp only
  rw [he hz]

private theorem zero_derivative {n : ℕ} (u : Space n → ℂ) :
    coordinateDerivative (⟨fun _ => 0, by simp⟩ : MultiIndex n 0) u = u := by
  have hn : ∀ l : List (Fin n), l.flatMap (fun _ => ([] : List (Fin n))) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simpa using ih
  simp [coordinateDerivative, MultiIndex.directions, coordinateDerivativeList, hn]

 def compactFamily {n : ℕ} (B : LocalBall n) (K : Set (Space n))
    (hK : K ⊆ B.carrier) (O : Set ℂ) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier) : ℂ → C(K, ℂ) := by
  classical
  exact fun z => if hz : z ∈ O then ⟨fun x => f z x,
    ((hf z hz).continuousOn.mono hK).restrict⟩ else 0

private theorem compactFamily_continuous {n : ℕ} (B : LocalBall n)
    (K : Set (Space n)) (hc : IsCompact K) (hK : K ⊆ B.carrier)
    (O : Set ℂ) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier)
    (hj : Raw.JetContinuousOn B f O) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
    ContinuousOn (compactFamily B K hK O f hf) O := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  apply continuousOn_iff_continuous_restrict.mpr
  apply Metric.continuous_iff.mpr
  intro z₀ ε hε
  obtain ⟨δ, hδ, hb⟩ := hj z₀ z₀.property K hc hK 0 ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_lt_iff _ hε).mpr
  intro x
  change ‖compactFamily B K hK O f hf z x - compactFamily B K hK O f hf z₀ x‖ < ε
  simp only [compactFamily, dif_pos z.property, dif_pos z₀.property]
  change ‖f z x - f z₀ x‖ < ε
  simpa only [zero_derivative] using
    hb z z.property hz (⟨fun _ => 0, by simp⟩ : MultiIndex n 0) x

set_option maxHeartbeats 800000 in
private theorem coefficient_on_compact {n : ℕ} (B : LocalBall n)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] BallL2 B) (O : Set ℂ) (v : ℂ → H)
    (hv : ContinuousOn v O) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier ∧
      (f z =ᵐ[volume.restrict B.carrier] (fun x => R (v z) x)))
    (hj : Raw.JetContinuousOn B f O)
    (c : ℂ) (r : ℝ) (hr : 0 < r) (hs : Metric.closedBall c r ⊆ O)
    (j : ℕ) (K : Set (Space n)) (hc : IsCompact K) (hK : K ⊆ B.carrier) :
    (fun x => (cauchyPowerSeries (fun z => f z x) c r j) (fun _ => (1 : ℂ)))
      =ᵐ[(volume.restrict B.carrier).restrict K]
        (fun x => R ((cauchyPowerSeries v c r j) (fun _ => (1 : ℂ))) x) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let μK : Measure K := (volume.restrict B.carrier).comap Subtype.val
  haveI : IsFiniteMeasure μK := by
    apply (isFiniteMeasure_iff μK).mpr
    dsimp [μK]
    rw [comap_subtype_coe_apply hc.measurableSet, Set.image_univ, Subtype.range_coe]
    exact lt_of_le_of_lt (Measure.restrict_le_self K) hc.measure_lt_top
  let F := compactFamily B K hK O f (fun z hz => (hf z hz).1)
  have hF : CircleIntegrable F c r :=
    ((compactFamily_continuous B K hc hK O f (fun z hz => (hf z hz).1) hj).mono
      (Metric.sphere_subset_closedBall.trans hs)).circleIntegrable hr.le
  have hv' : CircleIntegrable v c r :=
    (hv.mono (Metric.sphere_subset_closedBall.trans hs)).circleIntegrable hr.le
  let S := LpToLpRestrictCLM (Space n) ℂ ℂ (volume.restrict B.carrier) 2 K
  have hS (u : BallL2 B) : S u =ᵐ[(volume.restrict B.carrier).restrict K] u :=
    LpToLpRestrictCLM_coeFn ℂ K u
  let mp : MeasurePreserving (Subtype.val : K → Space n) μK
      ((volume.restrict B.carrier).restrict K) :=
    measurePreserving_subtype_coe hc.measurableSet
  let T : BallL2 B →L[ℂ] Lp ℂ 2 μK :=
    (Lp.compMeasurePreservingₗᵢ ℂ Subtype.val mp).toContinuousLinearMap.comp S
  have hT (u : BallL2 B) : T u =ᵐ[μK] (fun x : K => u x) :=
    (Lp.coeFn_compMeasurePreserving (S u) mp).trans
      (mp.quasiMeasurePreserving.ae_eq (hS u))
  let A : C(K, ℂ) →L[ℂ] Lp ℂ 2 μK := ContinuousMap.toLp 2 μK ℂ
  have he : Set.EqOn (fun z => A (F z)) (fun z => T (R (v z))) (Metric.sphere c r) := by
    intro z hz
    have hzO := hs (Metric.sphere_subset_closedBall hz)
    apply Lp.ext
    have hfe : (f z) =ᵐ[(volume.restrict B.carrier).restrict K] (fun x => R (v z) x) := by
      exact ae_restrict_of_ae (s := K) (hf z hzO).2
    refine (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (μ := μK) (F z)).trans ?_
    refine Filter.EventuallyEq.trans ?_ (hT (R (v z))).symm
    have hh := mp.quasiMeasurePreserving.ae_eq hfe
    simp only [F, compactFamily, dif_pos hzO]
    exact hh
  have hcoeff : A ((cauchyPowerSeries F c r j) (fun _ => (1 : ℂ))) =
      T (R ((cauchyPowerSeries v c r j) (fun _ => (1 : ℂ)))) := by
    rw [cauchy_map A F c r hr j hF, cauchy_congr _ _ c r hr.le he j]
    exact (cauchy_map (T.comp R) v c r hr j hv').symm
  apply (ae_restrict_iff_subtype hc.measurableSet).mpr
  have hrep := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (μ := μK)
    ((cauchyPowerSeries F c r j) (fun _ => (1 : ℂ)))
  rw [hcoeff] at hrep
  have hrep' := hrep.symm.trans (hT (R ((cauchyPowerSeries v c r j) (fun _ => (1 : ℂ)))))
  filter_upwards [hrep'] with x hx
  have hxcoeff : ((cauchyPowerSeries F c r j) (fun _ => (1 : ℂ))) x =
      (cauchyPowerSeries (fun z => f z x) c r j) (fun _ => (1 : ℂ)) := by
    rw [show ((cauchyPowerSeries F c r j) (fun _ => (1 : ℂ))) x =
      (ContinuousMap.evalCLM ℂ x) ((cauchyPowerSeries F c r j) (fun _ => (1 : ℂ))) by rfl,
      cauchy_map (ContinuousMap.evalCLM ℂ x) F c r hr j hF]
    apply cauchy_congr _ _ c r hr.le _ j
    intro z hz
    have hzO := hs (Metric.sphere_subset_closedBall hz)
    simp only [F, compactFamily, dif_pos hzO, ContinuousMap.evalCLM_apply]
    rfl
  exact hxcoeff.symm.trans hx

theorem coefficient_ae_eq {n : ℕ} (B : LocalBall n)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] BallL2 B) (O : Set ℂ) (v : ℂ → H)
    (hv : ContinuousOn v O) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier ∧
      (f z =ᵐ[volume.restrict B.carrier] (fun x => R (v z) x)))
    (hjets : Raw.JetContinuousOn B f O)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hclosed : Metric.closedBall c ρ ⊆ O)
    (j : ℕ) :
    (fun x => (cauchyPowerSeries (fun z => f z x) c ρ j) (fun _ => (1 : ℂ)))
      =ᵐ[volume.restrict B.carrier]
        (fun x => R ((cauchyPowerSeries v c ρ j) (fun _ => (1 : ℂ))) x) := by
  letI : LocallyCompactSpace B.carrier :=
    (Metric.isOpen_ball : IsOpen B.carrier).locallyCompactSpace
  have hσ : IsSigmaCompact B.carrier :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K, hKc, hKu⟩ := hσ
  have hKB : ∀ i, K i ⊆ B.carrier := by
    intro i
    rw [← hKu]
    exact Set.subset_iUnion K i
  let g : Space n → ℂ := fun x =>
    (cauchyPowerSeries (fun z => f z x) c ρ j) (fun _ => (1 : ℂ))
  let h : Space n → ℂ := fun x =>
    R ((cauchyPowerSeries v c ρ j) (fun _ => (1 : ℂ))) x
  change g =ᵐ[volume.restrict B.carrier] h
  rw [← hKu]
  apply (ae_eq_restrict_iUnion_iff K g h).mpr
  intro i
  have hh := coefficient_on_compact B R O v hv f hf hjets c ρ hρ hclosed j
    (K i) (hKc i) (hKB i)
  rw [Measure.restrict_restrict_of_subset (hKB i)] at hh
  exact hh

end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.ContourLift

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.ContourLift

open MeasureTheory KPContLocalNorm Filter Topology
open scoped NNReal

private theorem jets_continuous {n m : ℕ} (B : LocalBall n)
    (K : Set (Space n)) (hcompact : IsCompact K) (hK : K ⊆ B.carrier)
    (O : Set ℂ) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier)
    (hjets : Raw.JetContinuousOn B f O) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
    Continuous (fun z : O => compactJet (m := m) B K hK (f z) (hf z z.property)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  apply Metric.continuous_iff.mpr
  intro z₀ ε hε
  obtain ⟨δ, hδ, hbound⟩ := hjets z₀ z₀.property K hcompact hK m ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  rw [dist_eq_norm]
  apply (pi_norm_lt_iff hε).mpr
  intro α
  apply (ContinuousMap.norm_lt_iff _ hε).mpr
  intro x
  change ‖coordinateDerivative α (f z) x - coordinateDerivative α (f z₀) x‖ < ε
  have he := finite_coordinate_derivative_sub B (hf z z.property)
    (hf z₀ z₀.property) α.directions (hK x.property)
  change coordinateDerivative α (fun y => f z y - f z₀ y) x =
    coordinateDerivative α (f z) x - coordinateDerivative α (f z₀) x at he
  rw [← he]
  exact hbound z z.property hz α x

theorem spatial_jet_continuousOn {n : ℕ} (B : LocalBall n)
    (O : Set ℂ) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier)
    (hjets : Raw.JetContinuousOn B f O)
    (m : ℕ) (α : MultiIndex n m) (x : Space n) (hx : x ∈ B.carrier) :
    ContinuousOn (fun z => coordinateDerivative α (f z) x) O := by
  apply Metric.continuousOn_iff.mpr
  intro z₀ hz₀ ε hε
  obtain ⟨δ, hδ, hb⟩ := hjets z₀ hz₀ {x} (isCompact_singleton)
    (Set.singleton_subset_iff.mpr hx) m ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz hdist
  rw [dist_eq_norm]
  have he := finite_coordinate_derivative_sub B (hf z hz) (hf z₀ hz₀)
    α.directions hx
  change coordinateDerivative α (fun y => f z y - f z₀ y) x =
    coordinateDerivative α (f z) x - coordinateDerivative α (f z₀) x at he
  rw [← he]
  exact hb z hz hdist α ⟨x, Set.mem_singleton x⟩

theorem jetContinuousOn_continuous_mul {n : ℕ} (B : LocalBall n)
    (O : Set ℂ) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier)
    (hjets : Raw.JetContinuousOn B f O)
    (q : ℂ → ℂ) (hq : ContinuousOn q O) :
    Raw.JetContinuousOn B (fun z y => q z * f z y) O := by
  intro z₀ hz₀ K hcompact hK m ε hε
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  have hcont := (continuousOn_iff_continuous_restrict.mp hq).smul
    (jets_continuous (m := m) B K hcompact hK O f hf hjets)
  obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp hcont (⟨z₀, hz₀⟩ : O) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz hdist α x
  have hb' := hb (⟨z, hz⟩ : O) hdist
  rw [dist_eq_norm] at hb'
  have hpi := (pi_norm_lt_iff hε).mp hb' α
  have hpt : ‖q z * coordinateDerivative α (f z) x -
      q z₀ * coordinateDerivative α (f z₀) x‖ < ε :=
    (ContinuousMap.norm_lt_iff _ hε).mp hpi x
  have hfs : ∀ t ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => q t * f t y) B.carrier := by
    intro t ht
    simpa only [smul_eq_mul] using (hf t ht).const_smul (q t)
  change ‖coordinateDerivativeList α.directions (fun y => q z * f z y - q z₀ * f z₀ y) x‖ < ε
  rw [finite_coordinate_derivative_sub B (hfs z hz) (hfs z₀ hz₀) α.directions (hK x.property)]
  simpa only [coordinateDerivative, finite_coordinate_derivative_const_mul] using hpt

theorem spatial_jets_differentiableOn {n : ℕ} (B : LocalBall n)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] BallL2 B)
    (O : Set ℂ) (v : ℂ → H) (hv : DifferentiableOn ℂ v O)
    (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier ∧
      (f z =ᵐ[volume.restrict B.carrier] (fun x => R (v z) x)))
    (hjets : Raw.JetContinuousOn B f O)
    (m : ℕ) (α : MultiIndex n m) (x : Space n) (hx : x ∈ B.carrier) :
    DifferentiableOn ℂ (fun z => coordinateDerivative α (f z) x) (interior O) := by
  intro c hc
  obtain ⟨s, hs, hsO⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  let ρ := s / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hclosed : Metric.closedBall c ρ ⊆ O := fun z hz =>
    interior_subset (hsO (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith) hz))
  have hball : Metric.ball c ρ ⊆ interior O := fun z hz =>
    hsO (Metric.ball_subset_ball (by dsimp [ρ]; linarith) hz)
  let g : ℂ → ℂ := fun z => coordinateDerivative α (f z) x
  let G : ℂ → ℂ := fun w => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z in C(c, ρ), (z - w)⁻¹ • g z
  have hG : DifferentiableOn ℂ G (Metric.ball c ρ) := by
    have hi : CircleIntegrable g c ρ :=
      ((spatial_jet_continuousOn B O f (fun z hz => (hf z hz).1) hjets m α x hx).mono
        (fun z hz => hclosed (Metric.sphere_subset_closedBall hz))).circleIntegrable hρ.le
    let r : ℝ≥0 := ⟨ρ, hρ.le⟩
    have hh := (hasFPowerSeriesOn_cauchy_integral (R := r) hi hρ).analyticOnNhd
    change AnalyticOnNhd ℂ G (Metric.eball c (r : ENNReal)) at hh
    rw [Metric.eball_coe] at hh
    exact hh.differentiableOn
  have heq : Set.EqOn g G (Metric.ball c ρ) := by
    intro w hw
    let d := ρ - ‖w - c‖
    have hd : 0 < d := by dsimp [d]; exact sub_pos.mpr (mem_ball_iff_norm.mp hw)
    let a : ℂ → ℂ := fun z => (z - c) * star (z - w) *
      ((max (Complex.normSq (z - w)) (d ^ 2))⁻¹ : ℝ)
    have ha : Continuous a := by
      have hm : Continuous (fun z : ℂ => max (Complex.normSq (z - w)) (d ^ 2)) := by fun_prop
      have hn : ∀ z : ℂ, max (Complex.normSq (z - w)) (d ^ 2) ≠ 0 := by
        intro z
        exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hd) (le_max_right _ _))
      dsimp [a]
      exact ((continuous_id.sub continuous_const).mul
        (continuous_star.comp (continuous_id.sub continuous_const))).mul
        (Complex.continuous_ofReal.comp (hm.inv₀ hn))
    have haeq : ∀ z ∈ Metric.sphere c ρ, a z = (z - c) * (z - w)⁻¹ := by
      intro z hz
      have hzρ : ‖z - c‖ = ρ := mem_sphere_iff_norm.mp hz
      have ht : d ≤ ‖z - w‖ := by
        have ht := norm_add_le (z - w) (w - c)
        rw [sub_add_sub_cancel] at ht
        dsimp [d]
        linarith
      have ht' : d ^ 2 ≤ Complex.normSq (z - w) := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (z - w)]
      dsimp [a]
      rw [max_eq_left ht', Complex.inv_def]
      simp only [Complex.star_def, Complex.ofReal_inv]
      ring
    have hkernel : ∀ z ∈ Metric.sphere c ρ, (z - c)⁻¹ * a z = (z - w)⁻¹ := by
      intro z hz
      have hzc : z - c ≠ 0 := by
        intro he
        have hzρ := mem_sphere_iff_norm.mp hz
        rw [he, norm_zero] at hzρ
        linarith
      rw [haeq z hz, ← mul_assoc, inv_mul_cancel₀ hzc, one_mul]
    let F : ℂ → Space n → ℂ := fun z y => a z * f z y
    let V : ℂ → H := fun z => a z • v z
    have hF : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (F z) B.carrier :=
      fun z hz => contDiffOn_const.mul (hf z hz).1
    have hFj : Raw.JetContinuousOn B F O :=
      jetContinuousOn_continuous_mul B O f (fun z hz => (hf z hz).1) hjets a ha.continuousOn
    have hFa : ∀ z ∈ O, F z =ᵐ[volume.restrict B.carrier] (fun y => R (V z) y) := by
      intro z hz
      dsimp [V]
      rw [map_smul]
      filter_upwards [(hf z hz).2, Lp.coeFn_smul (a z) (R (v z))] with y hy hy'
      dsimp [F]
      rw [hy]
      exact hy'.symm
    have hcoeff : (cauchyPowerSeries V c ρ 0) (fun _ => (1 : ℂ)) = v w := by
      rw [cauchyPowerSeries_apply]
      simp only [pow_zero, one_smul]
      have hci : (∮ z in C(c, ρ), (z - c)⁻¹ • V z) =
          ∮ z in C(c, ρ), (z - w)⁻¹ • v z := by
        apply circleIntegral.integral_congr hρ.le
        intro z hz
        dsimp [V]
        rw [smul_smul, hkernel z hz]
      rw [hci]
      exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty hw (hv.continuousOn.mono hclosed)
        (fun z hz => (hv z (hclosed (Metric.ball_subset_closedBall hz.1))).differentiableAt
          (Filter.mem_of_superset (isOpen_interior.mem_nhds (hball hz.1)) interior_subset))
    let A : Space n → ℂ := fun y => (cauchyPowerSeries (fun z => F z y) c ρ 0)
      (fun _ => (1 : ℂ))
    have hAs := coefficient_smooth_and_derivatives B O F hF hFj c ρ hρ hclosed 0
    have hAe : A =ᵐ[volume.restrict B.carrier] f w := by
      have h := coefficient_ae_eq B R O V (ha.continuousOn.smul hv.continuousOn) F
        (fun z hz => ⟨hF z hz, hFa z hz⟩) hFj c ρ hρ hclosed 0
      rw [hcoeff] at h
      exact h.trans ((hf w (hclosed (Metric.ball_subset_closedBall hw))).2.symm)
    have hAf : Set.EqOn A (f w) B.carrier := Measure.eqOn_open_of_ae_eq hAe
      Metric.isOpen_ball hAs.1.continuousOn (hf w (hclosed (Metric.ball_subset_closedBall hw))).1.continuousOn
    have hder : coordinateDerivative α A x = coordinateDerivative α (f w) x := by
      exact (KPLocalCubeSobolevJets.coordinateDerivativeList_eventuallyEq α.directions
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) hAf)).eq_of_nhds
    change coordinateDerivative α (f w) x = G w
    rw [← hder, hAs.2 m α hx]
    dsimp [G, g]
    rw [cauchyPowerSeries_apply]
    simp only [pow_zero, one_smul]
    congr 1
    apply circleIntegral.integral_congr hρ.le
    intro z hz
    change (z - c)⁻¹ • coordinateDerivativeList α.directions (fun y => a z * f z y) x = _
    rw [finite_coordinate_derivative_const_mul]
    simp only [smul_eq_mul, ← mul_assoc, hkernel z hz, coordinateDerivative]
  have hnear : g =ᶠ[nhds c] G := Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds c hρ) heq
  exact (hG c (Metric.mem_ball_self hρ)).differentiableAt (Metric.ball_mem_nhds c hρ)
    |>.congr_of_eventuallyEq hnear |>.differentiableWithinAt

end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.ContourLift

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly

open MeasureTheory KPContLocalNorm

def spatialCauchyCoefficient {n : ℕ} (f : ℂ → Space n → ℂ)
    (c : ℂ) (r : ℝ) (j : ℕ) (x : Space n) : ℂ :=
  (cauchyPowerSeries (fun z => f z x) c r j) (fun _ => (1 : ℂ))

theorem eqOn_of_ae_eq_of_contDiffOn {n : ℕ} {B : LocalBall n} {g h : Space n → ℂ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g B.carrier) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h B.carrier)
    (hgh : g =ᵐ[volume.restrict B.carrier] h) : Set.EqOn g h B.carrier :=
  MeasureTheory.Measure.eqOn_of_ae_eq hgh hg.continuousOn hh.continuousOn (by
    rw [LocalBall.carrier, Metric.isOpen_ball.interior_eq]
    exact subset_closure)

theorem smooth_cauchy_coefficient_unique {n : ℕ} (B : LocalBall n)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : H →L[ℂ] BallL2 B) (v : ℂ → H) (z₀ : ℂ) (ρ : ℝ) (j : ℕ)
    (c : Space n → ℂ) (hc : ContDiffOn ℝ (⊤ : ℕ∞) c B.carrier)
    (hcae : c =ᵐ[volume.restrict B.carrier]
      (fun x => R ((cauchyPowerSeries v z₀ ρ j) (fun _ => (1 : ℂ))) x))
    (g : Space n → ℂ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g B.carrier)
    (hgae : g =ᵐ[volume.restrict B.carrier]
      (fun x => R ((cauchyPowerSeries v z₀ ρ j) (fun _ => (1 : ℂ))) x)) :
    Set.EqOn g c B.carrier :=
  eqOn_of_ae_eq_of_contDiffOn hg hc (hgae.trans hcae.symm)

theorem cauchy_coefficients_of_jet_continuity {n : ℕ} (B : LocalBall n)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] BallL2 B)
    (O : Set ℂ) (v : ℂ → H) (hv : DifferentiableOn ℂ v O)
    (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier ∧
      (f z =ᵐ[volume.restrict B.carrier] (fun x => R (v z) x)))
    (hjets : Raw.JetContinuousOn B f O)
    (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hclosed : Metric.closedBall z₀ ρ ⊆ O) :
    ∃ coeff : ℕ → Space n → ℂ,
      (∀ j : ℕ,
        (coeff j =ᵐ[volume.restrict B.carrier]
          (fun x => R ((cauchyPowerSeries v z₀ ρ j) (fun _ => (1 : ℂ))) x)) ∧
        (∀ g : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g B.carrier →
          (g =ᵐ[volume.restrict B.carrier]
            (fun x => R ((cauchyPowerSeries v z₀ ρ j) (fun _ => (1 : ℂ))) x)) →
          Set.EqOn g (coeff j) B.carrier)) ∧
      Raw.SmoothPowerSeriesOn B z₀ ρ coeff f := by
  let coeff : ℕ → Space n → ℂ := spatialCauchyCoefficient f z₀ ρ
  have hsmooth : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (coeff j) B.carrier := by
    intro j
    exact (ContourLift.coefficient_smooth_and_derivatives B O f
      (fun z hz => (hf z hz).1) hjets z₀ ρ hρ hclosed j).1
  have hae : ∀ j, coeff j =ᵐ[volume.restrict B.carrier]
      (fun x => R ((cauchyPowerSeries v z₀ ρ j) (fun _ => (1 : ℂ))) x) := by
    intro j
    exact ContourLift.coefficient_ae_eq B R O v hv.continuousOn f hf hjets
      z₀ ρ hρ hclosed j
  refine ⟨coeff, ?_, ?_⟩
  · intro j
    refine ⟨hae j, ?_⟩
    intro g hg hgae
    exact smooth_cauchy_coefficient_unique B R v z₀ ρ j (coeff j)
      (hsmooth j) (hae j) g hg hgae
  · refine ⟨hsmooth, fun z hz => (hf z (hclosed
      (Metric.ball_subset_closedBall hz))).1, ?_⟩
    intro K hK hKB m r hr hrρ ε hε
    have hhol : ∀ (m : ℕ) (α : MultiIndex n m) (x : Space n), x ∈ B.carrier →
        DifferentiableOn ℂ (fun z => coordinateDerivative α (f z) x)
          (Metric.ball z₀ ρ) := by
      intro m α x hx
      exact (ContourLift.spatial_jets_differentiableOn B R O v hv f hf hjets
        m α x hx).mono (interior_maximal
          (Metric.ball_subset_closedBall.trans hclosed) Metric.isOpen_ball)
    obtain ⟨N, hN⟩ := ContourLift.scalar_jet_cauchy_uniform B O f
      (fun z hz => (hf z hz).1) hjets z₀ ρ hρ hclosed hhol
      K hK hKB m r hr hrρ ε hε
    refine ⟨N, ?_⟩
    intro M hM z hz α x
    have hzO : z ∈ O := hclosed ((Metric.closedBall_subset_closedBall hrρ.le) hz)
    rw [coordinate_derivative_taylor_remainder B coeff hsmooth (f z)
      (hf z hzO).1 (z - z₀) M α (hKB x.property)]
    have hderiv : ∀ j, coordinateDerivative α (coeff j) x =
        (cauchyPowerSeries (fun w => coordinateDerivative α (f w) x) z₀ ρ j)
          (fun _ => (1 : ℂ)) := by
      intro j
      exact (ContourLift.coefficient_smooth_and_derivatives B O f
        (fun w hw => (hf w hw).1) hjets z₀ ρ hρ hclosed j).2 m α (hKB x.property)
    simp only [hderiv]
    exact hN M hM z hz α x

end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.ChartJetHolomorphy
section








noncomputable section
open scoped Classical NumberField ContDiff
open Topology

namespace DedekindZetaZeroFree.KPContActualCutoffChartJetHolomorphy

open KPContLocalNorm

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

abbrev dimension := KPContCotangentActualOverlap.d F * 3

abbrev Chart (i : Fin (H.atlas (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)).componentCount) :=
  KPContCotangentActualOverlap.LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)
    (R := R) (P := P) (H := H) i

def coordinates (x : Space (dimension F)) : KPContCotangentActualOverlap.M F :=
  WithLp.toLp 2 (fun ik => x (finProdFinEquiv ik))

variable {i : Fin (H.atlas (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)).componentCount}

def chartDomain (q : Chart F ζ hζ C R P H U i) : Set (Space (dimension F)) :=
  coordinates F ⁻¹' q.omega

def framePullback (q : Chart F ζ hζ C R P H U i)
    (w : KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U) :
    Space (dimension F) → ℂ :=
  fun x => q.coefficient w.val (coordinates F x)

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
  KPCutoffSource.SmoothCuspCutoff T)

def pullback
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ)
    (q : Chart F ζ hζ C R P H U i) (commutator : Bool) :
    ℂ → Space (dimension F) → ℂ :=
  fun s => framePullback F ζ hζ C R P H U q
    (if commutator then D.commutator s else D.cutoff s)

theorem coordinates_contDiff : ContDiff ℝ (⊤ : ℕ∞) (coordinates F) := by
  unfold coordinates
  have hh : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Space (dimension F) => fun ik : Fin (KPContCotangentActualOverlap.d F) × Fin 3 =>
        x (finProdFinEquiv ik)) := by
    apply contDiff_pi.mpr
    intro ik
    exact (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv ik)).contDiff
  exact PiLp.contDiff_toLp.comp hh

theorem chartDomain_isOpen (q : Chart F ζ hζ C R P H U i) :
    IsOpen (chartDomain F ζ hζ C R P H U q) :=
  q.isOpen_omega.preimage (coordinates_contDiff F).continuous

theorem framePullback_smooth (q : Chart F ζ hζ C R P H U i)
    (w : KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (framePullback F ζ hζ C R P H U q w)
      (chartDomain F ζ hζ C R P H U q) := by
  have hA : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Space (dimension F) => KPContCotangentActualOverlap.labeledA q.places (coordinates F x)) := by
    apply contDiff_pi.mpr
    intro k
    exact ((contDiff_apply ℝ (fun _ => (ℂ × ℝ)) (q.places.symm k)).comp
      (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).contDiff).comp
        (coordinates_contDiff F)
  have hact : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : KPCuspGenuineMonodromy.SymmetricSpace F => q.kind.representative • x) := by
    obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective q.kind.representative
    rw [← hG]
    have he : (fun x : KPCuspGenuineMonodromy.SymmetricSpace F =>
        (Matrix.ProjGenLinGroup.mk G : KPCuspArithmetic.PGL2 F) • x) = KPCuspSiegel.glAction F G := by
      funext x; exact KPCuspSiegel.action_mk F G x
    rw [he]
    exact (KPArch.productAction_contDiff (KPCuspLogShape.dimension F)
      (fun k => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F k).embedding G)).of_le le_top
  have hphase : IsLocallyConstant
      (fun x : chartDomain F ζ hζ C R P H U q =>
        (KPCuspGenuineMonodromy.chi F ζ hζ (q.splitting (coordinates F x.val)) : ℂ)) := by
    exact (q.splitting_locallyConstant.comp_continuous
      (((coordinates_contDiff F).continuous.comp continuous_subtype_val).subtype_mk
        (fun x => x.property))).comp (fun ε => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ))
  have hphaseSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (KPCuspGenuineMonodromy.chi F ζ hζ (q.splitting (coordinates F x)) : ℂ))
      (chartDomain F ζ hζ C R P H U q) := by
    intro x hx
    apply contDiffWithinAt_const.congr_of_eventuallyEq _ rfl
    rw [nhdsWithin_eq_map_subtype_coe hx]
    exact hphase.eventually_eq ⟨x, hx⟩
  exact hphaseSmooth.mul (((w.property i).comp (hact.comp hA)).contDiffOn)

theorem framePullback_scalar
    (q : Chart F ζ hζ C R P H U i)
    (w : KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U) (x : Space (dimension F)) :
    framePullback F ζ hζ C R P H U q w x =
      (KPCuspGenuineMonodromy.chi F ζ hζ (q.splitting (coordinates F x)) : ℂ) *
        KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U w
          (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
            (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U))
            (q.kind.representative • KPContCotangentActualOverlap.labeledA q.places (coordinates F x),
              (H.atlas (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)).representative i)) := by
  have hw : w.val = KPContSectorScalarLineAlgebra.S F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H
      ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
        (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H).symm w).val := by
    rw [← KPContSectorSmoothFramesSupport.smoothS_apply, LinearEquiv.apply_symm_apply]
  unfold framePullback KPContCotangentActualOverlap.LiftedChart.coefficient
  rw [hw, KPContSectorScalarLineAlgebra.S_apply]
  rfl

theorem pullback_formula
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ)
    (q : Chart F ζ hζ C R P H U i) (b : Bool) (s : ℂ) (hs : s ∈ Ω)
    (x : Space (dimension F)) :
    pullback F ζ hζ C R P H U ι buffer Ω f χ D q b s x =
      (KPCuspGenuineMonodromy.chi F ζ hζ (q.splitting (coordinates F x)) : ℂ) *
        (if b then KPContActualCutoffSmoothDescent.commutatorScalar F ζ hζ C R P H U ι buffer χ f s
          else KPContActualCutoffSmoothDescent.cutoffScalar F ζ hζ C R P H U ι buffer χ f s)
          (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
            (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U))
            (q.kind.representative • KPContCotangentActualOverlap.labeledA q.places (coordinates F x),
              (H.atlas (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)).representative i)) := by
  cases b <;> simp only [pullback, Bool.false_eq_true, ↓reduceIte,
    framePullback_scalar, D.cutoff_formula s hs, D.commutator_formula s hs]

theorem pullback_smooth
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ)
    (q : Chart F ζ hζ C R P H U i) (b : Bool) (s : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pullback F ζ hζ C R P H U ι buffer Ω f χ D q b s)
      (chartDomain F ζ hζ C R P H U q) :=
  framePullback_smooth F ζ hζ C R P H U q _

theorem parameter_derivatives_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {j : ℂ → E} (hj : DifferentiableOn ℂ j Ω) (k : ℕ)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Q, ‖iteratedDeriv k j s‖ ≤ M := by
  have hc : ContDiffOn ℂ (k : ℕ) j Ω := hj.contDiffOn hΩ
  have hcont : ContinuousOn (iteratedDeriv k j) Ω := by
    apply (hc.continuousOn_iteratedDerivWithin (le_refl _) hΩ.uniqueDiffOn).congr
    intro s hs
    exact (iteratedDerivWithin_eq_iteratedDeriv hΩ.uniqueDiffOn
      (hc.contDiffAt (hΩ.mem_nhds hs)) hs).symm
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (hcont.mono hQΩ)
  exact ⟨max M 0, le_max_right _ _, fun s hs => (hM s hs).trans (le_max_left _ _)⟩

 theorem coordinateDerivativeList_contDiffOn {n : ℕ} {U : Set (Space n)}
    (hU : IsOpen U) (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (l : List (Fin n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) U := by
  induction l with
  | nil => exact hu
  | cons i is ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

 def chartJet {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (L : Set (Space n)) (hLU : L ⊆ U) (m : ℕ) (g : Space n → ℂ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) : CompactJets L m :=
  fun α => ⟨fun x => coordinateDerivative α g x,
    ((coordinateDerivativeList_contDiffOn hU g hg α.directions).continuousOn.mono hLU).restrict⟩

private theorem coordinateDerivativeList_const_mul_on {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (c : ℂ)
    (l : List (Fin n)) : Set.EqOn (coordinateDerivativeList l (fun x => c * u x))
      (fun x => c * coordinateDerivativeList l u x) U := by
  induction l with
  | nil => intro x hx; rfl
  | cons i l ih =>
    intro x hx
    have hd : DifferentiableAt ℝ (coordinateDerivativeList l u) x :=
      ((coordinateDerivativeList_contDiffOn hU u hu l).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (coordinateDerivativeList l (fun x => c * u x)) x _ = _
    have he : coordinateDerivativeList l (fun x => c * u x) =ᶠ[𝓝 x]
        (fun x => c * coordinateDerivativeList l u x) :=
      (hU.eventually_mem hx).mono (fun y hy => ih hy)
    rw [he.fderiv_eq]
    simpa only [coordinateDerivativeList, ContinuousLinearMap.smul_apply, smul_eq_mul]
      using congrArg (fun L : Space n →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
        (fderiv_const_mul hd c)

private theorem coordinateDerivativeList_add_on {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (u v : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (l : List (Fin n)) :
    Set.EqOn (coordinateDerivativeList l (fun x => u x + v x))
      (fun x => coordinateDerivativeList l u x + coordinateDerivativeList l v x) U := by
  induction l with
  | nil => intro x hx; rfl
  | cons i l ih =>
    intro x hx
    have hu' : DifferentiableAt ℝ (coordinateDerivativeList l u) x :=
      ((coordinateDerivativeList_contDiffOn hU u hu l).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hv' : DifferentiableAt ℝ (coordinateDerivativeList l v) x :=
      ((coordinateDerivativeList_contDiffOn hU v hv l).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have he : coordinateDerivativeList l (fun x => u x + v x) =ᶠ[𝓝 x]
        (fun x => coordinateDerivativeList l u x + coordinateDerivativeList l v x) :=
      (hU.eventually_mem hx).mono (fun y hy => ih hy)
    change fderiv ℝ (coordinateDerivativeList l (fun x => u x + v x)) x _ = _
    rw [he.fderiv_eq]
    simpa only [coordinateDerivativeList, ContinuousLinearMap.add_apply, Pi.add_def]
      using congrArg (fun L : Space n →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
        (fderiv_add hu' hv')

private theorem coordinateDerivativeList_sum_on {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {J : Type*} (I : Finset J) (u : J → Space n → ℂ)
    (hu : ∀ j ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (u j) U) (l : List (Fin n)) :
    Set.EqOn (coordinateDerivativeList l (fun x => ∑ j ∈ I, u j x))
      (fun x => ∑ j ∈ I, coordinateDerivativeList l (u j) x) U := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : coordinateDerivativeList l (fun _ : Space n => (0 : ℂ)) = (fun _ => 0) := by
      induction l with
      | nil => rfl
      | cons i l ih => simp [coordinateDerivativeList, ih]
    intro x hx
    exact congrFun hz x
  | @insert j I hj ih =>
    have huj := hu j (Finset.mem_insert_self j I)
    have huI : ∀ k ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (u k) U :=
      fun k hk => hu k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hj]
    intro x hx
    rw [coordinateDerivativeList_add_on hU (u j) (fun x => ∑ k ∈ I, u k x) huj (ContDiffOn.sum huI) l hx]
    exact congrArg (fun a => coordinateDerivativeList l (u j) x + a) (ih huI hx)

theorem finite_separated_compactJets {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {O : Set ℂ} {J : Type*} (I : Finset J) (a : J → ℂ → ℂ)
    (ha : ∀ j ∈ I, DifferentiableOn ℂ (a j) O)
    (ψ : J → Space n → ℂ) (hψ : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (ψ j) U)
    (L : Set (Space n)) (hL : IsCompact L) (hLU : L ⊆ U) (m : ℕ) :
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
    ∃ jet : ℂ → CompactJets L m,
      DifferentiableOn ℂ jet O ∧
      ∀ s ∈ O, ∀ α, ∀ x : L,
        jet s α x = coordinateDerivative α (fun y => ∑ j ∈ I, a j s * ψ j y) x := by
  classical
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let v : J → CompactJets L m := fun j => chartJet hU L hLU m (ψ j) (hψ j)
  let jet : ℂ → CompactJets L m := fun s => ∑ j ∈ I, a j s • v j
  refine ⟨jet, ?_, ?_⟩
  · exact DifferentiableOn.fun_sum (fun j hj => (ha j hj).smul_const (v j))
  · intro s hs α x
    have hsum := coordinateDerivativeList_sum_on hU I (fun j y => a j s * ψ j y)
      (fun j hj => contDiffOn_const.mul (hψ j)) α.directions (hLU x.property)
    have hsmul : ∀ j ∈ I, coordinateDerivativeList α.directions
        (fun y => a j s * ψ j y) x = a j s * coordinateDerivativeList α.directions (ψ j) x :=
      fun j hj => coordinateDerivativeList_const_mul_on hU (ψ j) (hψ j) (a j s) α.directions (hLU x.property)
    dsimp [jet]
    simp only [Finset.sum_apply, Pi.smul_apply, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    change (∑ j ∈ I, a j s * coordinateDerivativeList α.directions (ψ j) x) = _
    exact (hsum.trans (Finset.sum_congr rfl hsmul)).symm

def ChartPowerSeriesOn (n : ℕ) (U : Set (Space n)) (O : Set ℂ)
    (g : ℂ → Space n → ℂ) : Prop :=
  ∀ z₀ ∈ O, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball z₀ ρ ⊆ O ∧
    ∃ coeff : ℕ → Space n → ℂ,
      (∀ q, ContDiffOn ℝ (⊤ : ℕ∞) (coeff q) U) ∧
      (∀ z ∈ Metric.ball z₀ ρ, ContDiffOn ℝ (⊤ : ℕ∞) (g z) U) ∧
      ∀ (L : Set (Space n)), IsCompact L → L ⊆ U → ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r → r < ρ →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall z₀ r,
          ∀ α : MultiIndex n m, ∀ x : L,
            ‖(∑ q ∈ Finset.range M, (z - z₀) ^ q * coordinateDerivative α (coeff q) x) -
              coordinateDerivative α (g z) x‖ < ε

private theorem polynomial_limit_holomorphic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (z₀ : ℂ) (r : ℝ)
    (a : ℕ → E) (f : ℂ → E)
    (hc : ∀ ε > 0, ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall z₀ r,
      ‖(∑ q ∈ Finset.range M, (z - z₀) ^ q • a q) - f z‖ < ε) :
    DifferentiableOn ℂ f (Metric.ball z₀ r) := by
  have ht : TendstoUniformlyOn
      (fun M z => ∑ q ∈ Finset.range M, (z - z₀) ^ q • a q) f
      Filter.atTop (Metric.ball z₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact Filter.eventually_atTop.mpr ⟨N, fun M hM z hz => by
      rw [dist_eq_norm, norm_sub_rev]
      exact hN M hM z (Metric.ball_subset_closedBall hz)⟩
  apply ht.tendstoLocallyUniformlyOn.differentiableOn _ Metric.isOpen_ball
  apply Filter.Eventually.of_forall
  intro M
  exact DifferentiableOn.fun_sum (fun q _ =>
    ((differentiableOn_id.sub_const z₀).pow q).smul_const (a q))

theorem chartPowerSeries_compactJets {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {O : Set ℂ} (hO : IsOpen O) {g : ℂ → Space n → ℂ}
    (hps : ChartPowerSeriesOn n U O g) :
    ∀ (L : Set (Space n)) (hL : IsCompact L), L ⊆ U → ∀ m : ℕ,
      letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
      ∃ j : ℂ → CompactJets L m, DifferentiableOn ℂ j O ∧
        ∀ z ∈ O, ∀ α, ∀ x : L, j z α x = coordinateDerivative α (g z) x := by
  intro L hL hLU m
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hsmooth : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (g z) U := by
    intro z hz
    obtain ⟨ρ, hρ, _, _, _, hg, _⟩ := hps z hz
    exact hg z (Metric.mem_ball_self hρ)
  let j : ℂ → CompactJets L m := fun z =>
    if hz : z ∈ O then chartJet hU L hLU m (g z) (hsmooth z hz) else 0
  have hj : ∀ z ∈ O, ∀ α, ∀ x : L, j z α x = coordinateDerivative α (g z) x := by
    intro z hz α x
    dsimp [j]
    rw [dif_pos hz]
    rfl
  refine ⟨j, ?_, hj⟩
  intro z₀ hz₀
  obtain ⟨ρ, hρ, hball, coeff, hcoeff, hg, hconv⟩ := hps z₀ hz₀
  let aj : ℕ → CompactJets L m := fun q => chartJet hU L hLU m (coeff q) (hcoeff q)
  have hhalf : 0 < ρ / 2 := by positivity
  have hlim : ∀ ε > 0, ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall z₀ (ρ / 2),
      ‖(∑ q ∈ Finset.range M, (z - z₀) ^ q • aj q) - j z‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv L hL hLU m (ρ / 2) hhalf.le
      (by linarith) (ε / 2) (by positivity)
    refine ⟨N, fun M hM z hz => ?_⟩
    have hzρ : z ∈ Metric.ball z₀ ρ := Metric.closedBall_subset_ball (by linarith) hz
    have hzO : z ∈ O := hball hzρ
    apply lt_of_le_of_lt _ (show ε / 2 < ε by linarith)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro α
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    have hb := hN M hM z hz α x
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hj z hzO]
    change ‖(∑ q ∈ Finset.range M, (z - z₀) ^ q * coordinateDerivative α (coeff q) x) -
      coordinateDerivative α (g z) x‖ ≤ ε / 2
    exact hb.le
  exact ((polynomial_limit_holomorphic z₀ (ρ / 2) aj j hlim).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hhalf))).differentiableWithinAt

theorem chartSmoothHolomorphic_finset_sum {n : ℕ} (B : LocalBall n)
    {O : Set ℂ} {J : Type*} (I : Finset J) (g : J → ℂ → Space n → ℂ)
    (hg : ∀ j, KPCutoffSource.ChartSmoothHolomorphicOn B (g j) O) :
    KPCutoffSource.ChartSmoothHolomorphicOn B (fun s x => ∑ j ∈ I, g j s x) O := by
  classical
  refine ⟨fun s hs => ContDiffOn.sum (fun j hj => (hg j).1 s hs), ?_⟩
  intro K hK hKB m
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  choose jets hjets hspec using (fun j => (hg j).2 K hK hKB m)
  refine ⟨fun s => ∑ j ∈ I, jets j s, DifferentiableOn.fun_sum (fun j hj => hjets j), ?_⟩
  intro s hs α x
  simp only [Finset.sum_apply, ContinuousMap.sum_apply]
  change (∑ j ∈ I, jets j s α x) = _
  simp_rw [hspec _ s hs α x]
  exact (coordinateDerivativeList_sum_on Metric.isOpen_ball I (fun j => g j s)
    (fun j hj => (hg j).1 s hs) α.directions (hKB x.property)).symm

section BallwiseSeries
open KPContLocalHolomorphyUpgrade.CauchyAssembly

private theorem ballJet_continuous {n : ℕ} (A : LocalBall n)
    (Ω : Set ℂ) (h : ℂ → Space n → ℂ)
    (hh : KPCutoffSource.ChartSmoothHolomorphicOn A h Ω) : Raw.JetContinuousOn A h Ω := by
  intro z₀ hz₀ K hK hKA m ε hε
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j, hj, hspec⟩ := hh.2 K hK hKA m
  have hc := hj.continuousOn z₀ hz₀
  have he : ∀ᶠ z in nhdsWithin z₀ Ω, ‖j z - j z₀‖ < ε := by
    simpa only [dist_eq_norm] using hc.eventually (Metric.ball_mem_nhds (j z₀) hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨δ, hδ, ?_⟩
  intro z hz hdist α x
  have hb := hd ⟨hdist, hz⟩
  have hp := (ContinuousMap.norm_coe_le_norm ((j z - j z₀) α) x).trans
    (norm_le_pi_norm (j z - j z₀) α)
  change ‖j z α x - j z₀ α x‖ ≤ _ at hp
  rw [hspec z hz α x, hspec z₀ hz₀ α x] at hp
  rw [coordinateDerivative, finite_coordinate_derivative_sub A (hh.1 z hz) (hh.1 z₀ hz₀)
    α.directions (hKA x.property), ← coordinateDerivative, ← coordinateDerivative]
  exact hp.trans_lt hb

private theorem ballScalarJet_holomorphic {n : ℕ} (A : LocalBall n) (Ω : Set ℂ)
    (f : ℂ → Space n → ℂ) (hf : KPCutoffSource.ChartSmoothHolomorphicOn A f Ω)
    (m : ℕ) (α : MultiIndex n m) (x : Space n) (hx : x ∈ A.carrier) :
    DifferentiableOn ℂ (fun s => coordinateDerivative α (f s) x) Ω := by
  let K : Set (Space n) := {x}
  have hKA : K ⊆ A.carrier := Set.singleton_subset_iff.mpr hx
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_singleton : IsCompact K)
  obtain ⟨j, hj, hv⟩ := hf.2 K isCompact_singleton hKA m
  let L : CompactJets K m →L[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ (⟨x, rfl⟩ : K)).comp (ContinuousLinearMap.proj α)
  exact (L.differentiable.comp_differentiableOn hj).congr (fun s hs => (hv s hs α ⟨x, rfl⟩).symm)

private theorem closedContainedBall_at {n : ℕ} (hn : 0 < n) {U : Set (Space n)} (hU : IsOpen U)
    {x : Space n} (hx : x ∈ U) :
    ∃ B : LocalBall n, B.center = x ∧ Metric.closedBall B.center B.radius ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨⟨hn, x, r / 2, by positivity⟩, rfl, ?_⟩
  exact (Metric.closedBall_subset_ball (by linarith)).trans hrU

theorem chartPowerSeries_of_ballwise {n : ℕ} (hn : 0 < n) {U : Set (Space n)} (hU : IsOpen U)
    {O : Set ℂ} (hO : IsOpen O) (g : ℂ → Space n → ℂ)
    (hsmooth : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (g z) U)
    (hball : ∀ B : LocalBall n, Metric.closedBall B.center B.radius ⊆ U →
      KPCutoffSource.ChartSmoothHolomorphicOn B g O) :
    ChartPowerSeriesOn n U O g := by
  intro c hc
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hc)
  let ρ := r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hclosed : Metric.closedBall c ρ ⊆ O :=
    (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hrO
  let a : ℕ → Space n → ℂ := fun j x =>
    (cauchyPowerSeries (fun z => g z x) c ρ j) (fun _ => (1 : ℂ))
  have hcoef (B : LocalBall n) (hBU : Metric.closedBall B.center B.radius ⊆ U) (j : ℕ) :=
    ContourLift.coefficient_smooth_and_derivatives B O g (hball B hBU).1
      (ballJet_continuous B O g (hball B hBU)) c ρ hρ hclosed j
  refine ⟨ρ, hρ, Metric.ball_subset_closedBall.trans hclosed, a, ?_, ?_, ?_⟩
  · intro j x hx
    obtain ⟨B, hBx, hBU⟩ := closedContainedBall_at hn hU hx
    have hxB : x ∈ B.carrier := by rw [← hBx]; exact Metric.mem_ball_self B.radius_pos
    exact ((hcoef B hBU j).1.contDiffAt (Metric.isOpen_ball.mem_nhds hxB)).contDiffWithinAt
  · intro z hz
    exact hsmooth z (hclosed (Metric.ball_subset_closedBall hz))
  · intro L hL hLU m t ht htρ ε hε
    classical
    let Balls := {B : LocalBall n // Metric.closedBall B.center B.radius ⊆ U}
    have hcover : L ⊆ ⋃ B : Balls, Metric.ball B.val.center (B.val.radius / 2) := by
      intro x hx
      obtain ⟨B, hBx, hBU⟩ := closedContainedBall_at hn hU (hLU hx)
      apply Set.mem_iUnion.mpr
      refine ⟨⟨B, hBU⟩, ?_⟩
      rw [← hBx]
      exact Metric.mem_ball_self (half_pos B.radius_pos)
    obtain ⟨I, hI⟩ := hL.elim_finite_subcover
      (fun B : Balls => Metric.ball B.val.center (B.val.radius / 2))
      (fun _ => Metric.isOpen_ball) hcover
    have hlocal (B : Balls) : ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall c t,
        ∀ α : MultiIndex n m, ∀ x : ↥(L ∩ Metric.closedBall B.val.center (B.val.radius / 2)),
        ‖(∑ j ∈ Finset.range M, (z - c) ^ j * coordinateDerivative α (a j) x) -
          coordinateDerivative α (g z) x‖ < ε := by
      let K := L ∩ Metric.closedBall B.val.center (B.val.radius / 2)
      have hK : IsCompact K := hL.inter_right Metric.isClosed_closedBall
      have hKB : K ⊆ B.val.carrier := fun x hx =>
        Metric.closedBall_subset_ball (by linarith [B.val.radius_pos]) hx.2
      obtain ⟨N, hN⟩ := ContourLift.scalar_jet_cauchy_uniform B.val O g
        (hball B.val B.property).1 (ballJet_continuous B.val O g (hball B.val B.property))
        c ρ hρ hclosed (fun m α x hx =>
          (ballScalarJet_holomorphic B.val O g (hball B.val B.property) m α x hx).mono
            (Metric.ball_subset_closedBall.trans hclosed)) K hK hKB m t ht htρ ε hε
      refine ⟨N, ?_⟩
      intro M hM z hz α x
      have he : ∀ j, coordinateDerivative α (a j) x =
          (cauchyPowerSeries (fun w => coordinateDerivative α (g w) x) c ρ j) (fun _ => (1 : ℂ)) :=
        fun j => (hcoef B.val B.property j).2 m α (hKB x.property)
      simp_rw [he]
      exact hN M hM z hz α x
    choose N hN using hlocal
    refine ⟨I.sup N, ?_⟩
    intro M hM z hz α x
    obtain ⟨B, hBI, hxB⟩ := Set.mem_iUnion₂.mp (hI x.property)
    exact hN B M ((Finset.le_sup hBI).trans hM) z hz α
      ⟨x.val, x.property, Metric.ball_subset_closedBall hxB⟩

end BallwiseSeries

private theorem chartSmoothHolomorphicOn_congr {n : ℕ} (B : LocalBall n) {O : Set ℂ}
    {g g' : ℂ → Space n → ℂ} (h : ∀ s ∈ O, ∀ x, g s x = g' s x)
    (hg : KPCutoffSource.ChartSmoothHolomorphicOn B g' O) :
    KPCutoffSource.ChartSmoothHolomorphicOn B g O := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [funext (h s hs)]
    exact hg.1 s hs
  · intro K hK hKB m
    obtain ⟨j, hj, hspec⟩ := hg.2 K hK hKB m
    exact ⟨j, hj, fun s hs α x => by
      rw [funext (h s hs)]; exact hspec s hs α x⟩

theorem pullback_chartPowerSeries
    (hΩ : IsOpen Ω)
    (hΩspectral : Ω ⊆ KPContinuation.spectralDomain)
    (hf : DifferentiableOn ℂ f Ω)
    (hι : Function.Injective ι)
    (hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ)
    (q : Chart F ζ hζ C R P H U i) (b : Bool) :
    ChartPowerSeriesOn (dimension F) (chartDomain F ζ hζ C R P H U q) Ω
      (pullback F ζ hζ C R P H U ι buffer Ω f χ D q b) := by
  have hn : 0 < dimension F := by
    show 0 < KPContCotangentActualOverlap.d F * 3
    have hd : 0 < KPContCotangentActualOverlap.d F := by
      rw [KPContCotangentActualOverlap.d,
        (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1.symm]
      exact (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.2
    positivity
  apply chartPowerSeries_of_ballwise (n := dimension F) hn
    (chartDomain_isOpen F ζ hζ C R P H U q) hΩ
    (pullback F ζ hζ C R P H U ι buffer Ω f χ D q b)
  · intro z _
    exact pullback_smooth F ζ hζ C R P H U ι buffer Ω f χ D q b z
  · intro B hB
    let term : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
        ℂ → Space (dimension F) → ℂ := fun a s x =>
      (KPCuspGenuineMonodromy.chi F ζ hζ (q.splitting (coordinates F x)) : ℂ) *
        (KPContActualCutoffSmoothDescent.ends F ζ hζ C R P H U buffer a).indicator
          (fun y =>
            (if b then KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
                (χ a).toFun s
                (KPContActualCutoffSmoothDescent.height F ζ hζ C R P H U buffer a y)
              else (((χ a).toFun
                (KPContActualCutoffSmoothDescent.height F ζ hζ C R P H U buffer a y)) : ℂ)) *
            KPContActualCutoffSmoothDescent.incomingRealization F ζ hζ C R P H U ι buffer
              s (f s) y)
          (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
              (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U))
            (q.kind.representative • KPContCotangentActualOverlap.labeledA q.places
                (coordinates F x),
              (H.atlas (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)).representative i))
    have hg : ∀ a, KPCutoffSource.ChartSmoothHolomorphicOn B (term a) Ω := fun a =>
      KPContActualCutoffSmoothDescent.actual_incoming_cutoff_chart_jets
        F ζ hζ C R P H U ι buffer Ω hΩ hΩspectral f hf hι hStage χ a q b B hB
    refine chartSmoothHolomorphicOn_congr (B := B) (O := Ω)
      (g := pullback F ζ hζ C R P H U ι buffer Ω f χ D q b)
      (g' := fun s x => ∑ a, term a s x) (fun s hs x => ?_)
      (chartSmoothHolomorphic_finset_sum B Finset.univ term hg)
    rw [pullback_formula F ζ hζ C R P H U ι buffer Ω f χ D q b s hs x]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [KPContActualCutoffSmoothDescent.cutoffScalar, KPCutoffSource.cutoffSum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [term, Set.indicator_apply, Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      rw [KPContActualCutoffSmoothDescent.commutatorScalar, KPCutoffSource.commutatorSum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [term, Set.indicator_apply, Bool.false_eq_true, ↓reduceIte]

theorem compact_jets_holomorphic
    (hΩ : IsOpen Ω)
    (hΩspectral : Ω ⊆ KPContinuation.spectralDomain)
    (hf : DifferentiableOn ℂ f Ω)
    (hι : Function.Injective ι)
    (hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ)
    (q : Chart F ζ hζ C R P H U i) (b : Bool)
    (L : Set (Space (dimension F))) (hL : IsCompact L)
    (hLD : L ⊆ chartDomain F ζ hζ C R P H U q) (m : ℕ) :
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
    ∃ j : ℂ → CompactJets L m,
      DifferentiableOn ℂ j Ω ∧
      ∀ s ∈ Ω, ∀ α, ∀ x : L, j s α x = coordinateDerivative α
        (pullback F ζ hζ C R P H U ι buffer Ω f χ D q b s) x :=
  chartPowerSeries_compactJets (chartDomain_isOpen F ζ hζ C R P H U q) hΩ
    (pullback_chartPowerSeries F ζ hζ C R P H U ι buffer Ω f χ hΩ hΩspectral hf hι hStage D q b) L hL hLD m

structure Conclusions
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ)
    (q : Chart F ζ hζ C R P H U i) (B : LocalBall (dimension F)) : Prop where
  smooth : ∀ b : Bool, ∀ s ∈ Ω,
    ContDiffOn ℝ (⊤ : ℕ∞)
      (pullback F ζ hζ C R P H U ι buffer Ω f χ D q b s)
      (chartDomain F ζ hζ C R P H U q)
  compact_jets : ∀ b : Bool, ∀ (L : Set (Space (dimension F))) (hL : IsCompact L),
    L ⊆ chartDomain F ζ hζ C R P H U q → ∀ m : ℕ,
      letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
      ∃ j : ℂ → CompactJets L m,
        DifferentiableOn ℂ j Ω ∧
        (∀ s ∈ Ω, ∀ α, ∀ x : L, j s α x = coordinateDerivative α
          (pullback F ζ hζ C R P H U ι buffer Ω f χ D q b s) x) ∧
        (∀ k : ℕ, ∀ (Q : Set ℂ), IsCompact Q → Q ⊆ Ω →
          ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Q, ‖iteratedDeriv k j s‖ ≤ M)
  on_ball : ∀ b : Bool, KPCutoffSource.ChartSmoothHolomorphicOn B
    (pullback F ζ hζ C R P H U ι buffer Ω f χ D q b) Ω

theorem Conclusions.of_compact_jets
    (hΩ : IsOpen Ω)
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ)
    (q : Chart F ζ hζ C R P H U i) (B : LocalBall (dimension F))
    (hB : Metric.closedBall B.center B.radius ⊆ chartDomain F ζ hζ C R P H U q)
    (hj : ∀ b : Bool, ∀ (L : Set (Space (dimension F))) (hL : IsCompact L),
      L ⊆ chartDomain F ζ hζ C R P H U q → ∀ m : ℕ,
        letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
        ∃ j : ℂ → CompactJets L m, DifferentiableOn ℂ j Ω ∧
          ∀ s ∈ Ω, ∀ α, ∀ x : L, j s α x = coordinateDerivative α
            (pullback F ζ hζ C R P H U ι buffer Ω f χ D q b s) x) :
    Conclusions F ζ hζ C R P H U ι buffer Ω f χ D q B := by
  have hB' : B.carrier ⊆ chartDomain F ζ hζ C R P H U q :=
    Metric.ball_subset_closedBall.trans hB
  refine ⟨fun b s _ => pullback_smooth F ζ hζ C R P H U ι buffer Ω f χ D q b s, ?_, ?_⟩
  · intro b L hL hLD m
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
    obtain ⟨j, hhol, heq⟩ := hj b L hL hLD m
    exact ⟨j, hhol, heq, fun k Q hQ hQΩ => parameter_derivatives_bounded hΩ hhol k hQ hQΩ⟩
  · intro b
    refine ⟨fun s _ => (pullback_smooth F ζ hζ C R P H U ι buffer Ω f χ D q b s).mono hB', ?_⟩
    intro L hL hLB m
    exact hj b L hL (hLB.trans hB') m

end DedekindZetaZeroFree.KPContActualCutoffChartJetHolomorphy

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cutoff_chart_jet_holomorphy
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (_hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H)
    {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (_hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (_hΩ : Ω ⊆ KPContinuation.spectralDomain) (_hopen : IsOpen Ω)
    (f : ℂ → S) (_hf : DifferentiableOn ℂ f Ω)
    (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
      KPCutoffSource.SmoothCuspCutoff T) :
    ∀ D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ,
    ∀ i : Fin (H.atlas (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)).componentCount,
    ∀ q : KPContActualCutoffChartJetHolomorphy.Chart F ζ hζ C R P H U i,
    ∀ B : KPContLocalNorm.LocalBall (KPContActualCutoffChartJetHolomorphy.dimension F),
      Metric.closedBall B.center B.radius ⊆
        KPContActualCutoffChartJetHolomorphy.chartDomain F ζ hζ C R P H U q →
      KPContActualCutoffChartJetHolomorphy.Conclusions F ζ hζ C R P H U
        ι buffer Ω f χ D q B := by
  intro D i q B hB
  apply KPContActualCutoffChartJetHolomorphy.Conclusions.of_compact_jets
    F ζ hζ C R P H U ι buffer Ω f χ _hopen D q B hB
  intro b L hL hLD m

  exact KPContActualCutoffChartJetHolomorphy.compact_jets_holomorphic
    F ζ hζ C R P H U ι buffer Ω f χ _hopen _hΩ _hf _hι _hStage D q b L hL hLD m

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Holomorphy.CompactCharts.ClosedRangeRestriction
section








noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.CompactChartRestriction

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "V" => KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U
local notation "X" => KPContLocalNorm.Space (KPContActualCutoffChartJetHolomorphy.dimension F)

def chartPoint {i} (q : KPContActualCutoffChartJetHolomorphy.Chart F ζ hζ C R P H U i)
    (x : X) : CoveredSpherical F ζ hζ V :=
  Quotient.mk (coveredRelation F ζ hζ V)
    (q.kind.representative • KPContCotangentActualOverlap.labeledA q.places
      (KPContActualCutoffChartJetHolomorphy.coordinates F x), (H.atlas V).representative i)

variable (L : KPContActualCompactSectorL2Map.CompactDomain F ζ hζ
  (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R)

structure FiniteChartCover where
  count : ℕ
  component : Fin count → Fin (H.atlas V).componentCount
  chart : ∀ j, KPContActualCutoffChartJetHolomorphy.Chart F ζ hζ C R P H U (component j)
  outer : Fin count → TopologicalSpace.Compacts X
  outer_contained : ∀ j, (outer j : Set X) ⊆
    KPContActualCutoffChartJetHolomorphy.chartDomain F ζ hζ C R P H U (chart j)
  piece : Fin count → TopologicalSpace.Compacts X
  piece_eq : ∀ j, (piece j : Set X) = (outer j : Set X) ∩
    chartPoint F ζ hζ C R P H U (chart j) ⁻¹' (L.compact : Set (CoveredSpherical F ζ hζ V))
  projection : ∀ j, C(piece j, L.compact)
  projection_formula : ∀ j x, (projection j x).val =
    chartPoint F ζ hζ C R P H U (chart j) x.val
  phase : ∀ j, C(piece j, ℂ)
  phase_formula : ∀ j x, phase j x =
    (chi F ζ hζ ((chart j).splitting
      (KPContActualCutoffChartJetHolomorphy.coordinates F x.val)) : ℂ)
  covers : ∀ y : L.compact, ∃ (j : Fin count) (x : piece j) (ε : rootsOfUnity 3 F),
    y.val = z F ζ hζ V ε (projection j x).val

private theorem continuous_labeledA_of
    (places : Fin (KPContCotangentActualOverlap.d F) ≃ Fin (KPCuspLogShape.dimension F)) :
    Continuous (KPContCotangentActualOverlap.labeledA places) := by
  apply continuous_pi
  intro k
  exact (continuous_apply (places.symm k)).comp
    (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).continuous

private theorem continuous_labeledAInv_of
    (places : Fin (KPContCotangentActualOverlap.d F) ≃ Fin (KPCuspLogShape.dimension F)) :
    Continuous (KPContCotangentActualOverlap.labeledAInv places) := by
  apply (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).symm.continuous.comp
  apply continuous_pi
  intro k
  exact continuous_apply (places k)

private theorem labeledA_labeledAInv_of
    (places : Fin (KPContCotangentActualOverlap.d F) ≃ Fin (KPCuspLogShape.dimension F))
    (z : KPCuspGenuineMonodromy.SymmetricSpace F) :
    KPContCotangentActualOverlap.labeledA places
      (KPContCotangentActualOverlap.labeledAInv places z) = z := by
  funext k
  simp only [KPContCotangentActualOverlap.labeledA, KPContCotangentActualOverlap.labeledAInv,
    ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]

 def coordsInv (m : KPContCotangentActualOverlap.M F) : X :=
  WithLp.toLp 2 (fun j : Fin (KPContActualCutoffChartJetHolomorphy.dimension F) =>
    m (finProdFinEquiv.symm j))

private theorem continuous_coordsInv : Continuous (coordsInv F) := by
  unfold coordsInv
  fun_prop

private theorem continuous_coordinates :
    Continuous (KPContActualCutoffChartJetHolomorphy.coordinates F) := by
  unfold KPContActualCutoffChartJetHolomorphy.coordinates
  fun_prop

private theorem coordinates_coordsInv (m : KPContCotangentActualOverlap.M F) :
    KPContActualCutoffChartJetHolomorphy.coordinates F (coordsInv F m) = m := by
  apply PiLp.ext
  intro i
  simp only [coordsInv, KPContActualCutoffChartJetHolomorphy.coordinates,
    PiLp.toLp_apply, Equiv.symm_apply_apply]

private theorem continuous_chartPoint {i}
    (q : KPContActualCutoffChartJetHolomorphy.Chart F ζ hζ C R P H U i) :
    Continuous (chartPoint F ζ hζ C R P H U q) := by
  unfold chartPoint
  apply continuous_quotient_mk'.comp
  apply Continuous.prodMk
  · exact (KPCuspSiegel.continuous_action F q.kind.representative).comp
      ((continuous_labeledA_of F q.places).comp (continuous_coordinates F))
  · exact continuous_const

private theorem q_representative
    (i : Fin (H.atlas V).componentCount) (x : SymmetricSpace F) :
    q F ζ hζ V (Quotient.mk (coveredRelation F ζ hζ V)
        (x, (H.atlas V).representative i)) =
      KPFiniteCuspAtlas.componentMap F ζ hζ V ((H.atlas V).representative i)
        (KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ V ((H.atlas V).representative i)) x) := by
  rw [q_mk]
  rfl

theorem finiteChartCover_exists
    (_realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ V R P H) :
    Nonempty (FiniteChartCover F ζ hζ C R P H U L) := by
  obtain ⟨-, ⟨cov⟩⟩ := kp_cont_actual_cotangent_countable_shrinking F ζ hζ V R P H
  have hK : IsCompact ((q F ζ hζ V) '' (L.compact : Set (CoveredSpherical F ζ hζ V))) :=
    L.compact.isCompact.image (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ V)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun n => (cov.chart n).baseDomain)
    (fun n => (cov.properties n).base_open) (by rw [cov.covers]; exact Set.subset_univ _)
  let e : Fin s.card ≃ {n // n ∈ s} := (Finset.equivFinOfCardEq (rfl : s.card = s.card)).symm
  let nOf : Fin s.card → ℕ := fun j => (e j).val
  have hnOf : ∀ j, nOf j ∈ s := fun j => (e j).property
  let places : Fin (KPContCotangentActualOverlap.d F) ≃ Fin (KPCuspLogShape.dimension F) :=
    KPContCotangentActualOverlap.placeEquiv F ζ hζ
  let component : Fin s.card → Fin (H.atlas V).componentCount :=
    fun j => (cov.chart (nOf j)).component
  let chart : ∀ j : Fin s.card,
      KPContActualCutoffChartJetHolomorphy.Chart F ζ hζ C R P H U (component j) := fun j =>
    { kind := KPContCotangentActualOverlap.ChartKind.orbifold
        (cov.chart (nOf j)).center (cov.chart (nOf j)).larger
      places := places
      splitting := fun _ => 1
      splitting_locallyConstant := IsLocallyConstant.const 1 }
  let outer : Fin s.card → TopologicalSpace.Compacts X := fun j =>
    ⟨coordsInv F '' (KPContCotangentActualOverlap.labeledAInv places ''
        closure (cov.chart (nOf j)).domain),
      ((cov.chart (nOf j)).closure_compact.image
        (continuous_labeledAInv_of F places)).image (continuous_coordsInv F)⟩
  have outer_contained : ∀ j, (outer j : Set X) ⊆
      KPContActualCutoffChartJetHolomorphy.chartDomain F ζ hζ C R P H U (chart j) := by
    intro j x hx
    obtain ⟨w', hw', rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hw'
    show KPContCotangentActualOverlap.labeledA places
      (KPContActualCutoffChartJetHolomorphy.coordinates F
        (coordsInv F (KPContCotangentActualOverlap.labeledAInv places w))) ∈
      (KPContCotangentActualOverlap.ChartKind.orbifold
        (cov.chart (nOf j)).center (cov.chart (nOf j)).larger).archDomain
    rw [coordinates_coordsInv, labeledA_labeledAInv_of]
    exact (cov.chart (nOf j)).closure_subset hw
  let piece : Fin s.card → TopologicalSpace.Compacts X := fun j =>
    ⟨(outer j : Set X) ∩ (chartPoint F ζ hζ C R P H U (chart j)) ⁻¹'
        (L.compact : Set (CoveredSpherical F ζ hζ V)),
      (outer j).isCompact.inter_right
        ((L.compact.isCompact.isClosed).preimage
          (continuous_chartPoint F ζ hζ C R P H U (chart j)))⟩
  let projection : ∀ j : Fin s.card, C(piece j, L.compact) := fun j =>
    { toFun := fun x => ⟨chartPoint F ζ hζ C R P H U (chart j) x.val, x.property.2⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_chartPoint F ζ hζ C R P H U (chart j)).comp continuous_subtype_val)
        (fun x => x.property.2) }
  let phase : ∀ j : Fin s.card, C(piece j, ℂ) := fun j =>
    { toFun := fun x => (chi F ζ hζ ((chart j).splitting
        (KPContActualCutoffChartJetHolomorphy.coordinates F x.val)) : ℂ)
      continuous_toFun := by
        have hc : Continuous (fun x : piece j =>
            (⟨KPContActualCutoffChartJetHolomorphy.coordinates F x.val,
              outer_contained j x.property.1⟩ :
              {y : KPContCotangentActualOverlap.M F //
                KPContCotangentActualOverlap.labeledA places y ∈
                  (chart j).kind.archDomain})) :=
          Continuous.subtype_mk
            ((continuous_coordinates F).comp continuous_subtype_val) _
        exact ((((chart j).splitting_locallyConstant).comp_continuous hc).comp
          (fun ε : rootsOfUnity 3 F => (chi F ζ hζ ε : ℂ))).continuous }
  have covers : ∀ y : L.compact, ∃ (j : Fin s.card) (x : piece j) (ε : rootsOfUnity 3 F),
      y.val = z F ζ hζ V ε (projection j x).val := by
    intro y
    have hy : q F ζ hζ V y.val ∈
        (q F ζ hζ V) '' (L.compact : Set (CoveredSpherical F ζ hζ V)) :=
      ⟨y.val, y.property, rfl⟩
    obtain ⟨n, hn, hbase⟩ := Set.mem_iUnion₂.mp (hs hy)
    obtain ⟨w, hw⟩ := hbase
    have hq : q F ζ hζ V (Quotient.mk (coveredRelation F ζ hζ V)
        (w.val, (H.atlas V).representative (cov.chart n).component)) = q F ζ hζ V y.val := by
      rw [q_representative]
      exact hw
    obtain ⟨ε, hε⟩ := (KPContSectorQuotientRelationsComparison.q_eq_iff F ζ hζ V
      (Quotient.mk (coveredRelation F ζ hζ V)
        (w.val, (H.atlas V).representative (cov.chart n).component)) y.val).mp hq
    let j : Fin s.card := e.symm ⟨n, hn⟩
    have hj : nOf j = n := by
      change (e (e.symm ⟨n, hn⟩)).val = n
      rw [Equiv.apply_symm_apply]
    have hj' : component j = (cov.chart n).component := by
      change (cov.chart (nOf j)).component = (cov.chart n).component
      rw [hj]
    have hcp : chartPoint F ζ hζ C R P H U (chart j)
        (coordsInv F (KPContCotangentActualOverlap.labeledAInv places w.val)) =
        Quotient.mk (coveredRelation F ζ hζ V)
          (w.val, (H.atlas V).representative (cov.chart n).component) := by
      unfold chartPoint
      rw [KPContCotangentActualOverlap.ChartKind.representative]
      simp only [one_smul]
      rw [coordinates_coordsInv, labeledA_labeledAInv_of, hj']
    have hmem : Quotient.mk (coveredRelation F ζ hζ V)
        (w.val, (H.atlas V).representative (cov.chart n).component) ∈
        (L.compact : Set (CoveredSpherical F ζ hζ V)) :=
      (L.central_invariant ε _).mpr (by rw [← hε]; exact y.property)
    let x : piece j :=
      ⟨coordsInv F (KPContCotangentActualOverlap.labeledAInv places w.val), by
        refine ⟨?_, ?_⟩
        · refine ⟨KPContCotangentActualOverlap.labeledAInv places w.val, ?_, rfl⟩
          refine ⟨w.val, ?_, rfl⟩
          rw [hj]
          exact subset_closure w.property
        · show chartPoint F ζ hζ C R P H U (chart j)
            (coordsInv F (KPContCotangentActualOverlap.labeledAInv places w.val)) ∈
            (L.compact : Set (CoveredSpherical F ζ hζ V))
          rw [hcp]
          exact hmem⟩
    refine ⟨j, x, ε, ?_⟩
    have hxval : (projection j x).val = chartPoint F ζ hζ C R P H U (chart j)
        (coordsInv F (KPContCotangentActualOverlap.labeledAInv places w.val)) := rfl
    rw [hxval, hcp]
    exact hε
  let coverData : FiniteChartCover F ζ hζ C R P H U L :=
    { count := s.card,
      component := component,
      chart := chart,
      outer := outer,
      outer_contained := outer_contained,
      piece := piece,
      piece_eq := fun j => rfl,
      projection := projection,
      projection_formula := fun j x => rfl,
      phase := phase,
      phase_formula := fun j x => rfl,
      covers := covers }
  exact ⟨coverData⟩

variable (A : FiniteChartCover F ζ hζ C R P H U L)

abbrev PieceSpace := ∀ j : Fin A.count, C(A.piece j, ℂ)

def frameRestriction (v : KPContActualCompactSectorL2Map.E_L F ζ hζ V R L) :
    PieceSpace F ζ hζ C R P H U L A :=
  fun j => A.phase j * v.val.comp (A.projection j)

@[simp] theorem frameRestriction_apply
    (v : KPContActualCompactSectorL2Map.E_L F ζ hζ V R L) (j) (x : A.piece j) :
    frameRestriction F ζ hζ C R P H U L A v j x =
      A.phase j x * v.val (A.projection j x) := rfl

theorem phase_norm (j) (x : A.piece j) : ‖A.phase j x‖ = 1 := by
  rw [A.phase_formula]
  exact chi_norm F ζ hζ _

def frameRestrictionLinear : KPContActualCompactSectorL2Map.E_L F ζ hζ V R L →ₗ[ℂ]
    PieceSpace F ζ hζ C R P H U L A where
  toFun := frameRestriction F ζ hζ C R P H U L A
  map_add' v w := by
    funext j
    ext x
    simp only [frameRestriction_apply, Submodule.coe_add, ContinuousMap.add_apply,
      Pi.add_apply, mul_add]
  map_smul' c v := by
    funext j
    ext x
    simp only [frameRestriction_apply, Submodule.coe_smul, ContinuousMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem frameRestriction_norm
    (v : KPContActualCompactSectorL2Map.E_L F ζ hζ V R L) :
    ‖frameRestriction F ζ hζ C R P H U L A v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    apply (ContinuousMap.norm_le _ (norm_nonneg v)).mpr
    intro x
    rw [frameRestriction_apply, norm_mul, phase_norm, one_mul]
    exact v.val.norm_coe_le_norm _
  · change ‖v.val‖ ≤ _
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro y
    obtain ⟨j, x, ε, hy⟩ := A.covers y
    have he : v.val y = (chi F ζ hζ ε : ℂ) * v.val (A.projection j x) := by
      have hv := v.property ε (A.projection j x)
      have hy' : y = ⟨z F ζ hζ V ε (A.projection j x).val,
          (L.central_invariant ε (A.projection j x).val).mp (A.projection j x).property⟩ :=
        Subtype.ext hy
      rw [hy']
      exact hv
    rw [he, norm_mul, Circle.norm_coe, one_mul]
    have hp := (frameRestriction F ζ hζ C R P H U L A v j).norm_coe_le_norm x
    rw [frameRestriction_apply, norm_mul, phase_norm, one_mul] at hp
    exact hp.trans (norm_le_pi_norm _ j)

def frameRestrictionIsometry : KPContActualCompactSectorL2Map.E_L F ζ hζ V R L →ₗᵢ[ℂ]
    PieceSpace F ζ hζ C R P H U L A where
  toLinearMap := frameRestrictionLinear F ζ hζ C R P H U L A
  norm_map' := frameRestriction_norm F ζ hζ C R P H U L A

theorem frameRestriction_smooth
    (w : KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U)
    (v : KPContActualCompactSectorL2Map.E_L F ζ hζ V R L)
    (hv : ∀ y : L.compact, v.val y =
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U w y.val)
    (j) (x : A.piece j) :
    frameRestrictionIsometry F ζ hζ C R P H U L A v j x =
      KPContActualCutoffChartJetHolomorphy.framePullback F ζ hζ C R P H U (A.chart j) w x.val := by
  change A.phase j x * v.val (A.projection j x) = _
  rw [hv, A.phase_formula, A.projection_formula]
  have hs : KPContSectorScalarLineAlgebra.S F ζ hζ V R P H
      ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ V R P H).symm w).val = w.val :=
    congrArg Subtype.val ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ V R P H).apply_symm_apply w)
  unfold KPContActualCutoffChartJetHolomorphy.framePullback KPContCotangentActualOverlap.LiftedChart.coefficient
  rw [← hs]
  rw [S_apply]
  rfl

theorem genuine_isClosed : IsClosed
    (KPContActualCompactSectorL2Map.E_L F ζ hζ V R L : Set (ContinuousMap L.compact ℂ)) := by
  have he : (KPContActualCompactSectorL2Map.E_L F ζ hζ V R L : Set (ContinuousMap L.compact ℂ)) =
      ⋂ (ε : rootsOfUnity 3 F) (x : L.compact),
        {v | v ⟨z F ζ hζ V ε x.val, (L.central_invariant ε x.val).mp x.property⟩ =
          (chi F ζ hζ ε : ℂ) * v x} := by
    ext v
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [he]
  apply isClosed_iInter
  intro ε
  apply isClosed_iInter
  intro x
  exact isClosed_eq ((ContinuousMap.evalCLM ℂ _).continuous)
    (continuous_const.mul ((ContinuousMap.evalCLM ℂ _).continuous))

theorem frameRestriction_closedRange : IsClosed (Set.range
    (frameRestrictionIsometry F ζ hζ C R P H U L A)) := by
  letI : CompleteSpace (KPContActualCompactSectorL2Map.E_L F ζ hζ V R L) :=
    (genuine_isClosed F ζ hζ C R P H U L).completeSpace_coe
  exact (frameRestrictionIsometry F ζ hζ C R P H U L A).isometry.isClosedEmbedding.isClosed_range

theorem isometry_differentiableOn {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : E →ₗᵢ[ℂ] Y) (hc : IsClosed (Set.range T))
    (g : ℂ → E) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hg : DifferentiableOn ℂ (fun s => T (g s)) Ω) : DifferentiableOn ℂ g Ω := by
  intro s hs
  have hd := (hg s hs).differentiableAt (hΩ.mem_nhds hs)
  have ht := hd.hasDerivAt.tendsto_slope
  have hr : deriv (fun s => T (g s)) s ∈ Set.range T := by
    apply hc.mem_of_tendsto ht
    exact Filter.Eventually.of_forall fun t =>
      ⟨slope g s t, by simp [slope_def_module, map_smul, map_sub]⟩
  obtain ⟨d, hd'⟩ := hr
  have hlim : Filter.Tendsto (fun t => T (slope g s t)) (𝓝[≠] s) (𝓝 (T d)) := by
    convert ht using 1
    · funext t
      simp only [slope_def_module, map_smul, map_sub]
    · rw [hd']
  have hl := T.isometry.isEmbedding.isInducing.tendsto_nhds_iff.mpr hlim
  exact (hasDerivAt_iff_tendsto_slope.mpr hl).differentiableAt.differentiableWithinAt

end DedekindZetaZeroFree.CompactChartRestriction

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.IncomingCuspModes.JetSpatialSmoothness
section






noncomputable section
open scoped Classical NumberField ContDiff
open Topology

namespace DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

open KPContLocalNorm KPContLocalHolomorphyUpgrade.CauchyAssembly

private theorem jetContinuous {n : ℕ} (A : LocalBall n)
    (Ω : Set ℂ) (h : ℂ → Space n → ℂ)
    (hh : KPCutoffSource.ChartSmoothHolomorphicOn A h Ω) : Raw.JetContinuousOn A h Ω := by
  intro z₀ hz₀ K hK hKA m ε hε
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j, hj, hspec⟩ := hh.2 K hK hKA m
  have hc := hj.continuousOn z₀ hz₀
  have he : ∀ᶠ z in nhdsWithin z₀ Ω, ‖j z - j z₀‖ < ε := by
    simpa only [dist_eq_norm] using hc.eventually (Metric.ball_mem_nhds (j z₀) hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨δ, hδ, ?_⟩
  intro z hz hdist α x
  have hb := hd ⟨hdist, hz⟩
  have hp := (ContinuousMap.norm_coe_le_norm ((j z - j z₀) α) x).trans
    (norm_le_pi_norm (j z - j z₀) α)
  change ‖j z α x - j z₀ α x‖ ≤ _ at hp
  rw [hspec z hz α x, hspec z₀ hz₀ α x] at hp
  rw [coordinateDerivative, finite_coordinate_derivative_sub A (hh.1 z hz) (hh.1 z₀ hz₀)
    α.directions (hKA x.property), ← coordinateDerivative, ← coordinateDerivative]
  exact hp.trans_lt hb

private theorem point_holomorphic {n : ℕ} (A : LocalBall n) (Ω : Set ℂ)
    (g : ℂ → Space n → ℂ) (hg : KPCutoffSource.ChartSmoothHolomorphicOn A g Ω)
    (x : Space n) (hx : x ∈ A.carrier) : DifferentiableOn ℂ (fun s => g s x) Ω := by
  let K : Set (Space n) := {x}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_singleton : IsCompact K)
  obtain ⟨j,hj,he⟩ := hg.2 K isCompact_singleton (Set.singleton_subset_iff.mpr hx) 0
  let α : MultiIndex n 0 := ⟨fun _ => 0,by simp⟩
  let L : CompactJets K 0 →L[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ (⟨x,rfl⟩ : K)).comp (ContinuousLinearMap.proj α)
  apply (L.differentiable.comp_differentiableOn hj).congr
  intro s hs
  have h := he s hs α ⟨x,rfl⟩
  have hd : α.directions = [] := by
    simp only [MultiIndex.directions,α,List.replicate_zero]
    induction List.finRange n with
    | nil => rfl
    | cons i l ih => simpa using ih
  simpa [L,coordinateDerivative,hd,coordinateDerivativeList] using h.symm

theorem smooth_parameter_jet_on_ball {n : ℕ} (A : LocalBall n) (Ω : Set ℂ)
    (hΩ : IsOpen Ω) (g : ℂ → Space n → ℂ)
    (hg : KPCutoffSource.ChartSmoothHolomorphicOn A g Ω)
    (k : ℕ) (s : ℂ) (hs : s ∈ Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => iteratedDerivWithin k (fun z => g z x) Ω s) A.carrier := by
  obtain ⟨r,hr,hrΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hs)
  let ρ := r/2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hdisk : Metric.closedBall s ρ ⊆ Ω :=
    (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hrΩ
  have hc := (ContourLift.coefficient_smooth_and_derivatives A Ω g hg.1
    (jetContinuous A Ω g hg) s ρ hρ hdisk k).1
  apply (show ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x => (k.factorial : ℂ) * (cauchyPowerSeries (fun z => g z x) s ρ k) (fun _ => 1)) A.carrier
    from contDiffOn_const.mul hc).congr
  intro x hx
  have hh := point_holomorphic A Ω g hg x hx
  rw [iteratedDerivWithin_of_isOpen hΩ hs]
  rw [cauchyPowerSeries_apply]
  have hi := (hh.mono hdisk).circleIntegral_one_div_sub_center_pow_smul hρ k
  simp only [one_div, smul_eq_mul] at hi ⊢
  have heq : (fun z => (z-s)⁻¹ ^ k * ((z-s)⁻¹ * g z x)) =
      (fun z => ((z-s)^(k+1))⁻¹ * g z x) := by
    funext z
    rw [pow_succ, mul_inv, ← inv_pow]
    ring
  rw [heq,hi]
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp

open KPContActualCutoffChartJetHolomorphy KPContCotangentActualOverlap

 def unflatten (F : Type) [Field F] [NumberField F] : KPContCotangentActualOverlap.M F →ₗ[ℝ] Space (dimension F) where
  toFun y := WithLp.toLp 2 (fun k => y (finProdFinEquiv.symm k))
  map_add' := by intro y z; rfl
  map_smul' := by intro c y; rfl

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (D : Descent F ζ hζ C R P H U ι buffer Ω f χ)

end DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.CommutatorHilbertHolomorphy
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCommutatorHilbertHolomorphy

open KPContActualCutoffSmoothDescent
open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContSectorSmoothFramesSupport KPContSectorScalarLineAlgebra

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)

def compactDomain : KPContActualCompactSectorL2Map.CompactDomain F ζ hζ
    (level F ζ hζ C R P H U) R where
  compact := ⟨KPContActualCollarBuffer.coveredCollars F ζ hζ
    (level F ζ hζ C R P H U) R P H B.τ T, B.compact_covered_collars⟩
  measurable := by
    letI : BorelSpace (KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ
      (level F ζ hζ C R P H U)) := ⟨rfl⟩
    exact B.compact_covered_collars.isClosed.measurableSet
  finite_measure := B.finite_covered_measure
  central_invariant := by
    intro ε x
    change x ∈ KPContActualCollarBuffer.coveredCollars F ζ hζ
        (level F ζ hζ C R P H U) R P H B.τ T ↔
      z F ζ hζ (level F ζ hζ C R P H U) ε x ∈
        KPContActualCollarBuffer.coveredCollars F ζ hζ
          (level F ζ hζ C R P H U) R P H B.τ T
    simp only [KPContActualCollarBuffer.coveredCollars, Set.mem_preimage]
    rw [KPContSectorCoveredQuotientVocabulary.q_z]

abbrev ScalarSpace := KPContActualCompactSectorL2Map.E_L F ζ hζ
  (level F ζ hζ C R P H U) R (compactDomain F ζ hζ C R P H U B)

abbrev HilbertSpace := KPContSectorClosedLpSubspace.H F ζ hζ R
  (level F ζ hζ C R P H U)

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (D : Descent F ζ hζ C R P H U ι B Ω f χ)

structure Conclusions where
  g : ℂ → ScalarSpace F ζ hζ C R P H U B
  restriction : ∀ s ∈ Ω, ∀ x : (compactDomain F ζ hζ C R P H U B).compact,
    (g s).val x = scalar F ζ hζ C R P H U (D.commutator s) x.val
  off_domain : ∀ s ∉ Ω, g s = 0
  scalar_holomorphic : DifferentiableOn ℂ g Ω
  J_L : ScalarSpace F ζ hζ C R P H U B →L[ℂ] HilbertSpace F ζ hζ C R P H U
  extension_bound : ‖J_L‖ ≤ Real.sqrt
    ((coveredMeasure F ζ hζ R (level F ζ hζ C R P H U)).real
      (compactDomain F ζ hζ C R P H U B).compact)
  zero_extension : ∀ v : ScalarSpace F ζ hζ C R P H U B,
    (((J_L v : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R
      (level F ζ hζ C R P H U)) : Covered F ζ hζ C R P H U → ℂ) =ᵐ[
        coveredMeasure F ζ hζ R (level F ζ hζ C R P H U)]
      KPContActualCompactSectorL2Map.zeroExtension F ζ hζ
        (level F ζ hζ C R P H U) R (compactDomain F ζ hζ C R P H U B) v)
  hilbert_holomorphic : DifferentiableOn ℂ (fun s => J_L (g s)) Ω
  inclusion : ∀ s ∈ Ω,
    (((J_L (g s) : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R
      (level F ζ hζ C R P H U)) : Covered F ζ hζ C R P H U → ℂ) =ᵐ[
        coveredMeasure F ζ hζ R (level F ζ hζ C R P H U)]
      scalar F ζ hζ C R P H U (D.commutator s))

  representative : ∀ s ∈ Ω, ∃ b : KPContSectorLineL2Isometry.BorelL2Scalars F ζ hζ
      (level F ζ hζ C R P H U) R,
    b.val.val = scalar F ζ hζ C R P H U (D.commutator s) ∧
    KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ
      (level F ζ hζ C R P H U) R P H (J_L (g s)) =
        KPContSectorLineL2Isometry.mk F ζ hζ (level F ζ hζ C R P H U) R P H
          (KPContSectorLineL2Isometry.borelS F ζ hζ (level F ζ hζ C R P H U) R P H b) ∧
    (KPContSectorLineL2Isometry.borelS F ζ hζ (level F ζ hζ C R P H U) R P H b).val =
      (D.commutator s).val ∧
    (∀ i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount,
      ∀ q : KPContActualCutoffChartJetHolomorphy.Chart F ζ hζ C R P H U i,
      ∀ x ∈ KPContActualCutoffChartJetHolomorphy.chartDomain F ζ hζ C R P H U q,
        q.coefficient
          (KPContSectorLineL2Isometry.borelS F ζ hζ (level F ζ hζ C R P H U) R P H b).val
          (KPContActualCutoffChartJetHolomorphy.coordinates F x) =
        KPContActualCutoffChartJetHolomorphy.framePullback F ζ hζ C R P H U q
          (D.commutator s) x)

end DedekindZetaZeroFree.KPContActualCommutatorHilbertHolomorphy

namespace DedekindZetaZeroFree

theorem kp_cont_actual_commutator_hilbert_holomorphy
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (_hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H)
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (hΩopen : IsOpen Ω) (hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (f : ℂ → S) (hf : DifferentiableOn ℂ f Ω)
    (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
      KPCutoffSource.SmoothCuspCutoff T)
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι B Ω f χ) :
    Nonempty (KPContActualCommutatorHilbertHolomorphy.Conclusions
      F ζ hζ C R P H U B ι Ω f χ D) := by
  let L := KPContActualCommutatorHilbertHolomorphy.compactDomain F ζ hζ C R P H U B
  let v (s : ℂ) : KPContActualCommutatorHilbertHolomorphy.ScalarSpace F ζ hζ C R P H U B :=
    ⟨⟨fun x => KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
        (D.commutator s) x.val,
      ((KPContSectorLineL2Isometry.continuous_iff F ζ hζ
        (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H
        (D.commutator s).val).mp
          (fun i => ((D.commutator s).property i).continuous)).comp continuous_subtype_val⟩,
      by
        intro ε x
        exact ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
          (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H).symm
            (D.commutator s)).val.property ε x.val⟩
  let g (s : ℂ) := if s ∈ Ω then v s else 0
  have hg (s : ℂ) (hs : s ∈ Ω) : g s = v s := if_pos hs
  have hrestrict (s : ℂ) (hs : s ∈ Ω) (x : L.compact) :
      (g s).val x = KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
        (D.commutator s) x.val := by rw [hg s hs]; rfl
  have hext (s : ℂ) (hs : s ∈ Ω) :
      KPContActualCompactSectorL2Map.zeroExtension F ζ hζ
        (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R L (g s) =
          KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (D.commutator s) := by
    funext x
    by_cases hx : x ∈ L.compact
    · simpa only [KPContActualCompactSectorL2Map.zeroExtension, dif_pos hx] using
        hrestrict s hs ⟨x, hx⟩
    · change (if hx : x ∈ L.compact then (g s).val ⟨x, hx⟩ else 0) = _
      rw [dif_neg hx]
      symm
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hx (D.covered_support s hs h)
  have hhol : DifferentiableOn ℂ g Ω := by
    let A := (CompactChartRestriction.finiteChartCover_exists F ζ hζ C R P H U L _hR).some
    let T := CompactChartRestriction.frameRestrictionIsometry F ζ hζ C R P H U L A
    apply CompactChartRestriction.isometry_differentiableOn T
      (CompactChartRestriction.frameRestriction_closedRange F ζ hζ C R P H U L A) g Ω hΩopen
    apply differentiableOn_pi.mpr
    intro j
    by_cases hK : Nonempty (A.piece j)
    · obtain ⟨x⟩ := hK
      have hcontained : (A.piece j : Set (KPContLocalNorm.Space
          (KPContActualCutoffChartJetHolomorphy.dimension F))) ⊆
          KPContActualCutoffChartJetHolomorphy.chartDomain F ζ hζ C R P H U (A.chart j) := by
        intro y hy
        have hy' := hy
        rw [A.piece_eq] at hy'
        exact A.outer_contained j hy'.1
      have hcoord : Continuous (KPContActualCutoffChartJetHolomorphy.coordinates F) := by
        unfold KPContActualCutoffChartJetHolomorphy.coordinates
        apply Continuous.comp (PiLp.continuous_toLp (p := (2 : ℝ≥0∞)) (fun _ : Fin (KPContCotangentActualOverlap.d F) × Fin 3 => ℝ))
        exact continuous_pi (fun ik => (EuclideanSpace.proj (finProdFinEquiv ik)).continuous)
      have hopen : IsOpen (KPContActualCutoffChartJetHolomorphy.chartDomain
          F ζ hζ C R P H U (A.chart j)) :=
        (A.chart j).isOpen_omega.preimage hcoord
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x.val (hcontained x.property)
      let ball : KPContLocalNorm.LocalBall (KPContActualCutoffChartJetHolomorphy.dimension F) :=
        { center := x.val, radius := r / 2, radius_pos := by positivity
          dimension_pos := by
            have hd := KPCuspLogShape.dimension_pos F H.totallyComplex
            have he := (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1
            change 0 < KPContCotangentActualOverlap.d F * 3
            have hp : 0 < KPContCotangentActualOverlap.d F := by
              simpa only [KPContCotangentActualOverlap.d, ← B.dimension_formula] using hd
            omega }
      have hj := kp_cont_actual_cutoff_chart_jet_holomorphy F ζ hζ C R P H U _hR B
        ι hι _hStage Ω hΩ hΩopen f hf χ D (A.component j) (A.chart j) ball
        ((Metric.closedBall_subset_ball (by dsimp [ball]; linarith)).trans hball)
      obtain ⟨jet, hjet, hformula, _⟩ := hj.compact_jets true (A.piece j) (A.piece j).isCompact
        hcontained 0
      let α : KPContLocalNorm.MultiIndex (KPContActualCutoffChartJetHolomorphy.dimension F) 0 :=
        ⟨fun _ => 0, by simp⟩
      have hzero (u : KPContLocalNorm.Space (KPContActualCutoffChartJetHolomorphy.dimension F) → ℂ) :
          KPContLocalNorm.coordinateDerivative α u = u := by
        have hnil : ∀ l : List (Fin (KPContActualCutoffChartJetHolomorphy.dimension F)),
            l.flatMap (fun _ => ([] : List (Fin (KPContActualCutoffChartJetHolomorphy.dimension F)))) = [] := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ih => simpa using ih
        simp [α, KPContLocalNorm.coordinateDerivative, KPContLocalNorm.MultiIndex.directions,
          KPContLocalNorm.coordinateDerivativeList, hnil]
      have hcomp := (ContinuousLinearMap.proj α).differentiable.comp_differentiableOn hjet
      apply hcomp.congr
      intro s hs
      ext y
      rw [CompactChartRestriction.frameRestriction_smooth F ζ hζ C R P H U L A
        (D.commutator s) (g s) (hrestrict s hs)]
      change _ = jet s α y
      simpa only [hzero, KPContActualCutoffChartJetHolomorphy.pullback, Bool.true_eq_false,
        ite_false, ite_true] using (hformula s hs α y).symm
    · letI : IsEmpty (A.piece j) := not_nonempty_iff.mp hK
      have he : (fun s => T (g s) j) = fun _ => 0 := by
        funext s
        ext x
        exact isEmptyElim x
      rw [he]
      exact differentiableOn_const _
  obtain ⟨J, hbound, hJ⟩ := kp_cont_actual_compact_sector_l2_map F ζ hζ
    (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H _hR L
  refine ⟨{
    g := g
    restriction := hrestrict
    off_domain := fun s hs => if_neg hs
    scalar_holomorphic := hhol
    J_L := J
    extension_bound := hbound
    zero_extension := fun w => (hJ w).2.2.1
    hilbert_holomorphic := J.differentiable.comp_differentiableOn hhol
    inclusion := ?_
    representative := ?_ }⟩
  · intro s hs
    simpa only [hext s hs] using (hJ (g s)).2.2.1
  · intro s hs
    obtain ⟨b, hb, _, hline, _⟩ := (hJ (g s)).2.2.2.2
    have hbscalar : b.val = ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
        (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H).symm
          (D.commutator s)).val := Subtype.ext (hb.trans (hext s hs))
    have hsections : (KPContSectorLineL2Isometry.borelS F ζ hζ
        (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H b).val =
          (D.commutator s).val := by
      change KPContSectorScalarLineAlgebra.S F ζ hζ
        (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H b.val = _
      rw [hbscalar]
      exact congrArg Subtype.val
        ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
          (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H).apply_symm_apply
            (D.commutator s))
    refine ⟨b, hb.trans (hext s hs), hline, hsections, ?_⟩
    intro i q x hx
    rw [hsections]
    rfl

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.HermitianPairings.Defs
section








noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCutoffTestPairingHolomorphy

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

abbrev Tests := KPCuspCutoffGraph.scalarTests F ζ hζ H.totallyComplex
  (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)
  (H.atlas (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U))

def testScalar (ψ : Tests F ζ hζ C R P H U) :
    KPContActualCutoffSmoothDescent.Covered F ζ hζ C R P H U → ℂ :=
  KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U ⟨ψ.val, ψ.property.1⟩

def testLaplacian (φ : Tests F ζ hζ C R P H U) :
    KPContActualCutoffSmoothDescent.Covered F ζ hζ C R P H U → ℂ :=
  ((KPContSectorScalarLineAlgebra.S F ζ hζ
    (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H).symm
    (KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)
      (H.atlas (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U))
      ⟨φ.val, φ.property.1⟩)).val

def coveredPair (w : KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U)
    (ψ : KPContActualCutoffSmoothDescent.Covered F ζ hζ C R P H U → ℂ) :
    KPContActualCutoffSmoothDescent.Covered F ζ hζ C R P H U → ℂ :=
  fun x => KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U w x *
    star (ψ x)

def quotientPair (w : KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U)
    (ψ : KPContActualCutoffSmoothDescent.Covered F ζ hζ C R P H U → ℂ) :
    KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ :=
  coveredPair F ζ hζ C R P H U w ψ ∘
    KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)

end DedekindZetaZeroFree.KPContActualCutoffTestPairingHolomorphy

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.HermitianPairings.LaplacianChartTransport
section







noncomputable section
open scoped Classical NumberField BigOperators
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualPartitionPairing
open KPContActualCutoffSmoothDescent KPContActualCutoffTestPairingHolomorphy
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentOverlapRationalBranches KPContActualCotangentPieceHilbertSum
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {C : KPGlobalTorusInducingPlan.ModelData F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {U : KPMsRationalCompactCrossPairing.Level F ζ hζ}

namespace LaplacianReindex
variable {d d' : ℕ}
 def reindex (e : Fin d ≃ Fin d') : HyperbolicChart.Space d ≃ₗᵢ[ℝ] HyperbolicChart.Space d' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (e.prodCongr (Equiv.refl (Fin 3)))
private theorem vector_reindex (e : Fin d ≃ Fin d') (i : Fin d) (k : Fin 3) :
    reindex e (HyperbolicChart.coordinateVector d i k) =
      HyperbolicChart.coordinateVector d' (e i) k := by
  ext j
  rcases j with ⟨j, l⟩
  obtain ⟨j, rfl⟩ := e.surjective j
  simp [reindex, HyperbolicChart.coordinateVector, LinearIsometryEquiv.piLpCongrLeft,
    Equiv.prodCongr]
private theorem deriv_reindex (e : Fin d ≃ Fin d') (g : HyperbolicChart.Space d' → ℂ)
    (i : Fin d) (k : Fin 3) (x : HyperbolicChart.Space d) :
    HyperbolicChart.coordinateDerivative d i k (g ∘ reindex e) x =
      HyperbolicChart.coordinateDerivative d' (e i) k g (reindex e x) := by
  change fderiv ℝ (g ∘ (reindex e).toContinuousLinearEquiv) x
    (HyperbolicChart.coordinateVector d i k) = _
  rw [(reindex e).toContinuousLinearEquiv.comp_right_fderiv]
  change fderiv ℝ g (reindex e x) (reindex e (HyperbolicChart.coordinateVector d i k)) = _
  rw [vector_reindex]
  rfl
private theorem lap_reindex (e : Fin d ≃ Fin d') (g : HyperbolicChart.Space d' → ℂ)
    (x : HyperbolicChart.Space d) :
    HyperbolicChart.laplacian d (g ∘ reindex e) x =
      HyperbolicChart.laplacian d' g (reindex e x) := by
  have hd (i : Fin d) (k : Fin 3) : HyperbolicChart.coordinateDerivative d i k (g ∘ reindex e) =
      HyperbolicChart.coordinateDerivative d' (e i) k g ∘ reindex e := by
    funext x; exact deriv_reindex e g i k x
  unfold HyperbolicChart.laplacian
  simp only [hd, deriv_reindex]
  rw [← Equiv.sum_comp e]
  congr 1
  funext i
  have hcoord : reindex e x (e i, 2) = x (i, 2) := by simp [reindex]
  rw [hcoord]
end LaplacianReindex

private theorem toArch_reindex (x : KPContCotangentActualOverlap.M F) :
    KPCuspCutoffGraph.toArch F (LaplacianReindex.reindex (placeEquiv F ζ hζ) x) =
      labeledA (placeEquiv F ζ hζ) x := by
  funext k
  simp [KPCuspCutoffGraph.toArch, LaplacianReindex.reindex, labeledA, CotangentLogCoframe.A,
    Complex.ext_iff]
private theorem fromArch_reindex (x : KPContCotangentActualOverlap.M F) :
    KPCuspCutoffGraph.fromArch F (labeledA (placeEquiv F ζ hζ) x) =
      LaplacianReindex.reindex (placeEquiv F ζ hζ) x := by
  ext j
  rcases j with ⟨i,k⟩
  fin_cases k <;> simp [KPCuspCutoffGraph.fromArch, LaplacianReindex.reindex, labeledA,
    CotangentLogCoframe.A, Complex.ext_iff]
private theorem coefficient_eq (s : KPContSectorSmoothFramesSupport.Sections F ζ hζ
    (level F ζ hζ C R P H U) R P H)
    (a : ShrunkChart F ζ hζ (level F ζ hζ C R P H U) R P H) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  simp [sectionFields, LiftedChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]

theorem canonical_laplacian_chart (φ : Tests F ζ hζ C R P H U)
    (a : ShrunkChart F ζ hζ (level F ζ hζ C R P H U) R P H) (x : omega a) :
    sectionFields (KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex
      (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U))
      ⟨φ.val, φ.property.1⟩) a x =
      HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
        (liftExtension a (sectionFields φ.val a)) x.val := by
  rw [coefficient_eq]
  change HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
    ((φ.val a.component).val ∘ KPCuspCutoffGraph.toArch F)
    (KPCuspCutoffGraph.fromArch F (labeledA (placeEquiv F ζ hζ) x.val)) = _
  rw [fromArch_reindex, ← LaplacianReindex.lap_reindex]
  apply KPCuspCutoffGraphApproximation.laplacian_congr_nhds
  have hopen : IsOpen (omega a) := by
    apply a.domain_open.preimage
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
  filter_upwards [hopen.mem_nhds x.property] with y hy
  change (φ.val a.component).val (KPCuspCutoffGraph.toArch F
    (LaplacianReindex.reindex (placeEquiv F ζ hζ) y)) = _
  rw [toArch_reindex]
  simp only [liftExtension, dif_pos hy]
  exact (coefficient_eq φ.val a ⟨y,hy⟩).symm

private theorem smooth_laplacian {d : ℕ} (g : HyperbolicChart.Space d → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (HyperbolicChart.laplacian d g) := by
  have hd (f : HyperbolicChart.Space d → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) (k : Fin 3) :
      ContDiff ℝ (⊤ : ℕ∞) (HyperbolicChart.coordinateDerivative d i k f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  unfold HyperbolicChart.laplacian
  apply ContDiff.sum
  intro i hi
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun q : HyperbolicChart.Space d => (Real.exp (2 * q (i, 2)) : ℂ)) := by
    have hreal : ContDiff ℝ (⊤ : ℕ∞) (fun q : HyperbolicChart.Space d => Real.exp (2 * q (i,2))) := by
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp hreal
  exact ((hd _ (hd g hg i 2) i 2).neg.add (contDiff_const.mul (hd g hg i 2))).sub
    (he.mul ((hd _ (hd g hg i 0) i 0).add (hd _ (hd g hg i 1) i 1)))
private theorem continuous_laplacian_section (ψ : Tests F ζ hζ C R P H U) :
    ∀ i, Continuous (KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex
      (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U))
      ⟨ψ.val, ψ.property.1⟩ i).val := by
  intro i
  have hi := ψ.property.1 i
  have hg : ContDiff ℝ (⊤ : ℕ∞) ((ψ.val i).val ∘ KPCuspCutoffGraph.toArch F) :=
    hi.comp (KPCuspCutoffGraphApproximation.cutoff_toArch_contDiff F)
  change Continuous (HyperbolicChart.laplacian _ _ ∘ KPCuspCutoffGraph.fromArch F)
  exact (smooth_laplacian _ hg).continuous.comp (by
    change Continuous (CotangentLogCoframe.A (KPCuspLogShape.dimension F)).symm
    exact (CotangentLogCoframe.A _).symm.continuous)
private theorem basePoint_continuous (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount) :
    Continuous (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex (level F ζ hζ C R P H U)
      (H.atlas (level F ζ hζ C R P H U)) i) := by
  have he : KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex (level F ζ hζ C R P H U)
      (H.atlas (level F ζ hζ C R P H U)) i =
      fun z => (H.atlas (level F ζ hζ C R P H U)).components ⟨i, Quotient.mk _ z⟩ := by
    funext z
    rw [(H.atlas _).components_formula]
    rfl
  rw [he]
  exact (H.atlas _).components.continuous.comp (continuous_sigmaMk.comp continuous_quot_mk)
private theorem laplacian_supported (ψ : Tests F ζ hζ C R P H U)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ (level F ζ hζ C R P H U))) (hK : IsCompact K)
    (hs : ∀ j z, KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex (level F ζ hζ C R P H U)
      (H.atlas (level F ζ hζ C R P H U)) j z ∉ K → (ψ.val j).val z = 0) :
    ∀ j z, KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex (level F ζ hζ C R P H U)
      (H.atlas (level F ζ hζ C R P H U)) j z ∉ K →
      (KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex
        (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U))
        ⟨ψ.val, ψ.property.1⟩ j).val z = 0 := by
  intro j z hz
  have hN : ∀ᶠ y in nhds z, KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
      (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) j y ∉ K :=
    (basePoint_continuous j).continuousAt (hK.isClosed.isOpen_compl.mem_nhds hz)
  have hc : Continuous (KPCuspCutoffGraph.toArch F) := (KPCuspCutoffGraphApproximation.cutoff_toArch_contDiff F).continuous
  have hN' : Filter.Tendsto (KPCuspCutoffGraph.toArch F)
      (nhds (KPCuspCutoffGraph.fromArch F z))
      (nhds (KPCuspCutoffGraph.toArch F (KPCuspCutoffGraph.fromArch F z))) := hc.continuousAt
  have heq : KPCuspCutoffGraph.toArch F (KPCuspCutoffGraph.fromArch F z) = z :=
    KPCuspCutoffGraphApproximation.cutoff_toArch_fromArch F z
  rw [heq] at hN'
  have he : ((ψ.val j).val ∘ KPCuspCutoffGraph.toArch F) =ᶠ[nhds (KPCuspCutoffGraph.fromArch F z)]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [hN' hN] with y hy
    exact hs j _ hy
  change HyperbolicChart.laplacian _ _ _ = _
  rw [KPCuspCutoffGraphApproximation.laplacian_congr_nhds _ he]
  have hd (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
      HyperbolicChart.coordinateDerivative (KPCuspLogShape.dimension F) i k (fun _ => (0 : ℂ)) =
        fun _ => 0 := by funext y; simp [HyperbolicChart.coordinateDerivative]
  simp only [HyperbolicChart.laplacian, hd, neg_zero, mul_zero, add_zero, sub_zero,
    Finset.sum_const_zero]

theorem single_chart_pairing (ψ : Tests F ζ hζ C R P H U)
    (a : ShrunkChart F ζ hζ (level F ζ hζ C R P H U) R P H)
    (hψ : ∃ K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ (level F ζ hζ C R P H U)),
      IsCompact K ∧ K ⊆ a.baseDomain ∧ ∀ j z,
        KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex (level F ζ hζ C R P H U)
          (H.atlas (level F ζ hζ C R P H U)) j z ∉ K → (ψ.val j).val z = 0)
    (w : SmoothSections F ζ hζ C R P H U) :
    Integrable (coveredPair F ζ hζ C R P H U w (testScalar F ζ hζ C R P H U ψ))
      (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U)) ∧
    Integrable (coveredPair F ζ hζ C R P H U w (testLaplacian F ζ hζ C R P H U ψ))
      (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U)) ∧
    ((∫ x, coveredPair F ζ hζ C R P H U w (testScalar F ζ hζ C R P H U ψ) x
      ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U)) =
      ∫ y, sectionFields w.val a (coordinates a y) *
        star (sectionFields ψ.val a (coordinates a y)) ∂a.liftedMeasure) ∧
    ((∫ x, coveredPair F ζ hζ C R P H U w (testLaplacian F ζ hζ C R P H U ψ) x
      ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U)) =
      ∫ y, sectionFields w.val a (coordinates a y) *
        star (HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
          (liftExtension a (sectionFields ψ.val a)) (coordinates a y).val)
        ∂a.liftedMeasure) := by
  obtain ⟨K,hK,hKa,hψK⟩ := hψ
  have hw : ∀ i, Continuous (w.val i).val := fun i => (w.property i).continuous
  have hψc : ∀ i, Continuous (ψ.val i).val := fun i => (ψ.property.1 i).continuous
  have hp := KPContActualPartitionTransport.compact_original_scalar_chart_transport
    (level F ζ hζ C R P H U) w.val ψ.val hw hψc a K hK hKa hψK
  have hpΔ := KPContActualPartitionTransport.compact_original_scalar_chart_transport
    (level F ζ hζ C R P H U) w.val
    (KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex (level F ζ hζ C R P H U)
      (H.atlas (level F ζ hζ C R P H U)) ⟨ψ.val, ψ.property.1⟩)
    hw (continuous_laplacian_section ψ) a K hK hKa (laplacian_supported ψ K hK hψK)
  refine ⟨hp.1, hpΔ.1, hp.2, hpΔ.2.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [] with y
  rw [canonical_laplacian_chart]
end DedekindZetaZeroFree.KPContActualPartitionPairing

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspCutoffs.RadialJetFormula
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming balanced_height → balanced_height
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming finite_projection → finite_projection
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming action_out → action_out
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming su_origin → su_origin
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes renaming normalRadial_finite_right → normalRadial_finite_right
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames renaming archBasepoint_rational_mul → archBasepoint_rational_mul
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames renaming balancedArch_eq_section → balancedArch_eq_section
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming projective_action_mul → projective_action_mul

namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.GradientCollar
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem balancedArch_basepoint
    (p : KPCuspCharts.Cross F) (k : K F) (r : ℝ) : KPMsFixedHaarDisintegration.archBasepoint F
      (balancedArch (ζ := ζ) (hζ := hζ) p k r) =
      KPCuspCharts.toArch F (p,KPMsFixedHaarDisintegration.logHeight (F := F) r) := by
    funext i
    change KPArch.action ((balancedArch (ζ := ζ) (hζ := hζ) p k r)
      (KPCusp.complexPlace F i)).out (0,0) = _
    have hk : KPArch.action (k (KPCusp.complexPlace F i)).val.out (0,0) = (0,0) := by
      obtain ⟨a,ha⟩ := (k (KPCusp.complexPlace F i)).property
      change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding a) = _ at ha
      rw [← ha, action_out, su_origin]
    have he : balancedArch (ζ := ζ) (hζ := hζ) p k r (KPCusp.complexPlace F i) =
        balancedArch (ζ := ζ) (hζ := hζ) p 1 r (KPCusp.complexPlace F i) *
          (k (KPCusp.complexPlace F i)).val := by
      simp only [balancedArch, Pi.one_apply, OneMemClass.coe_one, mul_one]
    rw [he, projective_action_mul, hk]
    change KPMsFixedHaarDisintegration.archBasepoint F
      (balancedArch (ζ := ζ) (hζ := hζ) p 1 r) i = _
    rw [balancedArch_eq_section p _ r rfl]
    exact congrFun (KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection F ζ hζ
      (KPCuspCharts.toArch F (p,KPMsFixedHaarDisintegration.logHeight (F := F) r))) i |>.trans
      (by rfl)

end DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.GradientCollar

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Residual.LevelDisintegration
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualNativeLevel
universe u v

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem atlasLevel_eq (S : KPMsAngularSourceRecipe.OffsetSourceRecipe F ζ hζ R P H)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    S.atlasLevel U = EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U := by
  have hm := S.level_matching U
  rw [EisensteinSmoothGerms.ScalarSource.level_matching F ζ hζ U] at hm
  have hopen := OpenSubgroup.toSubgroup_injective
    (Subgroup.map_injective (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype_injective hm.symm)
  generalize h₁ : S.atlasLevel U = X at hopen ⊢
  generalize h₂ : EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U = Y at hopen ⊢
  cases X
  cases Y
  congr

end DedekindZetaZeroFree.FourierContinuation.ResidualNativeLevel

end

end
