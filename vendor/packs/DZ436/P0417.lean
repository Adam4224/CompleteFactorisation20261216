-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0409
public import DZ436.P0385
public import DZ436.P0319
public import DZ436.P0255
public import DZ436.P0416
public import DZ436.P0394
public import DZ436.P0248
public import DZ436.P0349
public import DZ436.P0380
public import DZ436.P0302
public import DZ436.P0228
public import DZ436.P0372
public import DZ436.P0083

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SIntegers.DualBallFibers
section







noncomputable section

open scoped NumberField Classical nonZeroDivisors BigOperators WithZero
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PoissonS

variable (F : Type) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

def finiteBallTraceCharacter : AddChar (PoissonFinite.Space F S) Circle :=
  (sLocalTraceCharacter F S).compAddMonoidHom
    { toFun := fun x => (0, x)
      map_zero' := rfl
      map_add' := fun _ _ => by simp }

theorem finiteBallTraceCharacter_apply (x : PoissonFinite.Space F S) :
    finiteBallTraceCharacter F S x =
      ∏ v : S, localFiniteCharacter F v.val (x v) := by
  have h1 : finiteBallTraceCharacter F S x = sLocalTraceCharacter F S (0, x) := rfl
  rw [h1, sLocalTraceCharacter_apply]
  have hz : (∏ v : InfinitePlace F, archTraceCharacter v
      ((0 : InfiniteAdeleRing F) v)) = 1 := by
    apply Finset.prod_eq_one
    intro v _
    change archTraceCharacter v (0 : v.Completion) = 1
    simp
  show (∏ v : InfinitePlace F, archTraceCharacter v ((0 : InfiniteAdeleRing F) v)) *
      (∏ v : S, localFiniteCharacter F v.val (x v)) =
        ∏ v : S, localFiniteCharacter F v.val (x v)
  rw [hz, one_mul]

def finiteBallAnnihilator (k : (v : S) → ℤ) :
    Set (PoissonFinite.Space F S) :=
  {y | ∀ u : PoissonFinite.Space F S, u ∈ finiteBall F S k →
    finiteBallTraceCharacter F S (u * y) = 1}

def dualBallFractionalIdeal (k : (v : S) → ℤ) :
    FractionalIdeal (𝓞 F)⁰ F :=
  (PoissonArch.codifferentIdeal F : FractionalIdeal (𝓞 F)⁰ F) *
    (ballFractionalIdeal F S k)⁻¹

private theorem finiteBallAnnihilator_coordinate_iff (k : (v : S) → ℤ)
    (y : PoissonFinite.Space F S) :
    y ∈ finiteBallAnnihilator F S k ↔
      ∀ v : S, ∀ a : v.val.adicCompletion F,
        ‖a‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) →
          localFiniteCharacter F v.val (a * y v) = 1 := by
  constructor
  · intro hy v a ha
    let u : PoissonFinite.Space F S := Pi.single v a
    have hu : u ∈ finiteBall F S k := by
      intro w
      by_cases hw : w = v
      · subst w
        simpa [u] using ha
      · have hz : u w = 0 := by simp [u, Pi.single_eq_of_ne hw]
        rw [hz, norm_zero]
        exact (zpow_pos (lt_trans zero_lt_one (by exact_mod_cast
          (HeightOneSpectrum.one_lt_absNorm w.val))) _).le
    have he := hy u hu
    rw [finiteBallTraceCharacter_apply] at he
    have hp : (∏ w : S, localFiniteCharacter F w.val ((u * y) w)) =
        localFiniteCharacter F v.val (a * y v) := by
      rw [Finset.prod_eq_single v]
      · simp [u]
      · intro w _ hw
        simp [u, Pi.single_eq_of_ne hw]
      · simp
    exact hp ▸ he
  · intro hy u hu
    rw [finiteBallTraceCharacter_apply]
    exact Finset.prod_eq_one (fun v _ => hy v (u v) (hu v))

theorem finiteBallAnnihilator_eq (k : (v : S) → ℤ) :
    finiteBallAnnihilator F S k =
      finiteBall F S (fun v => -differentExponent F v.val - k v) := by
  ext y
  rw [finiteBallAnnihilator_coordinate_iff]
  change _ ↔ ∀ v : S, _
  apply forall_congr'
  intro v
  have hb (n : ℤ) :
      (finiteCompletionBall F v.val n : Set (v.val.adicCompletion F)) =
      {x | ‖x‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-n)} :=
    PoissonSLocalBalls.ball_eq_normBall F v.val n
  have ha := (SetLike.ext_iff.mp
    (localFiniteAnnihilator_finiteCompletionBall F v.val (k v))) (y v)
  rw [mem_localFiniteAnnihilator] at ha
  simp_rw [← SetLike.mem_coe, hb] at ha
  rw [← FiniteOscillatoryStabilization.globalDifferentExponent_eq_localDifferentExponent]
    at ha
  simpa only [Set.mem_setOf_eq, sub_eq_add_neg, add_comm] using ha

theorem dualBallFractionalIdeal_subset_sIntegerRing
    (hS : ContainsDifferent F S) (k : (v : S) → ℤ) :
    (dualBallFractionalIdeal F S k : Set F) ⊆ sIntegerRing F S := by
  intro x hx
  have hx' : x ∈ (PoissonArch.codifferentIdeal F : FractionalIdeal (𝓞 F)⁰ F) *
      (ballFractionalIdeal F S k)⁻¹ := hx
  rw [ScaleShift.dual_ballFractionalIdeal F S hS k] at hx'
  exact ScaleShift.ballFractionalIdeal_le_sIntegers F S
    (fun v : S => -k v - differentExponent F v.val) hx'

end DedekindZetaZeroFree.PoissonS

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SIntegers.ElementaryTensorSummation
section






set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical nonZeroDivisors SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS

attribute [local instance] completionMeasurable completionBorel

def elementaryTensorFunction (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (g : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (t : sIntegerRing F S) :
    Space F S → ℂ :=
  fun x => g x.1 *
    {z : PoissonFinite.Space F S | z - PoissonFinite.diagonal F S (t : F) ∈
      finiteBall F S k}.indicator (fun _ => (1 : ℂ)) x.2

private theorem elementary_eq_tensor (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (g : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (t : sIntegerRing F S) :
    elementaryTensorFunction F S g k t = tensorFunction F S g (fun v z =>
      if ‖z - PoissonFinite.diagonal F S (t : F) v‖ ≤
        (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0) := by
  funext x
  unfold elementaryTensorFunction tensorFunction
  change g x.1 * (if x.2 - PoissonFinite.diagonal F S (t : F) ∈ finiteBall F S k
    then (1 : ℂ) else 0) = _
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, Finset.mem_univ, forall_const, finiteBall,
    Set.mem_setOf_eq, Pi.sub_apply]

private theorem canonical_conductor (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    TraceConductor F S (fun v => localFiniteCharacter F v.val) := by
  intro v y
  let T : Finset (HeightOneSpectrum (RingOfIntegers F)) := {v.val}
  letI : Unique T := ⟨⟨⟨v.val, Finset.mem_singleton_self _⟩⟩,
    fun w => Subtype.ext (Finset.mem_singleton.mp w.property)⟩
  let yy : PoissonFinite.Space F T := fun w =>
    (Finset.mem_singleton.mp w.property).symm ▸ y
  have he := finiteBallAnnihilator_eq F T (fun _ => 0)
  have hy : yy ∈ finiteBallAnnihilator F T (fun _ => 0) ↔
      ‖y‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ differentExponent F v.val := by
    rw [he]
    simp only [finiteBall, Set.mem_setOf_eq]
    rw [Unique.forall_iff]
    simp only [sub_zero, neg_neg]
    change ‖(Finset.mem_singleton.mp (default : T).property).symm ▸ y‖ ≤
      ((default : T).val.asIdeal.absNorm : ℝ) ^ differentExponent F (default : T).val ↔ _
    rfl
  rw [← hy]
  unfold finiteBallAnnihilator
  simp only [Set.mem_setOf_eq, finiteBallTraceCharacter_apply, Fintype.prod_unique,
    Pi.mul_apply, finiteBall, Set.mem_setOf_eq, neg_zero, zpow_zero]
  constructor
  · intro h u hu
    exact h (u default) (hu default)
  · intro h x hx
    let xx : PoissonFinite.Space F T := fun w =>
      (Finset.mem_singleton.mp w.property).symm ▸ x
    exact h xx (by rw [Unique.forall_iff]; exact hx)

theorem summable_norm_elementaryTensorFunction
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (hS : ContainsDifferent F S)
    (g : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (t : sIntegerRing F S) :
    Summable (fun m : sIntegerRing F S =>
      ‖elementaryTensorFunction F S g k t (diagonalHom F S (m : F))‖) := by
  rw [elementary_eq_tensor]
  have htest (v : S) := ScaleShift.local_ball_test F v.val (k v)
    (PoissonFinite.diagonal F S (t : F) v)
  have hs := summable_norm_tensorFunction_lattice F S g _
    (fun v => (htest v).1) (fun v => (htest v).2) 1 one_ne_zero
  exact (ScaleShift.diagonalLatticeEquiv F S).summable_iff.mpr hs

theorem summable_norm_fourierIntegral_elementaryTensorFunction
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (hS : ContainsDifferent F S)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure] (hnorm : LocalNormalization F S μ)
    (g : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (t : sIntegerRing F S) :
    Summable (fun h : sIntegerRing F S =>
      ‖fourierIntegral F S (fun v => localFiniteCharacter F v.val) μ
        (elementaryTensorFunction F S g k t) (diagonalHom F S (h : F))‖) := by
  rw [elementary_eq_tensor]
  have htest (v : S) := ScaleShift.local_ball_test F v.val (k v)
    (PoissonFinite.diagonal F S (t : F) v)
  have hs := summable_norm_fourierIntegral_tensorFunction_lattice F S _ μ
    (fun v => continuous_localFiniteCharacter F v.val)
    (ScaleShift.traceConductor_nontrivial F S _ (canonical_conductor F S))
    g _ (fun v => (htest v).1) (fun v => (htest v).2) (1 : F) one_ne_zero
  rw [inv_one] at hs
  exact (ScaleShift.diagonalLatticeEquiv F S).summable_iff.mpr hs

set_option backward.isDefEq.respectTransparency false in
private theorem canonical_diagonal_phase (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (hS : ContainsDifferent F S)
    (r : sIntegerRing F S) :
    ScaleShift.rawPhase F S (fun v => localFiniteCharacter F v.val)
      (diagonalHom F S (r : F)) (diagonalHom F S 1) = 1 := by
  have h := congrArg (fun z : Circle => (z : ℂ))
    (sLocalTraceCharacter_sIntegerDiagonal_eq_one F S hS r)
  have ha : (∏ v : InfinitePlace F, (archTraceCharacter v
      (algebraMap F v.Completion (r : F)) : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F (PoissonArch.minkowskiEmbedding F r)
          (PoissonArch.minkowskiEmbedding F 1) : ℂ)) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace F => v.IsReal)]
    let he : {v : InfinitePlace F // ¬v.IsReal} ≃ {v : InfinitePlace F // v.IsComplex} :=
      Equiv.subtypeEquivRight (fun v => InfinitePlace.not_isReal_iff_isComplex)
    rw [← he.symm.prod_comp (fun v : {v : InfinitePlace F // ¬v.IsReal} =>
      (archTraceCharacter v.val (algebraMap F v.val.Completion (r : F)) : ℂ))]
    have hr (v : {v : InfinitePlace F // v.IsReal}) :
        (archTraceCharacter v.val (algebraMap F v.val.Completion (r : F)) : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (InfinitePlace.embedding_of_isReal v.property (r : F) : ℂ)) := by
      change (Circle.exp (2 * Real.pi * archTrace v.val
        (algebraMap F v.val.Completion (r : F))) : ℂ) = _
      rw [archTrace_of_isReal _ v.property]
      have hx : algebraMap F v.val.Completion (r : F) =
        ((WithAbs.equiv v.val.1).symm (r : F) : v.val.Completion) :=
          InfiniteAdeleRing.algebraMap_apply F (r : F) v.val
      rw [hx]
      simp only [Circle.coe_exp, InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
        InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]
      congr 1
      push_cast
      ring
    have hc (v : {v : InfinitePlace F // v.IsComplex}) :
        (archTraceCharacter (he.symm v).val
          (algebraMap F (he.symm v).val.Completion (r : F)) : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 * (v.val.embedding (r : F)).re : ℂ)) := by
      have hv : (he.symm v).val = v.val := rfl
      change (archTraceCharacter v.val (algebraMap F v.val.Completion (r : F)) : ℂ) = _
      rw [show algebraMap F v.val.Completion (r : F) =
          ((WithAbs.equiv v.val.1).symm (r : F) : v.val.Completion) from
          InfiniteAdeleRing.algebraMap_apply F (r : F) v.val]
      simp [archTraceCharacter_of_isComplex _ v.property, Circle.coe_exp]
      ring_nf
    simp_rw [hr, hc]
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp [PoissonArch.tracePairing, PoissonArch.minkowskiEmbedding, mixedEmbedding,
      Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  simp only [sLocalTraceCharacter_apply, sIntegerDiagonal_apply,
    sLocalDiagonal_infinite, sLocalDiagonal_finite] at h
  change Circle.coeHom ((∏ v : InfinitePlace F, archTraceCharacter v
      (algebraMap F v.Completion (r : F))) *
    ∏ v : S, localFiniteCharacter F v.val (algebraMap F (v.val.adicCompletion F) (r : F))) = 1 at h
  simp only [map_mul, map_prod, map_one, Circle.coeHom_apply] at h
  rw [ha] at h
  have hf (v : S) : FinitePlace.embedding v.val (r : F) =
      algebraMap F (v.val.adicCompletion F) (r : F) := rfl
  simpa [ScaleShift.rawPhase, diagonalHom, PoissonFinite.diagonal,
    PoissonArch.minkowskiEmbedding, hf] using h

theorem poisson_elementaryTensorFunction
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (hS : ContainsDifferent F S)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure] (hnorm : LocalNormalization F S μ)
    (g : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (t : sIntegerRing F S) :
    (∑' m : sIntegerRing F S,
      elementaryTensorFunction F S g k t (diagonalHom F S (m : F))) =
    ∑' h : sIntegerRing F S,
      fourierIntegral F S (fun v => localFiniteCharacter F v.val) μ
        (elementaryTensorFunction F S g k t) (diagonalHom F S (h : F)) := by
  rw [elementary_eq_tensor]
  have hp := ScaleShift.centered_ball_poisson F S hS _ μ
    (canonical_conductor F S) hnorm (canonical_diagonal_phase F S hS) g k t
  rw [← (ScaleShift.diagonalLatticeEquiv F S).tsum_eq,
    ← (ScaleShift.diagonalLatticeEquiv F S).tsum_eq] at hp
  exact hp

end DedekindZetaZeroFree.PoissonS

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SIntegers.TraceAnnihilator
section








noncomputable section

open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree

section Helpers

open scoped Classical NumberField nonZeroDivisors Topology

set_option backward.isDefEq.respectTransparency false

private theorem sAnnihilator_arch_pairing (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (x y : InfiniteAdeleRing F) :
    sLocalTraceCharacter F S ((x * y, 0) : SLocalProduct F S) =
      Circle.exp (2 * Real.pi * KPArchTrace.infiniteTracePairing F x y) := by
  have hp : KPArchTrace.infiniteTracePairing F x y =
      ∑ w : InfinitePlace F, archTrace w (x w * y w) := by
    unfold KPArchTrace.infiniteTracePairing KPArchTrace.infiniteToSpace
    rw [PoissonArch.tracePairing]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply F x,
      InfiniteAdeleRing.ringEquiv_mixedSpace_apply F y]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace F => w.IsReal)
      (fun w => archTrace w (x w * y w))]
    congr 1
    · apply Finset.sum_congr rfl
      intro v _
      simp only [archTrace_of_isReal v.1 v.2, map_mul]
      rfl
    · rw [← Fintype.sum_equiv
        (Equiv.subtypeEquivRight (fun v => (InfinitePlace.not_isReal_iff_isComplex).symm))
        (fun v : {v : InfinitePlace F // v.IsComplex} => archTrace v.1 (x v.1 * y v.1))
        (fun v : {v : InfinitePlace F // ¬ v.IsReal} => archTrace v.1 (x v.1 * y v.1))
        (fun _ => rfl)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      simp only [archTrace_of_isComplex v.1 v.2, map_mul]
      rfl
  have hprod : ∀ (s : Finset (InfinitePlace F)) (f : InfinitePlace F → ℝ),
      Circle.exp (∑ w ∈ s, f w) = ∏ w ∈ s, Circle.exp (f w) := by
    intro s
    induction s using Finset.induction with
    | empty => intro f; simp
    | insert a s ha ih =>
        intro f
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]
  rw [hp, sLocalTraceCharacter_apply, Finset.mul_sum, hprod]
  have hf : (∏ v : S, localFiniteCharacter F v.val ((0 : PoissonSFiniteDensity.Space F S) v)) = 1 := by
    apply Finset.prod_eq_one
    intro v _
    exact (localFiniteCharacter F v.val).map_zero_eq_one
  rw [hf, mul_one]
  apply Finset.prod_congr rfl
  intro v _
  rfl

private theorem sAnnihilator_arch_rational (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : PoissonS.ContainsDifferent F S)
    (y : SLocalProduct F S)
    (hy : ∀ m : sIntegerRing F S,
      sLocalTraceCharacter F S (y * sIntegerDiagonal F S m) = 1) :
    ∃ n : sIntegerRing F S,
      y.1 = (sIntegerDiagonal F S n).1 := by
  have hb : ∀ v : S, ∃ k : ℤ, ∀ a ∈ PoissonSLocalBalls.ball F v.val k,
      localFiniteCharacter F v.val (y.2 v * a) = 1 := by
    intro v
    have hl := (isLocallyConstant_localFiniteCharacter F v.val).comp_continuous
      (continuous_const.mul continuous_id : Continuous (fun a : v.val.adicCompletion F => y.2 v * a))
    have hn : {a : v.val.adicCompletion F | localFiniteCharacter F v.val (y.2 v * a) = 1} ∈
        nhds (0 : v.val.adicCompletion F) :=
      (hl.isOpen_fiber 1).mem_nhds (by simp)
    obtain ⟨k, hk⟩ := PoissonSLocalBalls.exists_ball_subset F v.val hn
    exact ⟨k, fun a ha => hk ha⟩
  choose k hk using hb
  let I := PoissonS.ballFractionalIdeal F S k
  let χ : AddChar (InfiniteAdeleRing F) Circle :=
    (sLocalTraceCharacter F S).compAddMonoidHom
      { toFun := fun x => (y.1 * x, 0)
        map_zero' := by simp
        map_add' := by intros; simp [mul_add] }
  have hc : Continuous χ := (continuous_sLocalTraceCharacter F S).comp
    ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hχ : ∀ x, χ x = Circle.exp
      (2 * Real.pi * KPArchTrace.infiniteTracePairing F x y.1) := by
    intro x
    change sLocalTraceCharacter F S (y.1 * x, 0) = _
    rw [mul_comm]
    exact sAnnihilator_arch_pairing F S x y.1
  have hIχ : ∀ a : F, a ∈ I → χ (algebraMap F (InfiniteAdeleRing F) a) = 1 := by
    intro a ha
    have haR := PoissonS.ScaleShift.ballFractionalIdeal_le_sIntegers F S k ha
    let m : sIntegerRing F S := ⟨a, haR⟩
    have hm : PoissonFinite.diagonal F S a ∈ PoissonS.finiteBall F S k :=
      (PoissonS.ScaleShift.finiteBall_diagonal_mem F S k m).mpr ha
    have hf : sLocalTraceCharacter F S
        ((0, y.2 * (sIntegerDiagonal F S m).2) : SLocalProduct F S) = 1 := by
      rw [sLocalTraceCharacter_apply]
      have hz : (∏ v : InfinitePlace F, archTraceCharacter v ((0 : InfiniteAdeleRing F) v)) = 1 := by
        apply Finset.prod_eq_one
        intro v _
        change archTraceCharacter v 0 = 1
        simp
      rw [hz, one_mul]
      apply Finset.prod_eq_one
      intro v _
      apply hk v
      change ((sIntegerDiagonal F S m).2 v) ∈
        (PoissonSLocalBalls.ball F v.val (k v) : Set (v.val.adicCompletion F))
      rw [PoissonSLocalBalls.ball_eq_normBall]
      exact hm v
    have hh := hy m
    have hd : y * sIntegerDiagonal F S m =
        (y.1 * (sIntegerDiagonal F S m).1, 0) +
          (0, y.2 * (sIntegerDiagonal F S m).2) := by
      apply Prod.ext <;> simp
    rw [hd, AddChar.map_add_eq_mul, hf, mul_one] at hh
    exact hh
  obtain ⟨n, hn, he⟩ := KPArchTrace.infinite_character_parameter_mem_inverseDifferent F I
    (PoissonS.ballFractionalIdeal_ne_zero F S k) χ hc y.1 hχ hIχ
  have hn' : n ∈ PoissonS.dualBallFractionalIdeal F S k := by
    simpa only [SetLike.mem_coe, PoissonS.dualBallFractionalIdeal, KPArchTrace.inverseDifferent,
      PoissonArch.codifferentIdeal_eq_inv_different, I] using hn
  refine ⟨⟨n, PoissonS.dualBallFractionalIdeal_subset_sIntegerRing F S hS k hn'⟩, ?_⟩
  exact he.symm

end Helpers



theorem sInteger_trace_annihilator (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (hS : ∀ v : HeightOneSpectrum (RingOfIntegers F),
      differentIdeal ℤ (RingOfIntegers F) ≤ v.asIdeal → v ∈ S)
    (y : SLocalProduct F S) :
    (∀ m : sIntegerRing F S,
      sLocalTraceCharacter F S (y * sIntegerDiagonal F S m) = 1) ↔
      ∃ n : sIntegerRing F S, y = sIntegerDiagonal F S n := by
  classical
  have hS' : localDifferentSupport F ⊆ (S : Set (HeightOneSpectrum (RingOfIntegers F))) :=
    fun v hv => hS v ((Ideal.dvd_iff_le).mp hv)
  constructor
  · intro h
    obtain ⟨n, hn⟩ := sAnnihilator_arch_rational F S hS' y h
    let z := y - sIntegerDiagonal F S n
    have hz : z.1 = 0 := by dsimp [z]; rw [hn, sub_self]
    have hdiag : ∀ m : sIntegerRing F S,
        sLocalTraceCharacter F S (z * sIntegerDiagonal F S m) = 1 := by
      intro m
      dsimp [z]
      rw [sub_mul, AddChar.map_sub_eq_div, h,
        sLocalTraceCharacter_sIntegerDiagonal_mul_eq_one F S hS' n m, div_self']
    have hf : ∀ a : PoissonSFiniteDensity.Space F S,
        sLocalTraceCharacter F S (0, z.2 * a) = 1 := by
      have heq : (fun a : PoissonSFiniteDensity.Space F S =>
          sLocalTraceCharacter F S (0, z.2 * a)) = (fun _ => 1) := by
        apply (PoissonSFiniteDensity.diagonal_denseRange F S).equalizer
          ((continuous_sLocalTraceCharacter F S).comp
            (continuous_const.prodMk (continuous_const.mul continuous_id))) continuous_const
        funext m
        have hh := hdiag m
        change sLocalTraceCharacter F S (z.1 * _, z.2 * _) = 1 at hh
        change sLocalTraceCharacter F S (0, z.2 * (sIntegerDiagonal F S m).2) = 1
        simpa only [hz, zero_mul] using hh
      exact congrFun heq
    have hzf : z.2 = 0 := by
      funext v
      apply (localFiniteCharacter_nondegenerate F v.val (z.2 v)).mp
      intro a
      have hh := hf (Pi.single v a)
      rw [sLocalTraceCharacter_apply] at hh
      have hzprod : (∏ w : InfinitePlace F, archTraceCharacter w ((0 : InfiniteAdeleRing F) w)) = 1 := by
        apply Finset.prod_eq_one
        intro w _
        change archTraceCharacter w 0 = 1
        simp
      rw [hzprod, one_mul] at hh
      have hsingle : z.2 * Pi.single v a = Pi.single v (z.2 v * a) :=
        (Pi.single_mul_right (i := v) (f := z.2) a).symm
      rw [hsingle] at hh
      have hp : (∏ w : S, localFiniteCharacter F w.val ((Pi.single v (z.2 v * a) : PoissonSFiniteDensity.Space F S) w)) =
          localFiniteCharacter F v.val (z.2 v * a) := by
        rw [Finset.prod_eq_single v]
        · rw [Pi.single_eq_same]
        · intro w _ hw
          rw [Pi.single_eq_of_ne hw]
          exact (localFiniteCharacter F w.val).map_zero_eq_one
        · simp
      rw [hp] at hh
      exact hh
    refine ⟨n, sub_eq_zero.mp ?_⟩
    exact Prod.ext hz hzf
  · rintro ⟨n, rfl⟩ m
    exact sLocalTraceCharacter_sIntegerDiagonal_mul_eq_one F S hS' n m

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SIntegers.TensorSummation
section







set_option maxHeartbeats 1000000

noncomputable section

open scoped Classical SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS

local instance baseCompletionMeasurable (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance baseCompletionBorel (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private lemma indicator_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    (A : ∀ i, Set (α i)) (z : ∀ i, α i) :
    (Set.pi Set.univ A).indicator (fun _ => (1 : ℂ)) z =
      ∏ i, (A i).indicator (fun _ => (1 : ℂ)) (z i) := by
  by_cases h : ∀ i, z i ∈ A i
  · rw [Set.indicator_of_mem (by simpa [Set.mem_pi] using h), Finset.prod_eq_one]
    intro i _
    exact Set.indicator_of_mem (h i) _
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Set.indicator_of_notMem (by simpa [Set.mem_pi] using h)]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

private lemma ball_eq_finiteCompletionBall (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (k : ℤ) :
    PoissonSLocalBalls.ball F v k = finiteCompletionBall F v k := by
  ext x
  simp

private lemma localCosetIndicator_ball_eq (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (c : v.adicCompletion F) (k : ℤ) :
    localCosetIndicator F v c (PoissonSLocalBalls.ball F v k) =
      localCosetIndicator F v c (finiteCompletionBall F v k) := by
  unfold localCosetIndicator
  rw [ball_eq_finiteCompletionBall F v k]

private lemma elementaryTensorFunction_eq_tensor (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (fArch : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (t : sIntegerRing F S) :
    elementaryTensorFunction F S fArch k t =
      tensorFunction F S fArch (fun v : S =>
        localCosetIndicator F v.val (FinitePlace.embedding v.val (t : F))
          (finiteCompletionBall F v.val (k v))) := by
  funext x
  unfold elementaryTensorFunction tensorFunction
  congr 1
  rw [show ({z : PoissonFinite.Space F S |
        z - PoissonFinite.diagonal F S (t : F) ∈ finiteBall F S k}) =
      Set.pi Set.univ (fun v : S => {z : v.val.adicCompletion F |
        z - FinitePlace.embedding v.val (t : F) ∈
          PoissonSLocalBalls.ball F v.val (k v)}) from ?_]
  · rw [indicator_pi]
    apply Finset.prod_congr rfl
    intro v _
    change localCosetIndicator F v.val (FinitePlace.embedding v.val (t : F))
      (PoissonSLocalBalls.ball F v.val (k v)) (x.2 v) = _
    rw [localCosetIndicator_ball_eq F v.val (FinitePlace.embedding v.val (t : F)) (k v)]
  · ext z
    rw [PoissonSUniformBallPartition.finiteBall_eq_valuation_product]
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Pi.sub_apply,
      PoissonFinite.diagonal]

private lemma elementaryTensorFunction_integrable (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (fArch : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (t : sIntegerRing F S) :
    Integrable (elementaryTensorFunction F S fArch k t) (productMeasure F S μ) := by
  rw [elementaryTensorFunction_eq_tensor F S fArch k t]
  refine tensorFunction_integrable F S μ fArch _ (fun v => ?_) (fun v => ?_)
  · exact ((mem_localSchwartz F v.val _).mp
      (localCosetIndicator_ball_mem_localSchwartz F v.val
        (FinitePlace.embedding v.val (t : F)) (k v))).1
  · exact ((mem_localSchwartz F v.val _).mp
      (localCosetIndicator_ball_mem_localSchwartz F v.val
        (FinitePlace.embedding v.val (t : F)) (k v))).2

private lemma base_kernel_integrable
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    (f : Space F S → ℂ) (hf : Integrable f (productMeasure F S μ))
    (y : Space F S) :
    Integrable (fun x => f x *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
      ∏ v : S, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ))
      (productMeasure F S μ) := by
  have hc : Continuous (fun x : Space F S =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
      ∏ v : S, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ)) := by
    apply Continuous.mul
    · unfold PoissonArch.tracePairing
      fun_prop
    · apply continuous_finsetProd
      intro v hv
      exact continuous_subtype_val.comp ((continuous_localFiniteCharacter F v.val).comp
        ((continuous_apply v).comp continuous_snd |>.neg.mul continuous_const))
  have hn (x : Space F S) :
      ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
        ∏ v : S, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ)‖ = 1 := by
    rw [norm_mul]
    rw [show (-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ) =
        ((-2 * Real.pi * PoissonArch.tracePairing F x.1 y.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
    exact Finset.prod_eq_one fun v _ => Circle.norm_coe _
  simpa only [mul_assoc] using hf.mul_bdd hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => (hn x).le))

theorem poisson_sum_tensorFunction
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (hS : ContainsDifferent F S)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (hnorm : LocalNormalization F S μ)
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) :
    let f := tensorFunction F S fArch φ
    let fHat := fourierIntegral F S (fun v => localFiniteCharacter F v.val) μ f
    Summable (fun m : sIntegerRing F S => ‖f (diagonalHom F S (m : F))‖) ∧
      Summable (fun h : sIntegerRing F S => ‖fHat (diagonalHom F S (h : F))‖) ∧
      (∑' m : sIntegerRing F S, f (diagonalHom F S (m : F))) =
        ∑' h : sIntegerRing F S, fHat (diagonalHom F S (h : F)) := by
  dsimp only
  obtain ⟨k, n, t, c, _, hpartition, _⟩ :=
    PoissonSUniformBallPartition.exists_uniform_ball_partition F S φ hlocal hsupport
  let G : Fin n → Space F S → ℂ := fun j => elementaryTensorFunction F S fArch k (t j)
  let H : Fin n → Space F S → ℂ := fun j =>
    fourierIntegral F S (fun v => localFiniteCharacter F v.val) μ (G j)
  have hf (x : Space F S) : tensorFunction F S fArch φ x =
      ∑ j : Fin n, c j * G j x := by
    unfold tensorFunction
    rw [hpartition x.2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [G, elementaryTensorFunction, PoissonSUniformBallPartition.coset]
    ring
  have hhat (y : Space F S) :
      fourierIntegral F S (fun v => localFiniteCharacter F v.val) μ
        (tensorFunction F S fArch φ) y = ∑ j : Fin n, c j * H j y := by
    unfold fourierIntegral
    simp_rw [hf, Finset.sum_mul]
    have hi (j : Fin n) : Integrable (fun x : Space F S => c j * G j x *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
        ∏ v : S, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ))
        (productMeasure F S μ) := by
      simpa only [mul_assoc] using
        (base_kernel_integrable F S μ (G j)
          (elementaryTensorFunction_integrable F S μ fArch k (t j)) y).const_mul (c j)
    rw [integral_finsetSum _ (fun j _ => hi j)]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [mul_assoc, integral_const_mul]
    simp only [H, fourierIntegral, mul_assoc]
  have hg (j : Fin n) : Summable (fun m : sIntegerRing F S =>
      c j * G j (diagonalHom F S (m : F))) :=
    (summable_norm_elementaryTensorFunction F S hS fArch k (t j)).of_norm.mul_left (c j)
  have hh (j : Fin n) : Summable (fun m : sIntegerRing F S =>
      c j * H j (diagonalHom F S (m : F))) :=
    (summable_norm_fourierIntegral_elementaryTensorFunction F S hS μ hnorm
      fArch k (t j)).of_norm.mul_left (c j)
  have hgf : Summable (fun m : sIntegerRing F S =>
      tensorFunction F S fArch φ (diagonalHom F S (m : F))) := by
    simp_rw [hf]
    exact summable_sum (fun j _ => hg j)
  have hhf : Summable (fun m : sIntegerRing F S =>
      fourierIntegral F S (fun v => localFiniteCharacter F v.val) μ
        (tensorFunction F S fArch φ) (diagonalHom F S (m : F))) := by
    simp_rw [hhat]
    exact summable_sum (fun j _ => hh j)
  refine ⟨hgf.norm, hhf.norm, ?_⟩
  simp_rw [hf, hhat]
  rw [Summable.tsum_finsetSum (fun j _ => hg j),
    Summable.tsum_finsetSum (fun j _ => hh j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [tsum_mul_left, tsum_mul_left]
  congr 1
  exact poisson_elementaryTensorFunction F S hS μ hnorm fArch k (t j)

end DedekindZetaZeroFree.PoissonS

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.ArchimedeanTraceInversion
section







noncomputable section

namespace DedekindZetaZeroFree
namespace ArchSelfDual

open MeasureTheory NumberField
open scoped Classical ENNReal NNReal FourierTransform SchwartzMap

def realMeasure : Measure ℝ := volume

def complexMeasure : Measure ℂ := (2 : ℝ≥0∞) • volume

def realFourier (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (((-2 * Real.pi * (x * y) : ℝ) : ℂ) * Complex.I)
    ∂realMeasure

theorem complexTraceFourier_eq_integral (f : ℂ → ℂ) (y : ℂ) :
    complexTraceFourier f y =
      ∫ z : ℂ, f z * Complex.exp (((-4 * Real.pi * (z * y).re : ℝ) : ℂ) * Complex.I)
        ∂complexMeasure := by
  simp [complexTraceFourier, complexMeasure, integral_smul_measure, smul_eq_mul]

private theorem realFourier_eq_fourier (f : ℝ → ℂ) :
    realFourier f = FourierTransform.fourier f := by
  funext y
  rw [Real.fourier_eq']
  simp [realFourier, realMeasure, real_inner_comm, mul_comm]

theorem realFourier_schwartz (f : SchwartzMap ℝ ℂ) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ y : ℝ, g y = realFourier f y := by
  refine ⟨FourierTransform.fourier f, ?_⟩
  intro y
  rw [realFourier_eq_fourier]
  rfl

def complexJ : ℂ ≃L[ℝ] ℂ :=
  Complex.conjLIE.toContinuousLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℝ ℂ 2 (by norm_num)).toContinuousLinearEquiv

private theorem complexJ_apply (z : ℂ) : complexJ z = 2 * (starRingEnd ℂ) z := by
  simp [complexJ, Complex.conjLIE_apply, Complex.real_smul]

theorem complexTraceFourier_schwartz (f : SchwartzMap ℂ ℂ) :
    ∃ g : SchwartzMap ℂ ℂ, ∀ y : ℂ, g y = complexTraceFourier f y := by
  refine ⟨(2 : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexJ
    (FourierTransform.fourier f), ?_⟩
  intro y
  simp only [SchwartzMap.smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, complexJ_apply, SchwartzMap.fourier_coe, smul_eq_mul,
    complexTraceFourier_eq_fourier]

instance completionMeasurableSpace {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) : MeasurableSpace v.Completion := borel _

instance completionBorelSpace {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) : BorelSpace v.Completion := ⟨rfl⟩

instance infiniteMeasurableSpace (F : Type*) [Field F] [NumberField F] :
    MeasurableSpace (InfiniteAdeleRing F) :=
  inferInstanceAs (MeasurableSpace ((v : InfinitePlace F) → v.Completion))

instance instSigmaFiniteTraceInversionRealMeasure : SigmaFinite realMeasure := inferInstanceAs (SigmaFinite (volume : Measure ℝ))

instance instSigmaFiniteTraceInversionComplexMeasure : SigmaFinite complexMeasure := by
  change SigmaFinite ((2 : ℝ≥0) • (volume : Measure ℂ))
  infer_instance

public theorem pi_complexMeasure_eq_smul_volume (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι => complexMeasure) =
      (2 : ℝ≥0∞) ^ Fintype.card ι • (volume : Measure (ι → ℂ)) := by
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul, volume_pi, Measure.pi_pi,
    complexMeasure]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

end ArchSelfDual
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspCrossSections.HorizontalAveraging
section






noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

theorem horizontal_average_continuous_invariant
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ)
    (hf : Continuous (fun x : KPCuspCharts.Cross F =>
      f (QuotientAddGroup.mk x.1) x.2))
    (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      f (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        f (QuotientAddGroup.mk x.1) x.2) :
    Continuous (fun x : KPCuspCharts.Cross F => ∫ z, f z x.2 ∂μ) ∧
      (∀ (s : S) (x : KPCuspCharts.Cross F),
        (∫ z, f z (G.crossAction s x).2 ∂μ) = ∫ z, f z x.2 ∂μ) := by
  letI := hμ
  letI := hprob
  obtain ⟨hd, _⟩ := G.lattice
  letI := hd
  have hle : KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ) ≤
      KPCuspCharts.translationLattice F D.L := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨a, ha.1, rfl⟩
  letI : DiscreteTopology (KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule :=
    DiscreteTopology.of_subset hd hle
  letI : DiscreteTopology (KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice S D ρ)) :=
    ‹DiscreteTopology (KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule›
  letI : BorelSpace (KPCuspGenuineMonodromy.KernelTorus S D ρ) := inferInstance
  have hrel : ∀ x y : KPCuspCharts.Cross F,
      KPCuspCharts.crossRelation F S x y →
        f (QuotientAddGroup.mk x.1) x.2 = f (QuotientAddGroup.mk y.1) y.2 := by
    intro x y hxy
    change MulAction.orbitRel S _ (KPCuspCharts.toArch F (x, 0))
      (KPCuspCharts.toArch F (y, 0)) at hxy
    obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.mp ((MulAction.orbitRel_apply).mp hxy)
    obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
    change KPCuspSiegel.action F s.val (KPCuspCharts.toArch F (y, 0)) =
      KPCuspCharts.toArch F (x, 0) at hs
    rw [G.actual_action s A hA hc] at hs
    have hp := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective hs
    have hx : G.crossAction s y = x := by
      rw [G.crossAction_formula s A hA hc]
      exact congrArg Prod.fst hp
    rw [← hx]
    exact hinv s y
  let q : KPCuspCharts.CrossQuotient F S → ℝ :=
    Quotient.lift (fun x => f (QuotientAddGroup.mk x.1) x.2) hrel
  have hq : Continuous q := hf.quotient_lift _
  letI := G.compact_cross
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  have hbound : ∀ z b, ‖f z b‖ ≤ C := by
    intro z b
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact hC (Quotient.mk _ (y, b)) (Set.mem_univ _)
  have hmeas : ∀ b, Measurable (fun z => f z b) := by
    intro b
    apply measurable_from_quotient.mpr
    exact (hf.comp (continuous_id.prodMk continuous_const)).measurable
  constructor
  · apply continuous_of_dominated (bound := fun _ => C)
    · intro x
      exact (hmeas x.2).aestronglyMeasurable
    · intro x
      exact Filter.Eventually.of_forall fun z => hbound z x.2
    · exact integrable_const C
    · apply Filter.Eventually.of_forall
      intro z
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact (hf.comp (continuous_const.prodMk continuous_snd))
  · intro s x
    obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
    let R : F →+* KPCuspCharts.Horizontal F :=
      { toFun := KPCuspCharts.embedding F
        map_zero' := (KPCuspCharts.embedding F).map_zero
        map_add' := (KPCuspCharts.embedding F).map_add
        map_one' := by ext i; simp [KPCuspCharts.embedding]
        map_mul' := by intro a b; ext i; simp [KPCuspCharts.embedding] }
    let M : S → KPCuspGenuineMonodromy.KernelTorus S D ρ →+
        KPCuspGenuineMonodromy.KernelTorus S D ρ := fun t =>
      QuotientAddGroup.map _ _
        (AddMonoidHom.mulLeft (R ((D.ratio t : Fˣ) : F))) (by
          intro y hy
          obtain ⟨a, ha, rfl⟩ := hy
          exact ⟨((D.ratio t : Fˣ) : F) * a,
            KPCuspGenuineMonodromy.kernelLattice_stable S D ρ t ⟨a, ha⟩,
            R.map_mul _ _⟩)
    have hMmk (t : S) (y : KPCuspCharts.Horizontal F) :
        M t (QuotientAddGroup.mk y) =
          QuotientAddGroup.mk (R ((D.ratio t : Fˣ) : F) * y) := rfl
    have hMcont (t : S) : Continuous (M t) := by
      rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
      exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)
    have hMinv (t : S) (z : KPCuspGenuineMonodromy.KernelTorus S D ρ) :
        M t⁻¹ (M t z) = z := by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [hMmk, hMmk, ← mul_assoc, ← map_mul]
      simp
    have hMsurj (t : S) : Function.Surjective (M t) := by
      intro z
      refine ⟨M t⁻¹ z, ?_⟩
      simpa using hMinv t⁻¹ z
    letI : (Measure.map (M s) μ).IsAddHaarMeasure :=
      Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ (M s) (hMcont s) (hMsurj s)
    letI : IsProbabilityMeasure (Measure.map (M s) μ) :=
      inferInstance
    have hmap : Measure.map (M s) μ = μ :=
      Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
    let c : KPCuspGenuineMonodromy.KernelTorus S D ρ :=
      QuotientAddGroup.mk (R (A 0 1 / A 1 1))
    let e : KPCuspGenuineMonodromy.KernelTorus S D ρ ≃ₜ
        KPCuspGenuineMonodromy.KernelTorus S D ρ :=
      { toFun := fun z => M s z + c
        invFun := fun z => M s⁻¹ (z - c)
        left_inv := fun z => by simp only [add_sub_cancel_right]; exact hMinv s z
        right_inv := fun z => by
          have hi : M s (M s⁻¹ (z - c)) = z - c := by
            simpa using hMinv s⁻¹ (z - c)
          change M s (M s⁻¹ (z - c)) + c = z
          rw [hi, sub_add_cancel]
        continuous_toFun := (hMcont s).add continuous_const
        continuous_invFun := (hMcont s⁻¹).comp (continuous_id.sub continuous_const) }
    have hep : MeasurePreserving e μ μ :=
      (measurePreserving_add_right μ c).comp ⟨(hMcont s).measurable, hmap⟩
    have heq : ∀ z,
        f (e z) (G.crossAction s x).2 = f z x.2 := by
      intro z
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
      have hi := hinv s (y, x.2)
      rw [G.crossAction_formula s A hA hc] at hi ⊢
      change f (M s (QuotientAddGroup.mk y) + c)
        (x.2 + KPCuspLogShape.logarithm F hF D.E D.integralUnits
          (Additive.ofMul (D.ratio s))) = _
      rw [hMmk, ← QuotientAddGroup.mk_add]
      exact hi
    calc
      (∫ z, f z (G.crossAction s x).2 ∂μ) =
          ∫ z, f (e z) (G.crossAction s x).2 ∂μ :=
        (hep.integral_comp e.toMeasurableEquiv.measurableEmbedding _).symm
      _ = ∫ z, f z x.2 ∂μ := integral_congr_ae (Filter.Eventually.of_forall heq)

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspCrossSections.MeanZeroIntegration
section






section

noncomputable section
open MeasureTheory
open scoped Classical
namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.ActualDomain
variable {F : Type} [Field F] [NumberField F]
 {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
 {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}

theorem finiteMeasure (G : KPCuspCharts.ChartOutput F hF S D) :
    IsFiniteMeasure ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := by
  constructor
  letI := G.finite_sectionMeasure
  have h := measure_lt_top G.sectionMeasure Set.univ
  rw [G.sectionMeasure_formula,
    Measure.map_apply measurable_quotient_mk'' MeasurableSet.univ] at h
  simpa using h

theorem bounded (G : KPCuspCharts.ChartOutput F hF S D)
    (f : KPCuspCharts.Cross F → ℝ) (hf : Continuous f)
    (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F), f (G.crossAction s x) = f x) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  have hrel : ∀ x y, KPCuspCharts.crossRelation F S x y → f x = f y := by
    intro x y hxy
    change MulAction.orbitRel S _ (KPCuspCharts.toArch F (x, 0))
      (KPCuspCharts.toArch F (y, 0)) at hxy
    obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.mp ((MulAction.orbitRel_apply).mp hxy)
    obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
    change KPCuspSiegel.action F s.val (KPCuspCharts.toArch F (y, 0)) =
      KPCuspCharts.toArch F (x, 0) at hs
    rw [G.actual_action s A hA hc] at hs
    have hp := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective hs
    have hx : G.crossAction s y = x := by
      rw [G.crossAction_formula s A hA hc]
      exact congrArg Prod.fst hp
    rw [← hx]
    exact hinv s y
  let q : KPCuspCharts.CrossQuotient F S → ℝ := Quotient.lift f hrel
  have hq : Continuous q := hf.quotient_lift _
  letI := G.compact_cross
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  exact ⟨C, fun x => hC (Quotient.mk _ x) (Set.mem_univ _)⟩

theorem integrable (G : KPCuspCharts.ChartOutput F hF S D)
    (f : KPCuspCharts.Cross F → ℝ) (hf : Continuous f)
    (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F), f (G.crossAction s x) = f x)
    (ν : Measure (KPCuspCharts.Cross F)) [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨C, hC⟩ := bounded G f hf hinv
  exact ⟨hf.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hC)⟩

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.ActualDomain

end

end

section
noncomputable section
open MeasureTheory
open scoped Classical ENNReal Pointwise
namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection
variable {F : Type} [Field F] [NumberField F]
 {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
 {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}

theorem actual_rectangle_integral_comparison (G : KPCuspCharts.ChartOutput F hF S D)
 (A : Set (KPCuspCharts.Horizontal F)) (B : Set (KPCuspCharts.Shape F))
 (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
 (hBm : MeasurableSet B) (hBb : Bornology.IsBounded B)
 (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
   y + KPCuspCharts.embedding F l.val ∈ A)
 (hB : ∀ b : KPCuspCharts.Shape F, ∃! v : KPCuspLogShape.logLattice F hF D.E D.integralUnits,
   b + v.val ∈ B)
 (f : KPCuspCharts.Cross F → ℝ) (hf : Continuous f)
 (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F), f (G.crossAction s x) = f x) :
 (∫ x in A ×ˢ B, f x ∂volume.prod G.shapeMeasure) =
 (Nat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ) *
 (∫ x in G.fundamentalDomain, f x ∂volume.prod G.shapeMeasure) := by
 letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
 letI : Encodable F := Encodable.ofCountable F
 letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
 letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
 letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
 letI := KPCuspCharts.homeomorphAction G.crossAction
 letI : MeasurableConstSMul S (KPCuspCharts.Cross F) :=
   ⟨fun s => (G.crossAction s).continuous.measurable⟩
 letI := G.haar_shapeMeasure
 letI := G.finite_isotropy
 letI : SMulInvariantMeasure S (KPCuspCharts.Cross F) (volume.prod G.shapeMeasure) :=
   ⟨fun s U hU => by
     have hm := congrArg (fun ν : Measure (KPCuspCharts.Cross F) => ν U) (G.measure_invariant s)
     rw [Measure.map_apply (G.crossAction s).continuous.measurable hU] at hm
     exact hm⟩
 letI := ActualDomain.finiteMeasure G
 letI : IsFiniteMeasure ((volume.prod G.shapeMeasure).restrict (A ×ˢ B)) := by
   constructor
   rw [Measure.restrict_apply MeasurableSet.univ]
   simp only [Set.univ_inter]
   rw [Measure.prod_prod A B]
   exact ENNReal.mul_lt_top hAb.measure_lt_top hBb.measure_lt_top
 have hc : (ENat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ≥0∞) =
     (Nat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ≥0∞) := by
   simp [ENat.card_eq_coe_natCard]
 have heq := OrbitMultiplicity.integral_comparison (volume.prod G.shapeMeasure)
   G.isFundamentalDomain (hAm.prod hBm)
   (Nat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits)) (by simp)
   (Filter.Eventually.of_forall fun x => (rectangle_orbit_multiplicity G A hA B hB x).trans hc)
   f hinv (ActualDomain.integrable G f hf hinv _) (ActualDomain.integrable G f hf hinv _)
 simpa using heq
end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.HorizontalFD

variable {X Y : Type*} [AddCommGroup X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
  {L : AddSubgroup X} [Countable L] [T2Space (X ⧸ L)]
  [SecondCountableTopology (X ⧸ L)]
  [MeasurableSpace Y]

theorem integral_lift_eq_zero
    (ν : Measure X) [ν.IsAddHaarMeasure] [ν.IsAddRightInvariant] [SigmaFinite ν]
    (μ : Measure (X ⧸ L)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {A : Set X} (hA : IsAddFundamentalDomain L.op A ν) (hAfin : ν A ≠ ⊤)
    (f : X ⧸ L → ℝ) (hf : AEStronglyMeasurable f μ) (hzero : ∫ z, f z ∂μ = 0) :
    (∫ x in A, f (QuotientAddGroup.mk x) ∂ν) = 0 := by
  let μ' : Measure (X ⧸ L) := ν A • μ
  letI : Measure.IsAddLeftInvariant μ' := inferInstanceAs (Measure.IsAddLeftInvariant (ν A • μ))
  letI : IsFiniteMeasure μ' := by
    dsimp [μ']
    exact ⟨by simp [hAfin.lt_top]⟩
  letI : HasAddFundamentalDomain L.op X ν := hA.hasAddFundamentalDomain ν
  letI : AddQuotientMeasureEqMeasurePreimage ν μ' :=
    leftInvariantIsAddQuotientMeasureEqMeasurePreimage ν (by
      rw [hA.covolume_eq_volume ν]
      simp [μ'])
  have hmp := measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage ν hA μ'
  have hm : AEStronglyMeasurable f μ' := hf.smul_measure (ν A)
  rw [← hmp.map_eq] at hm
  rw [← integral_map hmp.measurable.aemeasurable hm, hmp.map_eq]
  simp [μ', integral_smul_measure, hzero]

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.HorizontalFD

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical
namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

theorem full_torus_zero_mean_descent
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ)
    (hf : Continuous (fun x : KPCuspCharts.Cross F =>
      f (QuotientAddGroup.mk x.1) x.2))
    (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      f (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        f (QuotientAddGroup.mk x.1) x.2)
    (hzero : ∀ b : KPCuspCharts.Shape F, (∫ z, f z b ∂μ) = 0) :
    ∃ ν : Measure (KPCuspCharts.Torus F D.L),
      ν.IsAddHaarMeasure ∧ IsProbabilityMeasure ν ∧
      ∃ g : KPCuspCharts.Torus F D.L → KPCuspCharts.Shape F → ℝ,
        Continuous (fun x : KPCuspCharts.Cross F =>
          g (QuotientAddGroup.mk x.1) x.2) ∧
        (∀ x b, g (QuotientAddGroup.mk x) b = f (QuotientAddGroup.mk x) b) ∧
        (∀ b, AEStronglyMeasurable (fun z => g z b) ν) ∧
        (∀ b, (∫ z, g z b ∂ν) = 0) := by
  letI := hμ
  letI := hprob
  obtain ⟨hd, _⟩ := G.lattice
  letI := hd
  letI : DiscreteTopology (KPCuspCharts.translationLattice F D.L) := hd
  have hle : KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ) ≤
      KPCuspCharts.translationLattice F D.L := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨a, ha.1, rfl⟩
  letI : DiscreteTopology (KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule :=
    DiscreteTopology.of_subset hd hle
  letI : DiscreteTopology (KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice S D ρ)) :=
    ‹DiscreteTopology (KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule›
  let q : KPCuspGenuineMonodromy.KernelTorus S D ρ →+ KPCuspCharts.Torus F D.L :=
    QuotientAddGroup.map _ _ (AddMonoidHom.id _) hle
  have hqmk (x : KPCuspCharts.Horizontal F) :
      q (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := rfl
  have hqc : Continuous q := by
    rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    exact QuotientAddGroup.continuous_mk
  have hqs : Function.Surjective q := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  let ν := Measure.map q μ
  letI : ν.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ q hqc hqs
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hrel (b : KPCuspCharts.Shape F) (x y : KPCuspCharts.Horizontal F)
      (hxy : QuotientAddGroup.leftRel (KPCuspCharts.translationLattice F D.L) x y) :
      f (QuotientAddGroup.mk x) b = f (QuotientAddGroup.mk y) b := by
    obtain ⟨a, ha, hea⟩ := (QuotientAddGroup.leftRel_apply.mp hxy)
    have hy : y = x + KPCuspCharts.embedding F a := by
      rw [hea]
      abel
    rw [hy]
    let l : D.L := ⟨a, ha⟩
    let s := D.inclusion (Multiplicative.ofAdd l)
    obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
    have h := G.actual_action s A hA hc ((x, b), 0)
    rw [G.unipotent_action l ((x, b), 0)] at h
    have hp := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective h
    have hs : G.crossAction s (x, b) = (x + KPCuspCharts.embedding F a, b) := by
      rw [G.crossAction_formula s A hA hc]
      exact (congrArg Prod.fst hp).symm
    have hh := hinv s (x, b)
    rw [hs] at hh
    exact hh.symm
  let g : KPCuspCharts.Torus F D.L → KPCuspCharts.Shape F → ℝ :=
    fun z b => Quotient.lift (fun x => f (QuotientAddGroup.mk x) b) (hrel b) z
  have hgmk (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) :
      g (QuotientAddGroup.mk x) b = f (QuotientAddGroup.mk x) b := rfl
  have hgq (z : KPCuspGenuineMonodromy.KernelTorus S D ρ) (b : KPCuspCharts.Shape F) :
      g (q z) b = f z b := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rfl
  have hgm (b : KPCuspCharts.Shape F) : Measurable (fun z => g z b) := by
    apply measurable_from_quotient.mpr
    exact (hf.comp (continuous_id.prodMk continuous_const)).measurable
  refine ⟨ν, inferInstance, inferInstance, g, ?_, hgmk, fun b => (hgm b).aestronglyMeasurable, ?_⟩
  · exact hf
  · intro b
    rw [integral_map hqc.measurable.aemeasurable (hgm b).aestronglyMeasurable]
    simpa only [hgq] using hzero b

theorem horizontal_exact_domain_integral_zero
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ)
    (hf : Continuous (fun x : KPCuspCharts.Cross F =>
      f (QuotientAddGroup.mk x.1) x.2))
    (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      f (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        f (QuotientAddGroup.mk x.1) x.2)
    (hzero : ∀ b : KPCuspCharts.Shape F, (∫ z, f z b ∂μ) = 0)
    {A : Set (KPCuspCharts.Horizontal F)} (hAm : MeasurableSet A)
    (hAb : Bornology.IsBounded A)
    (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
      y + KPCuspCharts.embedding F l.val ∈ A)
    (b : KPCuspCharts.Shape F) :
    (∫ y in A, f (QuotientAddGroup.mk y) b) = 0 := by
  obtain ⟨ν, hν, hνprob, g, _, hgmk, hgm, hgzero⟩ :=
    full_torus_zero_mean_descent G μ hμ hprob f hf hinv hzero
  letI := hν
  letI := hνprob
  obtain ⟨hd, _⟩ := G.lattice
  letI := hd
  letI : DiscreteTopology (KPCuspCharts.translationLattice F D.L) := hd
  have hinj : Function.Injective (KPCuspCharts.embedding F) := by
    intro a c hac
    have h0 := congrFun hac ⟨0, G.positive_dimension⟩
    exact (KPCusp.complexPlace F ⟨0, G.positive_dimension⟩).embedding.injective h0
  have htiling : ∀ y : KPCuspCharts.Horizontal F,
      ∃! l : (KPCuspCharts.translationLattice F D.L).op, l +ᵥ y ∈ A := by
    intro y
    obtain ⟨a, ha, hau⟩ := hA y
    let l : KPCuspCharts.translationLattice F D.L :=
      ⟨KPCuspCharts.embedding F a.val, ⟨a.val, a.property, rfl⟩⟩
    refine ⟨⟨AddOpposite.op l.val, l.property⟩, ?_, ?_⟩
    · exact ha
    · intro k hk
      obtain ⟨c, hc, hec⟩ := k.property
      have hkc : y + KPCuspCharts.embedding F c ∈ A := by
        change y + k.val.unop ∈ A at hk
        rwa [← hec] at hk
      have he := hau ⟨c, hc⟩ hkc
      apply Subtype.ext
      apply AddOpposite.unop_injective
      exact hec.symm.trans (congrArg (fun x : D.L => KPCuspCharts.embedding F x.val) he)
  have hfd : IsAddFundamentalDomain (KPCuspCharts.translationLattice F D.L).op A volume :=
    IsAddFundamentalDomain.mk' hAm.nullMeasurableSet htiling
  have hAfin : (volume : Measure (KPCuspCharts.Horizontal F)) A ≠ ⊤ :=
    hAb.measure_lt_top.ne
  letI : Countable (KPCuspCharts.translationLattice F D.L) :=
    countable_of_Lindelof_of_discrete
  have hz := HorizontalFD.integral_lift_eq_zero volume ν hfd hAfin (fun z => g z b)
    (hgm b) (hgzero b)
  simpa only [hgmk] using hz

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

theorem crossAction_inclusion
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (l : D.L) (x : KPCuspCharts.Cross F) :
    G.crossAction (D.inclusion (Multiplicative.ofAdd l)) x =
      (x.1 + KPCuspCharts.embedding F l.val, x.2) := by
  let s := D.inclusion (Multiplicative.ofAdd l)
  obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
  have h := G.actual_action s A hA hc (x, 0)
  rw [G.unipotent_action l (x, 0)] at h
  have hp := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective h
  rw [G.crossAction_formula s A hA hc]
  exact (congrArg Prod.fst hp).symm

theorem invariant_zero_mean_fiber_integral
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ)
    (hf : Continuous (fun x : KPCuspCharts.Cross F =>
      f (QuotientAddGroup.mk x.1) x.2))
    (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      f (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        f (QuotientAddGroup.mk x.1) x.2)
    (hzero : ∀ b : KPCuspCharts.Shape F, (∫ z, f z b ∂μ) = 0) :
    (∫ x : KPCuspCharts.Cross F, f (QuotientAddGroup.mk x.1) x.2
      ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) = 0 := by
  obtain ⟨A, B, hAm, hAb, hBm, hBb, hA, hB⟩ := actual_exact_comparison_rectangle G
  let k : KPCuspCharts.Cross F → ℝ := fun x => f (QuotientAddGroup.mk x.1) x.2
  have hkinv : ∀ (s : S) (x : KPCuspCharts.Cross F), k (G.crossAction s x) = k x := hinv
  letI := G.haar_shapeMeasure
  letI := G.finite_isotropy
  letI : IsFiniteMeasure ((volume.prod G.shapeMeasure).restrict (A ×ˢ B)) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp only [Set.univ_inter]
    rw [Measure.prod_prod A B]
    exact ENNReal.mul_lt_top hAb.measure_lt_top hBb.measure_lt_top
  have hkint := ActualDomain.integrable G k hf hkinv
    ((volume.prod G.shapeMeasure).restrict (A ×ˢ B))
  have hrect : (∫ x in A ×ˢ B, k x ∂volume.prod G.shapeMeasure) = 0 := by
    rw [← Measure.prod_restrict] at hkint ⊢
    rw [integral_prod_symm k hkint]
    have hz (b : KPCuspCharts.Shape F) : (∫ y in A, k (y, b)) = 0 :=
      horizontal_exact_domain_integral_zero G μ hμ hprob f hf hinv hzero hAm hAb hA b
    simp_rw [hz]
    simp
  have heq := actual_rectangle_integral_comparison G A B hAm hAb hBm hBb hA hB k hf hkinv
  have hcard : (Nat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos.ne' : Nat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) ≠ 0)
  exact (mul_eq_zero.mp (heq.symm.trans hrect)).resolve_left hcard

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspCrossSections.FiberIntegralComparison
section








noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

variable {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}

theorem continuous_invariant_cross_integrable
    (G : KPCuspCharts.ChartOutput F hF S D)
    (f : KPCuspCharts.Cross F → ℝ) (hf : Continuous f)
    (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F), f (G.crossAction s x) = f x) :
    Integrable f ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := by
  have hrel : ∀ x y : KPCuspCharts.Cross F,
      KPCuspCharts.crossRelation F S x y → f x = f y := by
    intro x y hxy
    change MulAction.orbitRel S _ (KPCuspCharts.toArch F (x, 0))
      (KPCuspCharts.toArch F (y, 0)) at hxy
    obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.mp ((MulAction.orbitRel_apply).mp hxy)
    obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
    change KPCuspSiegel.action F s.val (KPCuspCharts.toArch F (y, 0)) =
      KPCuspCharts.toArch F (x, 0) at hs
    rw [G.actual_action s A hA hc] at hs
    have hp := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective hs
    have hx : G.crossAction s y = x := by
      rw [G.crossAction_formula s A hA hc]
      exact congrArg Prod.fst hp
    rw [← hx]
    exact hinv s y
  let d : KPCuspCharts.CrossQuotient F S → ℝ := Quotient.lift f hrel
  have hd : Continuous d := hf.quotient_lift _
  letI := G.compact_cross
  letI := G.finite_sectionMeasure
  have hfinite : IsFiniteMeasure
      ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := by
    constructor
    have h := measure_lt_top G.sectionMeasure Set.univ
    rw [G.sectionMeasure_formula,
      Measure.map_apply measurable_quotient_mk'' MeasurableSet.univ] at h
    simpa using h
  letI := hfinite
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C) ?_⟩
  exact Filter.Eventually.of_forall fun x => hC (Quotient.mk _ x) (Set.mem_univ _)

theorem invariant_cross_section_bounded (G : KPCuspCharts.ChartOutput F hF S D)
    (f : KPCuspCharts.Cross F → ℝ) (hf : Continuous f)
    (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F), f (G.crossAction s x) = f x) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  have hrel : ∀ x y, KPCuspCharts.crossRelation F S x y → f x = f y := by
    intro x y hxy
    change MulAction.orbitRel S _ (KPCuspCharts.toArch F (x, 0))
      (KPCuspCharts.toArch F (y, 0)) at hxy
    obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.mp ((MulAction.orbitRel_apply).mp hxy)
    obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
    change KPCuspSiegel.action F s.val (KPCuspCharts.toArch F (y, 0)) =
      KPCuspCharts.toArch F (x, 0) at hs
    rw [G.actual_action s A hA hc] at hs
    have hp := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective hs
    have hx : G.crossAction s y = x := by
      rw [G.crossAction_formula s A hA hc]
      exact congrArg Prod.fst hp
    rw [← hx]
    exact hinv s y
  let q : KPCuspCharts.CrossQuotient F S → ℝ := Quotient.lift f hrel
  have hq : Continuous q := hf.quotient_lift _
  letI := G.compact_cross
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨C, fun x => ?_⟩
  exact
    hC (Quotient.mk (KPCuspCharts.crossRelation F S) x) (Set.mem_univ _)

theorem invariant_torus_slice_integrable
    {ρ : S →* rootsOfUnity 3 F}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ)) [IsFiniteMeasure μ]
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ)
    (hf : Continuous (fun x : KPCuspCharts.Cross F => f (QuotientAddGroup.mk x.1) x.2))
    (hinv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      f (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        f (QuotientAddGroup.mk x.1) x.2)
    (b : KPCuspCharts.Shape F) : Integrable (fun z => f z b) μ := by
  have hm : Measurable (fun z => f z b) := by
    apply measurable_from_quotient.mpr
    exact (hf.comp (continuous_id.prodMk continuous_const)).measurable
  obtain ⟨C, hC⟩ := invariant_cross_section_bounded G _ hf hinv
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C) ?_⟩
  apply Filter.Eventually.of_forall
  intro z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  exact hC (x, b)

theorem invariant_fiber_integral_comparison_of_horizontal_averaging
    {ρ : S →* rootsOfUnity 3 F}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ)) [IsFiniteMeasure μ]
    (haverage : ∀ (f : KPCuspGenuineMonodromy.KernelTorus S D ρ →
        KPCuspCharts.Shape F → ℝ),
      Continuous (fun x : KPCuspCharts.Cross F => f (QuotientAddGroup.mk x.1) x.2) →
      (∀ (s : S) (x : KPCuspCharts.Cross F),
        f (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
          f (QuotientAddGroup.mk x.1) x.2) →
      (∫ x : KPCuspCharts.Cross F, f (QuotientAddGroup.mk x.1) x.2
        ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) =
      ∫ x : KPCuspCharts.Cross F, (∫ z, f z x.2 ∂μ)
        ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain)
    (mass energy : KPCuspGenuineMonodromy.KernelTorus S D ρ →
      KPCuspCharts.Shape F → ℝ)
    (hmass : Continuous (fun x : KPCuspCharts.Cross F =>
      mass (QuotientAddGroup.mk x.1) x.2))
    (henergy : Continuous (fun x : KPCuspCharts.Cross F =>
      energy (QuotientAddGroup.mk x.1) x.2))
    (hmass_inv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      mass (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        mass (QuotientAddGroup.mk x.1) x.2)
    (henergy_inv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      energy (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        energy (QuotientAddGroup.mk x.1) x.2)
    (a : ℝ)
    (hfiber : ∀ b : KPCuspCharts.Shape F,
      a * (∫ z, mass z b ∂μ) ≤ ∫ z, energy z b ∂μ) :
    a * (∫ x : KPCuspCharts.Cross F, mass (QuotientAddGroup.mk x.1) x.2
      ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) ≤
    ∫ x : KPCuspCharts.Cross F, energy (QuotientAddGroup.mk x.1) x.2
      ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain := by
  let f := fun z b => energy z b - a * mass z b
  have hf : Continuous (fun x : KPCuspCharts.Cross F =>
      f (QuotientAddGroup.mk x.1) x.2) := henergy.sub (hmass.const_mul a)
  have hinv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      f (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        f (QuotientAddGroup.mk x.1) x.2 := by
    intro s x
    dsimp [f]
    rw [henergy_inv, hmass_inv]
  have havg := haverage f hf hinv
  have hnonneg : 0 ≤ ∫ x : KPCuspCharts.Cross F, (∫ z, f z x.2 ∂μ)
      ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain := by
    apply integral_nonneg
    intro x
    dsimp [f]
    rw [integral_sub (invariant_torus_slice_integrable G μ energy henergy henergy_inv x.2)
      ((invariant_torus_slice_integrable G μ mass hmass hmass_inv x.2).const_mul a),
      integral_const_mul]
    exact sub_nonneg.mpr (hfiber x.2)
  rw [← havg] at hnonneg
  dsimp [f] at hnonneg
  rw [integral_sub (continuous_invariant_cross_integrable G _ henergy henergy_inv)
    ((continuous_invariant_cross_integrable G _ hmass hmass_inv).const_mul a),
    integral_const_mul] at hnonneg
  exact sub_nonneg.mp hnonneg

theorem invariant_fiber_integral_comparison
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (mass energy : KPCuspGenuineMonodromy.KernelTorus S D ρ →
      KPCuspCharts.Shape F → ℝ)
    (hmass : Continuous (fun x : KPCuspCharts.Cross F =>
      mass (QuotientAddGroup.mk x.1) x.2))
    (henergy : Continuous (fun x : KPCuspCharts.Cross F =>
      energy (QuotientAddGroup.mk x.1) x.2))
    (hmass_inv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      mass (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        mass (QuotientAddGroup.mk x.1) x.2)
    (henergy_inv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      energy (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        energy (QuotientAddGroup.mk x.1) x.2)
    (a : ℝ)
    (hfiber : ∀ b : KPCuspCharts.Shape F,
      a * (∫ z, mass z b ∂μ) ≤ ∫ z, energy z b ∂μ) :
    a * (∫ x : KPCuspCharts.Cross F, mass (QuotientAddGroup.mk x.1) x.2
      ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) ≤
      ∫ x : KPCuspCharts.Cross F, energy (QuotientAddGroup.mk x.1) x.2
        ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain := by
  letI := hprob
  apply invariant_fiber_integral_comparison_of_horizontal_averaging G μ
    (mass := mass) (energy := energy) (a := a) _ hmass henergy hmass_inv henergy_inv hfiber
  intro f hf hinv
  obtain ⟨havg_cont, havg_inv⟩ :=
    horizontal_average_continuous_invariant G μ hμ hprob f hf hinv
  let avg : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ :=
    fun _ b => ∫ z, f z b ∂μ
  let residual := fun z b => f z b - avg z b
  have hres_cont : Continuous (fun x : KPCuspCharts.Cross F =>
      residual (QuotientAddGroup.mk x.1) x.2) := hf.sub havg_cont
  have havg_invariant : ∀ (s : S) (x : KPCuspCharts.Cross F),
      avg (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        avg (QuotientAddGroup.mk x.1) x.2 := havg_inv
  have hres_inv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      residual (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        residual (QuotientAddGroup.mk x.1) x.2 := by
    intro s x
    dsimp [residual]
    rw [hinv, havg_invariant]
  have hres_mean : ∀ b : KPCuspCharts.Shape F, (∫ z, residual z b ∂μ) = 0 := by
    intro b
    have hfint := invariant_torus_slice_integrable G μ f hf hinv b
    change (∫ z, f z b - (∫ w, f w b ∂μ) ∂μ) = 0
    rw [integral_sub hfint (integrable_const _)]
    simp
  have hvanish := invariant_zero_mean_fiber_integral G μ hμ hprob residual
    hres_cont hres_inv hres_mean
  have hfint := continuous_invariant_cross_integrable G _ hf hinv
  have havgint := continuous_invariant_cross_integrable G _ havg_cont havg_invariant
  change (∫ x : KPCuspCharts.Cross F,
    f (QuotientAddGroup.mk x.1) x.2 - avg (QuotientAddGroup.mk x.1) x.2
    ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) = 0 at hvanish
  rw [integral_sub hfint havgint] at hvanish
  exact sub_eq_zero.mp hvanish

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.KernelTorus.Parseval
section







section

noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.FullRealLatticeTorus

theorem exists_coordinates_and_characters
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c : E ≃ₗ[ℝ] H) (K : AddSubgroup H)
    (hlattice : ∃ hd : DiscreteTopology
      (K.toIntSubmodule.map (c.symm.toLinearMap.restrictScalars ℤ)),
      letI := hd;
      IsZLattice ℝ (K.toIntSubmodule.map (c.symm.toLinearMap.restrictScalars ℤ))) :
    ∃ e : (H ⧸ K) ≃ₜ+ UnitAddTorus (Fin (Module.finrank ℝ E)),
    ∃ n : PoissonArch.dualLattice
      (K.toIntSubmodule.map (c.symm.toLinearMap.restrictScalars ℤ)) ≃
        (Fin (Module.finrank ℝ E) → ℤ),
      ∀ (ξ : PoissonArch.dualLattice
        (K.toIntSubmodule.map (c.symm.toLinearMap.restrictScalars ℤ))) (y : H),
        Complex.exp ((2 * Real.pi * inner ℝ (ξ : E) (c.symm y) : ℝ) * Complex.I) =
          UnitAddTorus.mFourier (n ξ) (e (QuotientAddGroup.mk y)) := by
  classical
  obtain ⟨hd, hl⟩ := hlattice
  let L := K.toIntSubmodule.map (c.symm.toLinearMap.restrictScalars ℤ)
  letI : DiscreteTopology L := hd
  letI : IsZLattice ℝ L := hl
  letI := ZLattice.module_free ℝ L
  letI := ZLattice.module_finite ℝ L
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
      simp))
  let B := b.ofZLatticeBasis ℝ L
  letI : FiniteDimensional ℝ H := c.finiteDimensional
  let a := c.symm.trans B.equivFun
  let q : (Fin (Module.finrank ℝ E) → ℝ) →+ UnitAddTorus (Fin (Module.finrank ℝ E)) :=
    { toFun := fun x i => (x i : UnitAddCircle)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; exact AddCircle.coe_add _ _ _ }
  let f : H →+ UnitAddTorus (Fin (Module.finrank ℝ E)) := q.comp a.toAddHom
  have hq : Function.Surjective q := by
    intro t
    choose x hx using fun i => QuotientAddGroup.mk_surjective (t i)
    exact ⟨x, funext hx⟩
  have hf : Function.Surjective f := hq.comp a.surjective
  have hker : K = f.ker := by
    ext y
    change y ∈ K ↔ (fun i => (B.repr (c.symm y) i : UnitAddCircle)) = 0
    have hL : c.symm y ∈ L ↔ y ∈ K := by
      simp only [L, Submodule.mem_map, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe]
      change (∃ x, x ∈ K ∧ c.symm x = c.symm y) ↔ y ∈ K
      constructor
      · rintro ⟨x, hx, he⟩
        exact c.symm.injective he ▸ hx
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [← hL, ← b.ofZLatticeBasis_span ℝ]
    rw [B.mem_span_iff_repr_mem ℤ]
    simp only [funext_iff, Pi.zero_apply, AddCircle.coe_eq_zero_iff,
      Set.mem_range, Int.smul_one_eq_cast, Int.cast_eq, Int.cast_one]
    rfl
  let e₀ := QuotientAddGroup.liftEquiv K hf hker
  have hcont : Continuous e₀ := by
    apply (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr
    change Continuous f
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_apply i).comp a.toContinuousLinearEquiv.continuous)
  have hopen : IsOpenMap e₀ := by
    apply (QuotientAddGroup.isOpenQuotientMap_mk (N := K)).isOpenMap_iff.mpr
    change IsOpenMap f
    exact (IsOpenMap.piMap (fun i => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun i => QuotientAddGroup.mk_surjective)).comp
      a.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  let e : (H ⧸ K) ≃ₜ+ UnitAddTorus (Fin (Module.finrank ℝ E)) :=
    { e₀ with
      continuous_toFun := hcont
      continuous_invFun := (e₀.toEquiv.toHomeomorphOfContinuousOpen hcont hopen).continuous_invFun }
  refine ⟨e, (PoissonArch.dualVector_b L b).symm.toEquiv, ?_⟩
  intro ξ y
  let n := (PoissonArch.dualVector_b L b).symm ξ
  have hξ : PoissonArch.dualVector_b L b n = ξ :=
    (PoissonArch.dualVector_b L b).apply_symm_apply ξ
  have hi : inner ℝ (ξ : E) (c.symm y) =
      ∑ i, B.repr (c.symm y) i * (n i : ℝ) := by
    rw [← hξ, real_inner_comm]
    conv_lhs => rw [← B.sum_repr (c.symm y)]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
    change B.repr (c.symm y) i * inner ℝ (B i) (PoissonArch.dualVector_b L b n : E) = _
    rw [real_inner_comm]
    simpa only [B, Module.Basis.ofZLatticeBasis_apply] using
      congrArg (fun t : ℝ => B.repr (c.symm y) i * t)
        (PoissonArch.dualVector_b_inner_basis L b n i)
  change Complex.exp ((2 * Real.pi * inner ℝ (ξ : E) (c.symm y) : ℝ) * Complex.I) =
    UnitAddTorus.mFourier n (fun i => (B.repr (c.symm y) i : UnitAddCircle))
  rw [hi]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end DedekindZetaZeroFree.FullRealLatticeTorus

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.FullRealLatticeTorus

theorem hasSum_sq_coefficients_of_coordinates
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    {d : Type*} [Fintype d] {I : Type*}
    (e : G ≃ₜ+ UnitAddTorus d) (n : I ≃ (d → ℤ))
    (mode : I → G → ℂ)
    (hmode : ∀ ξ z, mode ξ z = UnitAddTorus.mFourier (n ξ) (e z))
    (μ : Measure G) (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : G → ℂ) (hf : Continuous f) :
    HasSum (fun ξ => ‖∫ z, star (mode ξ z) * f z ∂μ‖ ^ 2)
      (∫ z, ‖f z‖ ^ 2 ∂μ) := by
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  letI : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  letI := hμ
  letI := hprob
  have he : MeasurePreserving e μ volume :=
    AddMonoidHom.measurePreserving (f := e.toAddMonoidHom) e.continuous
      e.surjective (by simp)
  let g : C(UnitAddTorus d, ℂ) := ⟨f ∘ e.symm, hf.comp e.symm.continuous⟩
  have hcoeff (ξ : I) :
      (∫ z, star (mode ξ z) * f z ∂μ) = UnitAddTorus.mFourierCoeff g (n ξ) := by
    rw [UnitAddTorus.mFourierCoeff]
    rw [← he.integral_comp e.toHomeomorph.measurableEmbedding]
    simp [g, hmode, UnitAddTorus.mFourier_neg]
  have henergy : (∫ t, ‖(g.toLp 2 volume ℂ) t‖ ^ 2) = (∫ z, ‖f z‖ ^ 2 ∂μ) := by
    calc
      _ = ∫ t, ‖g t‖ ^ 2 := integral_congr_ae (by
        filter_upwards [g.coeFn_toLp (p := 2) volume (𝕜 := ℂ)] with t ht
        rw [ht])
      _ = _ := by
        rw [← he.integral_comp e.toHomeomorph.measurableEmbedding]
        simp [g]
  have hs := UnitAddTorus.hasSum_sq_mFourierCoeff (g.toLp 2 volume ℂ)
  simp only [UnitAddTorus.mFourierCoeff_toLp, henergy] at hs
  simpa only [Function.comp_def, ← hcoeff] using n.hasSum_iff.mpr hs

end DedekindZetaZeroFree.FullRealLatticeTorus

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.Fourier

variable {F : Type} [Field F] [NumberField F]

def coefficient
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (ξ : KPCuspFrequencyGap.Frequency S D ρ) : ℂ :=
  ∫ z, star (KPCuspFrequencyGap.torusMode S D ρ ξ z) * f z ∂μ

theorem kernel_torus_parseval
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (hlattice : ∃ hd : DiscreteTopology
      (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ),
      letI := hd; IsZLattice ℝ (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ))
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : Continuous f) :
    Summable (fun ξ => ‖coefficient S D ρ μ f ξ‖ ^ 2) ∧
      (∫ z, ‖f z‖ ^ 2 ∂μ) = ∑' ξ, ‖coefficient S D ρ μ f ξ‖ ^ 2 := by
  obtain ⟨e, n, hn⟩ := FullRealLatticeTorus.exists_coordinates_and_characters
    (KPCuspFrequencyGap.coordinates (KPCuspLogShape.dimension F))
    (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ))
    hlattice
  have hmode : ∀ (ξ : KPCuspFrequencyGap.Frequency S D ρ)
      (z : KPCuspGenuineMonodromy.KernelTorus S D ρ),
      KPCuspFrequencyGap.torusMode S D ρ ξ z =
        UnitAddTorus.mFourier (n ξ) (e z) := by
    intro ξ z
    induction z using Quotient.inductionOn with
    | h y => exact hn ξ y
  letI : T2Space (KPCuspGenuineMonodromy.KernelTorus S D ρ) :=
    e.toHomeomorph.symm.t2Space
  letI : BorelSpace (KPCuspGenuineMonodromy.KernelTorus S D ρ) :=
    AddCosetSpace.borelSpace
  have hs := FullRealLatticeTorus.hasSum_sq_coefficients_of_coordinates
    e n (KPCuspFrequencyGap.torusMode S D ρ) hmode μ hμ hprob f hf
  exact ⟨hs.summable, hs.tsum_eq.symm⟩

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.Fourier

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactTori.DirectionalDerivativeIntegral
section






noncomputable section
open MeasureTheory Topology Filter
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.PeriodicLiftHaar

theorem integral_fderiv_eq_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (K : AddSubgroup H)
    (μ : Measure (H ⧸ K)) (hμ : μ.IsAddHaarMeasure)
    (hprob : IsProbabilityMeasure μ) (f : H ⧸ K → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun y : H => f (QuotientAddGroup.mk y)))
    (w : H) :
    (∫ z, fderiv ℝ (fun y : H => f (QuotientAddGroup.mk y))
      (Quotient.out z) w ∂μ) = 0 := by
  letI := hμ
  letI := hprob
  letI : OpensMeasurableSpace (H ⧸ K) :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun s hs =>
      measurableSet_quotient.mpr
        ((QuotientAddGroup.continuous_mk (N := K)).isOpen_preimage s hs).measurableSet
  have htrans (a : H ⧸ K) : Measurable (fun x : H ⧸ K => a + x) := by
    apply QuotientAddGroup.measurable_from_quotient.mpr
    have he : (fun x : H => a + QuotientAddGroup.mk x) =
        fun x => QuotientAddGroup.mk (Quotient.out a + x) := by
      funext x
      simp [QuotientAddGroup.mk_add, Quotient.out_eq]
    change Measurable (fun x : H => a + QuotientAddGroup.mk x)
    rw [he]
    exact QuotientAddGroup.measurable_coe.comp (continuous_const.add continuous_id).measurable
  have hc : CompactSpace (H ⧸ K) := by
    by_contra hn
    letI : NoncompactSpace (H ⧸ K) := not_compactSpace_iff.mp hn
    have hm := OpensMeasurableSpace.borel_le (α := H ⧸ K)
    let ν : @Measure (H ⧸ K) (borel (H ⧸ K)) := μ.trim hm
    have hh : ν Set.univ = ⊤ := by
      letI : MeasurableSpace (H ⧸ K) := borel (H ⧸ K)
      letI : BorelSpace (H ⧸ K) := ⟨rfl⟩
      letI : ν.IsOpenPosMeasure := by
        constructor
        intro U hU hne
        rw [trim_measurableSet_eq _ hU.measurableSet]
        exact hμ.open_pos U hU hne
      letI : ν.IsAddLeftInvariant := by
        constructor
        intro a
        apply Measure.ext
        intro s hs
        have hcont : Continuous (fun x : H ⧸ K => a + x) := continuous_const.add continuous_id
        rw [Measure.map_apply hcont.measurable hs]
        rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ (hcont.measurable hs)]
        have hmap := congrArg (fun m : @Measure (H ⧸ K) (QuotientAddGroup.measurableSpace K) => m s)
          (hμ.map_add_left_eq_self a)
        rw [Measure.map_apply (htrans a) (hm s hs)] at hmap
        exact hmap
      exact measure_univ_of_isAddLeftInvariant ν
    rw [trim_measurableSet_eq _ MeasurableSet.univ] at hh
    simpa using hh
  letI := hc
  let g : H → ℂ := fun y => f (QuotientAddGroup.mk y)
  let d : H ⧸ K → ℂ := fun z => fderiv ℝ g (Quotient.out z) w
  have hinv (a b : H) (hab : (QuotientAddGroup.mk a : H ⧸ K) = QuotientAddGroup.mk b) :
      fderiv ℝ g a = fderiv ℝ g b := by
    have hh : (QuotientAddGroup.mk (b - a) : H ⧸ K) = 0 := by
      simp [QuotientAddGroup.mk_sub, hab]
    have he : (fun x => g (x + (b - a))) = g := by
      funext x
      simp [g, QuotientAddGroup.mk_add, hh]
    have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := a) (b - a)
    rw [he] at hd
    simpa only [← add_sub_assoc, add_sub_cancel_left] using hd
  have hd (y : H) : d (QuotientAddGroup.mk y) = fderiv ℝ g y w := by
    exact congrArg (fun L : H →L[ℝ] ℂ => L w) (hinv _ _ (Quotient.out_eq _))
  have hdc : Continuous d := by
    apply (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr
    have he : d ∘ QuotientAddGroup.mk = fun y => fderiv ℝ g y w := funext hd
    rw [he]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfc : Continuous f := (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr hf.continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hdc.continuousOn
  let A : ℝ → H ⧸ K → ℂ := fun t z => f (QuotientAddGroup.mk (t • w) + z)
  let A' : ℝ → H ⧸ K → ℂ := fun t z => d (QuotientAddGroup.mk (t • w) + z)
  have htc (a : H ⧸ K) : Continuous (fun z : H ⧸ K => a + z) := by
    apply (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr
    have he : (fun z : H ⧸ K => a + z) ∘ QuotientAddGroup.mk =
        fun x : H => QuotientAddGroup.mk (Quotient.out a + x) := by
      funext x
      simp [Function.comp_def, QuotientAddGroup.mk_add, Quotient.out_eq]
    rw [he]
    exact QuotientAddGroup.continuous_mk.comp (continuous_const.add continuous_id)
  have hAc (t : ℝ) : Continuous (A t) := hfc.comp (htc _)
  have hA'c (t : ℝ) : Continuous (A' t) := hdc.comp (htc _)
  have hder (t : ℝ) (z : H ⧸ K) : HasDerivAt (fun t => A t z) (A' t z) t := by
    have hg := (hf.differentiable (by simp)).differentiableAt.hasFDerivAt (x := t • w + Quotient.out z)
    have hline : HasDerivAt (fun t : ℝ => t • w + Quotient.out z) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).add_const (Quotient.out z)
    have hh := hg.comp_hasDerivAt t hline
    have he : (fun t => A t z) = g ∘ (fun t : ℝ => t • w + Quotient.out z) := by
      funext t
      simp [A, g, Function.comp_def, QuotientAddGroup.mk_add, Quotient.out_eq]
    rw [he]
    have hde : A' t z = fderiv ℝ g (t • w + Quotient.out z) w := by
      simpa [A', QuotientAddGroup.mk_add, Quotient.out_eq] using hd (t • w + Quotient.out z)
    rw [hde]
    exact hh
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := A) (F' := A') (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => C)
      (by simp) (Eventually.of_forall fun t => (hAc t).aestronglyMeasurable)
      ((hAc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hA'c 0).aestronglyMeasurable
      (ae_of_all _ fun z t _ => hC _ (Set.mem_univ _)) (integrable_const C)
      (ae_of_all _ fun z t _ => hder t z)
  have he : (fun t => ∫ z, A t z ∂μ) = fun _ : ℝ => ∫ z, f z ∂μ := by
    funext t
    let a : H ⧸ K := QuotientAddGroup.mk (t • w)
    let e : (H ⧸ K) ≃ᵐ (H ⧸ K) := ⟨Equiv.addLeft a, htrans a, htrans (-a)⟩
    have hp : MeasurePreserving e μ μ := ⟨htrans a, hμ.map_add_left_eq_self a⟩
    exact hp.integral_comp e.measurableEmbedding f
  have hz := hi.2
  rw [he] at hz
  have hh := hz.unique (hasDerivAt_const (0 : ℝ) (∫ z, f z ∂μ))
  simpa [A', d, g] using hh

end DedekindZetaZeroFree.PeriodicLiftHaar

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ArchimedeanNormFiberCoordinates
section








open NumberField
namespace DedekindZetaZeroFree.NormSheetsCoordinates
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
abbrev Axis := NormSheetsPositiveAxis.Axis

def sqrtUnit (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (x : Axis) : v₀.Completionˣ :=
  Units.map
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (A.complex_place v₀)).symm.toMonoidHom
    (Units.mk0 (Real.sqrt (x : ℝ) : ℂ) (by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 x.property))))

def normSectionRaw (A : SArithmeticData F) (v₀ : InfinitePlace F) (x : Axis) : A.G :=
  (Pi.mulSingle v₀ (sqrtUnit A v₀ x), 1)

theorem section_at_place (A : SArithmeticData F) (v₀ : InfinitePlace F) (x : Axis) :
    InfinitePlace.Completion.extensionEmbedding v₀
      ((normSectionRaw A v₀ x).1 v₀ : v₀.Completion) = (Real.sqrt (x : ℝ) : ℂ) := by
  simp only [normSectionRaw, Pi.mulSingle_eq_same]
  change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v₀))
    ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (A.complex_place v₀)).symm (Real.sqrt (x : ℝ) : ℂ)) = _
  exact RingEquiv.apply_symm_apply _ _

theorem section_at_other_place (A : SArithmeticData F)
    (v₀ v : InfinitePlace F) (hv : v ≠ v₀) (x : Axis) :
    (normSectionRaw A v₀ x).1 v = 1 := by
  simp [normSectionRaw, Pi.mulSingle_eq_of_ne hv]

theorem norm_mul (A : SArithmeticData F) (y z : A.G) :
    A.norm (y * z) = A.norm y * A.norm z := by
  simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    Units.val_mul, _root_.norm_mul, mul_pow, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

theorem norm_inv (A : SArithmeticData F) (y : A.G) :
    A.norm y⁻¹ = (A.norm y)⁻¹ := by
  simp [SArithmeticData.norm, _root_.norm_inv, inv_pow, Finset.prod_inv_distrib,
    mul_inv, mul_comm]

theorem norm_positive (A : SArithmeticData F) (y : A.G) : 0 < A.norm y := by
  unfold SArithmeticData.norm
  apply mul_pos
  · exact Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.mpr (y.1 v).ne_zero) _
  · exact Finset.prod_pos fun v _ => norm_pos_iff.mpr (y.2 v).ne_zero

private theorem continuous_norm_raw (A : SArithmeticData F) : Continuous A.norm := by
  unfold SArithmeticData.norm
  fun_prop

theorem section_laws (A : SArithmeticData F) (v₀ : InfinitePlace F) :
    (∀ x : Axis, A.norm (normSectionRaw A v₀ x) = (x : ℝ)) ∧
    (∀ x y : Axis, normSectionRaw A v₀ (x * y) = normSectionRaw A v₀ x * normSectionRaw A v₀ y) ∧
    Continuous (normSectionRaw A v₀) ∧ Continuous A.norm := by
  refine ⟨?_, ?_, ?_, continuous_norm_raw A⟩
  · intro x
    have hs : ‖(sqrtUnit A v₀ x : v₀.Completion)‖ ^ 2 = (x : ℝ) := by
      rw [← (InfinitePlace.Completion.isometry_extensionEmbedding v₀).norm_map_of_map_zero
        (map_zero _) (sqrtUnit A v₀ x : v₀.Completion),
        show InfinitePlace.Completion.extensionEmbedding v₀ (sqrtUnit A v₀ x : v₀.Completion) =
          (Real.sqrt (x : ℝ) : ℂ) by simpa [normSectionRaw] using section_at_place A v₀ x,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt x.property)]
    unfold SArithmeticData.norm
    simp only [normSectionRaw, Pi.one_apply, Units.val_one, norm_one, Finset.prod_const_one,
      mul_one]
    rw [Finset.prod_eq_single v₀]
    · simpa using hs
    · intro v _ hv
      simp [Pi.mulSingle_eq_of_ne hv]
    · simp
  · intro x y
    apply Prod.ext
    · funext v
      by_cases hv : v = v₀
      · subst v
        simp only [normSectionRaw, Pi.mulSingle_eq_same, Pi.mul_apply]
        apply Units.ext
        apply (InfinitePlace.Completion.extensionEmbedding v₀).injective
        simp only [Prod.fst_mul, Pi.mul_apply, Pi.mulSingle_eq_same, Units.val_mul, map_mul]
        have he (t : Axis) : InfinitePlace.Completion.extensionEmbedding v₀
            (sqrtUnit A v₀ t : v₀.Completion) = (Real.sqrt (t : ℝ) : ℂ) := by
          simpa [normSectionRaw] using section_at_place A v₀ t
        rw [he, he, he]
        change (Real.sqrt ((x : ℝ) * (y : ℝ)) : ℂ) =
          (Real.sqrt (x : ℝ) : ℂ) * (Real.sqrt (y : ℝ) : ℂ)
        rw [Real.sqrt_mul (le_of_lt x.property), Complex.ofReal_mul]
      · simp [normSectionRaw, Pi.mulSingle_eq_of_ne hv]
    · simp [normSectionRaw]
  · have hu : Continuous (sqrtUnit A v₀) := by
      apply Units.continuous_iff.mpr
      have hc : Continuous (fun x : Axis =>
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v₀)).symm
            (Real.sqrt (x : ℝ) : ℂ)) :=
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (A.complex_place v₀)).symm.continuous.comp
          (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val))
      refine ⟨hc, ?_⟩
      simp only [Units.val_inv_eq_inv_val]
      have hc' : Continuous (fun x : Axis => (sqrtUnit A v₀ x : v₀.Completion)) := hc
      exact hc'.inv₀ (fun x => (sqrtUnit A v₀ x).ne_zero)
    exact (continuous_mulSingle v₀ |>.comp hu).prodMk continuous_const

theorem normOne_geometry (A : SArithmeticData F) :
    LocallyCompactSpace A.G1 ∧ SecondCountableTopology A.G1 := by
  letI (v : A.Sf) : LocallyCompactSpace (v.val.adicCompletion F) := by
    letI : LocallyCompactSpace (NumberField.HeightOneSpectrum.adicAbv F v.val).Completion :=
      AbsoluteValue.Completion.locallyCompactSpace (finitePlaceCompletionBaseMap_isometry v.val)
    exact (finitePlaceCompletionContinuousMulEquiv v.val).toHomeomorph.symm.isOpenEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace A.G := inferInstance
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : A.Sf) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completionᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology A.G := inferInstance
  exact ⟨IsClosed.locallyCompactSpace (isClosed_singleton.preimage (continuous_norm_raw A)),
    Topology.IsEmbedding.subtypeVal.secondCountableTopology⟩

theorem inverse_section_mem (A : SArithmeticData F) (v₀ : InfinitePlace F)
    (x : Axis) (y : A.G) (hy : A.norm y = (x : ℝ)) :
    (normSectionRaw A v₀ x)⁻¹ * y ∈ A.G1 := by
  change A.norm ((normSectionRaw A v₀ x)⁻¹ * y) = 1
  rw [norm_mul, norm_inv, (section_laws A v₀).1, hy,
    inv_mul_cancel₀ (ne_of_gt x.property)]

def split (A : SArithmeticData F) (v₀ : InfinitePlace F) : (Axis × A.G1) ≃ₜ* A.G where
  toFun p := normSectionRaw A v₀ p.1 * p.2.val
  invFun y := (⟨A.norm y, norm_positive A y⟩,
    ⟨(normSectionRaw A v₀ ⟨A.norm y, norm_positive A y⟩)⁻¹ * y,
      inverse_section_mem A v₀ _ y rfl⟩)
  left_inv := by
    intro p
    have hn : A.norm (normSectionRaw A v₀ p.1 * p.2.val) = (p.1 : ℝ) := by
      rw [norm_mul, (section_laws A v₀).1, p.2.property, mul_one]
    apply Prod.ext
    · exact Subtype.ext hn
    · apply Subtype.ext
      simp only
      have hx : (⟨A.norm (normSectionRaw A v₀ p.1 * p.2.val),
        norm_positive A (normSectionRaw A v₀ p.1 * p.2.val)⟩ : Axis) = p.1 := Subtype.ext hn
      rw [hx, inv_mul_cancel_left]
  right_inv := by
    intro y
    exact mul_inv_cancel_left _ y
  map_mul' := by
    intro p q
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    rw [(section_laws A v₀).2.1]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun :=
    ((section_laws A v₀).2.2.1.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    have hn := (section_laws A v₀).2.2.2.subtype_mk (norm_positive A)
    exact hn.prodMk (((section_laws A v₀).2.2.1.comp hn).inv.mul continuous_id |>.subtype_mk _)

abbrev Fiber (A : SArithmeticData F) (x : Axis) := {y : A.G // A.norm y = (x : ℝ)}

def translation (A : SArithmeticData F) (v₀ : InfinitePlace F) (x : Axis) :
    A.G1 ≃ₜ Fiber A x where
  toFun z := ⟨normSectionRaw A v₀ x * z.val, by
    rw [norm_mul, (section_laws A v₀).1, z.property, mul_one]⟩
  invFun y := ⟨(normSectionRaw A v₀ x)⁻¹ * y.val,
    inverse_section_mem A v₀ x y.val y.property⟩
  left_inv := by intro z; apply Subtype.ext; exact inv_mul_cancel_left _ _
  right_inv := by intro y; apply Subtype.ext; exact mul_inv_cancel_left _ _
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul (continuous_subtype_val : Continuous (fun z : A.G1 => z.val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul (continuous_subtype_val : Continuous (fun y : Fiber A x => y.val))

end
end DedekindZetaZeroFree.NormSheetsCoordinates

end
