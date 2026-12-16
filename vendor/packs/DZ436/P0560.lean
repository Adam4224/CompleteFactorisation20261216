-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0558
public import DZ436.P0551
public import DZ436.P0541
public import DZ436.P0571
public import DZ436.P0556
public import DZ436.P0468
public import DZ436.P0503
public import DZ436.P0535
public import DZ436.P0484
public import DZ436.P0489
public import DZ436.P0394
public import DZ436.P0470
public import DZ436.P0549
public import DZ436.P0534
public import DZ436.P0519

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ChamberJets.CutoffDefectTests
section








noncomputable section
open scoped Classical NumberField ContDiff BigOperators
open Topology Filter
set_option maxHeartbeats 2400000

namespace DedekindZetaZeroFree.KPContActualChamberGraphHolomorphy

section CoordinateConversion
open KPContLocalNorm
private theorem list_index {n : ℕ} (l : List (Fin n)) :
    ∃ m, ∃ α : MultiIndex n m, l.Perm α.directions := by
  classical
  let m := ∑ i : Fin n, l.count i
  let α : MultiIndex n m := ⟨fun i => ⟨l.count i, by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (l.count j)) (Finset.mem_univ i)
    dsimp [m]; omega⟩, by simp [m]⟩
  refine ⟨m, α, List.perm_iff_count.mpr ?_⟩
  intro i
  rw [MultiIndex.directions, List.count_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange n)]
  simp [α, Function.comp_def, List.count_replicate]

private theorem flat_word (n : ℕ) (w : List (Fin n)) (u : Space n → ℂ) :
    RightFrame.PullbackWords.directionalWord (fun i _ => EuclideanSpace.single i (1:ℝ)) w u =
      coordinateDerivativeList w u := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [RightFrame.PullbackWords.directionalWord, coordinateDerivativeList, ih]

private theorem compact_coordinate_jets_transport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (B : LocalBall d) (O : Set ℂ)
    (g : ℂ → Space d → ℂ) (hg : KPCutoffSource.ChartSmoothHolomorphicOn B g O)
    (D : Set E) (hD : IsOpen D) (ψ : E → Space d)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ D) (hψB : Set.MapsTo ψ D B.carrier)
    (K : Set E) (hK : IsCompact K) (hKD : K ⊆ D) (n : ℕ) (v : Fin n → E) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧ ∀ z ∈ O, ∀ x : K,
      j z x = iteratedFDerivWithin ℝ n (g z ∘ ψ) D x.val v := by
  apply KPContActualChamberCasimirJets.normalSeries_transported_compact_jet
    B.carrier Metric.isOpen_ball D hD
    (fun i _ => EuclideanSpace.single i (1:ℝ)) (fun _ => contDiffOn_const)
    (fun x _ => ⟨(EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
      fun i => EuclideanSpace.basisFun_apply (Fin d) ℝ i⟩)
    ψ hψ hψB O g hg.1 ?_ K hK hKD n v
  intro w C hC hCB
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨m,α,hperm⟩ := list_index w
  obtain ⟨j,hj,hjval⟩ := hg.2 C hC hCB m
  let L : CompactJets C m →L[ℂ] C(C,ℂ) := ContinuousLinearMap.proj α
  refine ⟨fun z => L (j z), L.differentiable.comp_differentiableOn hj, ?_⟩
  intro z hz x
  rw [flat_word, WeakJets.Raw.coordinateDerivativeList_perm_on hperm (hg.1 z hz) (hCB x.property)]
  exact hjval z hz α x
end CoordinateConversion

namespace RawCalculus
open RightFrame.PullbackWords
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem jet_constant_word (n : ℕ) (u : E → ℂ) (U : Set E) (hU : IsOpen U)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (x : E) (hx : x ∈ U) (v : Fin n → E) :
    iteratedFDerivWithin ℝ n u U x v =
      RightFrame.PullbackWords.constantDirectionWord (List.ofFn v) u x := by
  rw [iteratedFDerivWithin_of_isOpen n hU hx]
  induction n generalizing x with
  | zero => simp [RightFrame.PullbackWords.constantDirectionWord,
      RightFrame.PullbackWords.directionalWord, iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [((hu x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) |>.iteratedFDeriv_succ_apply_left']
    have heq : (fun y => iteratedFDeriv ℝ n u y (Fin.tail v)) =ᶠ[𝓝 x]
        RightFrame.PullbackWords.constantDirectionWord (List.ofFn (Fin.tail v)) u :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy => ih y hy _
    rw [heq.fderiv_eq]
    simp only [List.ofFn_succ, RightFrame.PullbackWords.constantDirectionWord,
      RightFrame.PullbackWords.directionalWord]
    rfl

private theorem word_smooth (u : E → ℂ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (w : List E) :
    ContDiff ℝ (⊤ : ℕ∞) (constantDirectionWord w u) := by
  induction w with
  | nil => exact hu
  | cons b w ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

 def expand (c : E → ℂ) : List E → List ((E → ℂ) × List E)
  | [] => [(c, [])]
  | b :: w => (expand c w).flatMap (fun t =>
      [(fun x => fderiv ℝ t.1 x b, t.2), (t.1, b :: t.2)])

private theorem expand_smooth (c : E → ℂ) (hc : ContDiff ℝ (⊤ : ℕ∞) c) (w : List E) :
    ∀ t ∈ expand c w, ContDiff ℝ (⊤ : ℕ∞) t.1 := by
  induction w with
  | nil => intro t ht; simp only [expand, List.mem_singleton] at ht; subst t; exact hc
  | cons b w ih =>
    intro t ht
    obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ((ih q hq).fderiv_right (by simp)).clm_apply contDiff_const
    · exact ih q hq

private theorem list_derivative {α : Type*} (ts : List α) (f : α → E → ℂ) (x : E)
    (hf : ∀ t ∈ ts, DifferentiableAt ℝ (f t) x) :
    HasFDerivAt (fun y => (ts.map (fun t => f t y)).sum)
      (ts.map (fun t => fderiv ℝ (f t) x)).sum x := by
  induction ts with
  | nil => simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x
  | cons t ts ih =>
    exact (hf t (by simp)).hasFDerivAt.fun_add (ih (fun r hr => hf r (by simp [hr])))

private theorem expand_value (c : E → ℂ) (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (u : E → ℂ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (w : List E) :
    constantDirectionWord w (fun x => c x * u x) =
      fun x => ((expand c w).map (fun t => t.1 x * constantDirectionWord t.2 u x)).sum := by
  induction w with
  | nil => simp [expand, constantDirectionWord, directionalWord]
  | cons b w ih =>
    funext x
    change fderiv ℝ (constantDirectionWord w (fun x => c x * u x)) x b = _
    rw [ih]
    have hd : ∀ t ∈ expand c w, DifferentiableAt ℝ
        (fun y => t.1 y * constantDirectionWord t.2 u y) x := by
      intro t ht
      exact ((expand_smooth c hc w t ht).mul (word_smooth u hu t.2)).differentiable (by simp) x
    rw [(list_derivative (expand c w) (fun t y => t.1 y * constantDirectionWord t.2 u y) x hd).fderiv]
    rw [show (expand c (b :: w)).map (fun t => t.1 x * constantDirectionWord t.2 u x) =
        ((expand c w).map (fun t =>
          [(fderiv ℝ t.1 x b) * constantDirectionWord t.2 u x,
           t.1 x * constantDirectionWord (b :: t.2) u x])).flatten by
      simp [expand, List.flatMap, List.map_flatten, List.map_map, Function.comp_def]]
    rw [List.sum_flatten, List.map_map]
    rw [show (((expand c w).map (fun t => fderiv ℝ
        (fun y => t.1 y * constantDirectionWord t.2 u y) x)).sum) b =
        ((expand c w).map (fun t => fderiv ℝ
          (fun y => t.1 y * constantDirectionWord t.2 u y) x b)).sum by
      simpa only [List.map_map, Function.comp_def, ContinuousLinearMap.apply_apply] using
        map_list_sum (ContinuousLinearMap.apply ℝ ℂ b)
          ((expand c w).map (fun t => fderiv ℝ
            (fun y => t.1 y * constantDirectionWord t.2 u y) x))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [fderiv_fun_mul
      ((expand_smooth c hc w t ht).differentiable (by simp) x)
      ((word_smooth u hu t.2).differentiable (by simp) x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    simp only [Function.comp_apply, List.sum_cons, List.sum_nil, add_zero, constantDirectionWord, directionalWord]
    ring
 def WordHolomorphic (W : Set E) (O : Set ℂ) (h : ℂ → E → ℂ) : Prop :=
  ∀ (w : List E) (K : Set E) (hK : IsCompact K), K ⊆ W →
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧
      ∀ s ∈ O, ∀ x : K, j s x = constantDirectionWord w (h s) x.val

private theorem word_holomorphic_of_jets (W : Set E) (hW : IsOpen W) (O : Set ℂ)
    (h : ℂ → E → ℂ) (hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hh : ∀ (K : Set E) (hK : IsCompact K), K ⊆ W → ∀ n (v : Fin n → E),
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧ ∀ s ∈ O, ∀ x : K,
        j s x = iteratedFDerivWithin ℝ n (h s) W x.val v) : WordHolomorphic W O h := by
  intro w K hK hKW
  obtain ⟨j,hj,hjval⟩ := hh K hK hKW w.length w.get
  refine ⟨j,hj,?_⟩
  intro s hz x
  rw [hjval s hz x, jet_constant_word _ _ W hW (hs s hz).contDiffOn _ (hKW x.property)]
  simp only [List.ofFn_get]

private theorem jets_of_word_holomorphic (W : Set E) (hW : IsOpen W) (O : Set ℂ)
    (h : ℂ → E → ℂ) (hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hh : WordHolomorphic W O h)
    (K : Set E) (hK : IsCompact K) (hKW : K ⊆ W) (n : ℕ) (v : Fin n → E) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧ ∀ s ∈ O, ∀ x : K,
      j s x = iteratedFDerivWithin ℝ n (h s) W x.val v := by
  obtain ⟨j,hj,hjval⟩ := hh (List.ofFn v) K hK hKW
  refine ⟨j,hj,?_⟩
  intro s hz x
  rw [jet_constant_word _ _ W hW (hs s hz).contDiffOn _ (hKW x.property), hjval s hz x]

private theorem list_holomorphic {α : Type*} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (ts : List α) (j : α → ℂ → C(X,ℂ)) (O : Set ℂ)
    (hj : ∀ t ∈ ts, DifferentiableOn ℂ (j t) O) :
    DifferentiableOn ℂ (fun s => (ts.map (fun t => j t s)).sum) O := by
  induction ts with
  | nil => exact differentiableOn_const _
  | cons t ts ih => exact (hj t (by simp)).add (ih (fun r hr => hj r (by simp [hr])))

private theorem word_holomorphic_mul (W : Set E) (O : Set ℂ)
    (h : ℂ → E → ℂ) (hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hh : WordHolomorphic W O h) (c : E → ℂ) (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    WordHolomorphic W O (fun s x => c x * h s x) := by
  intro w K hK hKW
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ts := expand c w
  choose j hj hjval using fun t : (E → ℂ) × List E => hh t.2 K hK hKW
  let a : {t // t ∈ ts} → C(K,ℂ) := fun t => ⟨fun x => t.val.1 x.val,
    (expand_smooth c hc w t.val t.property).continuous.comp continuous_subtype_val⟩
  let J : ((E → ℂ) × List E) → ℂ → C(K,ℂ) := fun t s =>
    if ht : t ∈ ts then a ⟨t,ht⟩ * j t s else 0
  have hJ : ∀ t ∈ ts, DifferentiableOn ℂ (J t) O := by
    intro t ht
    simp only [J, dif_pos ht]
    exact (hj t).const_mul _
  refine ⟨fun s => (ts.map (fun t => J t s)).sum, list_holomorphic ts J O hJ, ?_⟩
  intro s hz x
  have heval : ∀ l : List ((E → ℂ) × List E),
      ((l.map (fun t => J t s)).sum) x = (l.map (fun t => J t s x)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih => simp only [List.map_cons, List.sum_cons, ContinuousMap.add_apply, ih]
  rw [heval]
  have he := congrFun (expand_value c hc (h s) (hs s hz) w) x.val
  rw [he]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [J, dif_pos ht, ContinuousMap.mul_apply, a, hjval t s hz x]
  rfl

private theorem word_append (u : E → ℂ) (v w : List E) :
    constantDirectionWord (v ++ w) u = constantDirectionWord v (constantDirectionWord w u) := by
  induction v with
  | nil => rfl
  | cons b v ih => simp only [List.cons_append, constantDirectionWord, directionalWord] at *; rw [ih]

private theorem word_holomorphic_derivative (W : Set E) (O : Set ℂ)
    (h : ℂ → E → ℂ) (hh : WordHolomorphic W O h) (w : List E) :
    WordHolomorphic W O (fun s => constantDirectionWord w (h s)) := by
  intro v K hK hKW
  obtain ⟨j,hj,hjval⟩ := hh (v ++ w) K hK hKW
  refine ⟨j,hj,?_⟩
  intro s hs x
  rw [hjval s hs x, word_append]

private theorem word_sum {α : Type*} (ts : List α) (f : α → E → ℂ)
    (hf : ∀ t ∈ ts, ContDiff ℝ (⊤ : ℕ∞) (f t)) (w : List E) :
    constantDirectionWord w (fun x => (ts.map (fun t => f t x)).sum) =
      fun x => (ts.map (fun t => constantDirectionWord w (f t) x)).sum := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext x
    change fderiv ℝ (constantDirectionWord w (fun x => (ts.map (fun t => f t x)).sum)) x b = _
    rw [ih, (list_derivative ts (fun t => constantDirectionWord w (f t)) x
      (fun t ht => (word_smooth _ (hf t ht) w).differentiable (by simp) x)).fderiv]
    simpa only [List.map_map, Function.comp_def, ContinuousLinearMap.apply_apply,
      constantDirectionWord, directionalWord] using
      map_list_sum (ContinuousLinearMap.apply ℝ ℂ b)
        (ts.map (fun t => fderiv ℝ (constantDirectionWord w (f t)) x))

private theorem word_holomorphic_sum {α : Type*} (ts : List α) (W : Set E) (O : Set ℂ)
    (h : α → ℂ → E → ℂ) (hs : ∀ t ∈ ts, ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h t s))
    (hh : ∀ t, WordHolomorphic W O (h t)) :
    WordHolomorphic W O (fun s x => (ts.map (fun t => h t s x)).sum) := by
  intro w K hK hKW
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  choose j hj hjval using fun t => hh t w K hK hKW
  refine ⟨fun s => (ts.map (fun t => j t s)).sum,
    list_holomorphic ts j O (fun t _ => hj t), ?_⟩
  intro s hz x
  rw [congrFun (word_sum ts (fun t => h t s) (fun t ht => hs t ht s hz) w) x.val]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ContinuousMap.add_apply, hjval t s hz x]
    exact congrArg (_ + ·) (ih (fun t ht => hs t (by simp [ht])) )

private theorem word_holomorphic_add (W : Set E) (O : Set ℂ) (h g : ℂ → E → ℂ)
    (hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (gs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (g s))
    (hh : WordHolomorphic W O h) (gh : WordHolomorphic W O g) :
    WordHolomorphic W O (fun s x => h s x + g s x) := by
  let H : Bool → ℂ → E → ℂ := fun b => if b then h else g
  have HH := word_holomorphic_sum [true,false] W O H
    (fun b _ s hz => by cases b <;> [exact gs s hz; exact hs s hz])
    (fun b => by cases b <;> [exact gh; exact hh])
  simpa [H] using HH

private theorem word_holomorphic_neg (W : Set E) (O : Set ℂ) (h : ℂ → E → ℂ)
    (hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s)) (hh : WordHolomorphic W O h) :
    WordHolomorphic W O (fun s x => -h s x) := by
  simpa only [neg_one_mul] using word_holomorphic_mul W O h hs hh
    (fun _ => (-1 : ℂ)) contDiff_const

end RawCalculus

namespace RawCauchy
open RightFrame.PullbackWords
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype B]
private theorem cauchy_identify (O : Set ℂ) (hO : IsOpen O)
    (h : ℂ → E → ℂ) (s : ℂ) (hs : s ∈ O)
    (r : ℝ) (hr : 0 < r) (hdisk : Metric.closedBall s r ⊆ O)
    (x : E) (hx : DifferentiableOn ℂ (fun z => h z x) O) (k : ℕ) :
    iteratedDerivWithin k (fun z => h z x) O s =
      (k.factorial : ℂ) * RightFrame.CauchyCoefficient.cauchyCoefficient h s r k x := by
  rw [iteratedDerivWithin_of_isOpen hO hs]
  have hi := (hx.mono hdisk).circleIntegral_one_div_sub_center_pow_smul hr k
  have hkernel : (fun z => (z-s) ^ (-((k : ℤ)+1)) * h z x) =
      (fun z => (1 / (z-s) ^ (k+1)) • h z x) := by
    funext z
    rw [show -((k : ℤ)+1) = -((k+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    simp only [one_div, smul_eq_mul]
  unfold RightFrame.CauchyCoefficient.cauchyCoefficient
  rw [hkernel, hi, smul_eq_mul]
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp

private theorem word_smooth (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (w : List B) :
    ContDiffOn ℝ (⊤ : ℕ∞) (directionalWord fields w u) U := by
  induction w with
  | nil => exact hu
  | cons b w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply (hf b)
private theorem word_const_mul (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (c : ℂ) (w : List B) :
    ∀ x ∈ U, directionalWord fields w (fun y => c * u y) x =
      c * directionalWord fields w u x := by
  induction w with
  | nil => intro x hx; rfl
  | cons b w ih =>
    intro x hx
    change (fderiv ℝ (directionalWord fields w (fun y => c * u y)) x) (fields b x) = _
    have he : directionalWord fields w (fun y => c * u y) =ᶠ[𝓝 x]
        fun y => c * directionalWord fields w u y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih y hy)
    rw [he.fderiv_eq]
    have hd := ((word_smooth U hU fields hf u hu w) x hx).contDiffAt (hU.mem_nhds hx)
    have he' : (fun y => c * directionalWord fields w u y) =
        fun y => c • directionalWord fields w u y := rfl
    rw [he', fderiv_fun_const_smul (hd.differentiableAt (by simp))]
    rfl
private theorem parameter_word_commute
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (O : Set ℂ) (hO : IsOpen O) (h : ℂ → E → ℂ)
    (hsp : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hj : ∀ w K, IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2) (O ×ˢ K))
    (hhol : ∀ w x, x ∈ U →
      DifferentiableOn ℂ (fun z => directionalWord fields w (h z) x) O)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) (w : List B) (x : E) (hx : x ∈ U) :
    directionalWord fields w (fun y => iteratedDerivWithin k (fun z => h z y) O s) x =
      iteratedDerivWithin k (fun z => directionalWord fields w (h z) x) O s := by
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO s hs
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hdisk : Metric.closedBall s r ⊆ O := fun z hz =>
    hεO (lt_of_le_of_lt hz (by change ε / 2 < ε; linarith))
  have hj' := fun w K hK hKU => (hj w K hK hKU).mono (Set.prod_mono hdisk (Set.Subset.refl K))
  have hc := RightFrame.CauchyCoefficient.coefficient_smooth U hU fields hf hframe
    O hO h s r hr hdisk hsp hj' (fun x hx => hhol [] x hx) k
  have he : (fun y => iteratedDerivWithin k (fun z => h z y) O s) =ᶠ[𝓝 x]
      fun y => (k.factorial : ℂ) * RightFrame.CauchyCoefficient.cauchyCoefficient h s r k y :=
    Filter.eventually_of_mem (hU.mem_nhds hx)
      (fun y hy => cauchy_identify O hO h s hs r hr hdisk y (hhol [] y hy) k)
  have word_local {u v : E → ℂ} (heq : u =ᶠ[𝓝 x] v) :
      directionalWord fields w u x = directionalWord fields w v x := by
    have heq' : ∀ w, directionalWord fields w u =ᶠ[𝓝 x] directionalWord fields w v := by
      intro w
      induction w with
      | nil => exact heq
      | cons b w ih =>
        have hd := ih.fderiv (𝕜 := ℝ)
        filter_upwards [hd] with y hy
        change fderiv ℝ (directionalWord fields w u) y (fields b y) =
          fderiv ℝ (directionalWord fields w v) y (fields b y)
        rw [hy]
    exact (heq' w).self_of_nhds
  rw [word_local he, word_const_mul U hU fields hf _ hc _ w x hx,
    RightFrame.CauchyCoefficient.word_commute U hU fields hf hframe O hO h s r hr hdisk
      hsp hj' (fun y hy => hhol [] y hy) k w x hx]
  exact (cauchy_identify O hO (fun z => directionalWord fields w (h z)) s hs r hr hdisk
    x (hhol w x hx) k).symm

private theorem joint_of_compact_family
    (O : Set ℂ) (U : Set E) (h : ℂ → E → ℂ)
    (hh : ∀ (K : Set E) (hK : IsCompact K), K ⊆ U →
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧
        ∀ z ∈ O, ∀ x : K, j z x = h z x.val)
    (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
    ContinuousOn (fun p : ℂ × E => h p.1 p.2) (O ×ˢ K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j,hj,heq⟩ := hh K hK hKU
  have hc : ContinuousOn (fun p : ℂ × K => j p.1 p.2) (O ×ˢ Set.univ) :=
    continuous_eval.comp_continuousOn ((hj.continuousOn.comp continuous_fst.continuousOn
      (fun p (hp : p ∈ O ×ˢ (Set.univ : Set K)) => hp.1)).prodMk continuous_snd.continuousOn)
  apply continuousOn_iff_continuous_restrict.mpr
  let a : (O ×ˢ K) → ℂ × K := fun p => (p.val.1, ⟨p.val.2,p.property.2⟩)
  have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact (hc.comp_continuous ha (fun p => ⟨p.property.1, Set.mem_univ _⟩)).congr
    (fun p => heq p.val.1 p.property.1 ⟨p.val.2,p.property.2⟩)

private theorem point_of_compact_family
    (O : Set ℂ) (U : Set E) (h : ℂ → E → ℂ)
    (hh : ∀ (K : Set E) (hK : IsCompact K), K ⊆ U →
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧
        ∀ z ∈ O, ∀ x : K, j z x = h z x.val)
    (x : E) (hx : x ∈ U) : DifferentiableOn ℂ (fun z => h z x) O := by
  letI : CompactSpace ({x} : Set E) := isCompact_iff_compactSpace.mp isCompact_singleton
  obtain ⟨j,hj,heq⟩ := hh {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  let L : C(({x} : Set E),ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ⟨x,rfl⟩
  exact (L.differentiable.comp_differentiableOn hj).congr
    (fun z hz => (heq z hz ⟨x,rfl⟩).symm)

end RawCauchy

section RawTestGeometry
open KPContActualSectorSmoothTestModules KPContSectorSmoothFramesSupport
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentOverlapRationalBranches
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem raw_test_representative (f : S_U F ζ hζ U R P H) :
    sectionFields (scalarSections f) = f.val := by
  exact (Classical.choose_spec (scalar_gluing f)).1.2.2

private theorem raw_test_smooth (f : S_U F ζ hζ U R P H) :
    IsSmoothSections F ζ hζ U R P H (scalarSections f) := by
  exact (Classical.choose_spec (scalar_gluing f)).1.1

private theorem raw_test_laplacian_coefficient (f : S_U F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    (isotropyChart a).coefficient
      (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U f))) x.val =
      HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
        (KPContActualSectorTestDifferentialDescent.liftExtension a (f.val a)) x.val := by
  have h := congrFun (congrFun (raw_test_representative
    (KPContActualSectorTestDifferentialDescent.δ_U
      (KPContActualSectorTestDifferentialDescent.D_U f))) a) x
  change (isotropyChart a).coefficient _ x.val = _ at h
  rw [h]
  exact KPContActualSectorTestDifferentialDescentCalculus.coframe_calculus.2.2.2.2.1
    a (f.val a) (f.property.1 a) x

private theorem raw_coefficient_formula (a : ActualChart (U := U) (H := H))
    (s : Sections F ζ hζ U R P H) (x : KPContCotangentActualOverlap.M F) :
    (isotropyChart a).coefficient s x = (s a.component).val
      (KPContCotangentActualOverlap.labeledA
        (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x) := by
  simp [isotropyChart, KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContCotangentActualOverlap.ChartKind.representative,
    KPContSectorCoveredQuotientVocabulary.chi_coe]

private theorem raw_cutoffSection_support
    (r : KPContActualSectorCutoffGraphLimit.Cutoffs (U := U) (H := H)) (n : ℕ)
    (s : Sections F ζ hζ U R P H) :
    tsupport (sectionNorm F ζ hζ U R P H
      (KPCuspCutoffGraph.cutoffSection F ζ hζ H.totallyComplex U (H.atlas U) (r.rho n) s)) ⊆
      tsupport (r.rho n) := by
  apply closure_minimal _ isClosed_closure
  intro b hb
  obtain ⟨⟨i,z⟩, rfl⟩ := (H.atlas U).components.surjective b
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  rw [Function.mem_support, sectionNorm_component] at hb
  by_contra hx
  have hbase : KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex U (H.atlas U) i x =
      (H.atlas U).components ⟨i, Quotient.mk _ x⟩ := by
    rw [(H.atlas U).components_formula]
    rfl
  have hz := image_eq_zero_of_notMem_tsupport (f := r.rho n) (hbase ▸ hx)
  apply hb
  change ‖(r.rho n (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex U
    (H.atlas U) i x) : ℂ) * (s i).val x‖ = 0
  rw [hz]
  simp

private theorem raw_cutoff_test_sections
    (r : KPContActualSectorCutoffGraphLimit.Cutoffs (U := U) (H := H)) (n : ℕ)
    (w : KPContActualSectorCutoffGraphLimit.SmoothSection (U := U) (H := H)) :
    scalarSections (KPContActualSectorCutoffGraphLimit.cutoffTest r n w) =
      KPCuspCutoffGraph.cutoffSection F ζ hζ H.totallyComplex U (H.atlas U) (r.rho n) w.val := by
  apply ((Classical.choose_spec
    (scalar_gluing (KPContActualSectorCutoffGraphLimit.cutoffTest r n w))).2 _ ?_).symm
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (Complex.ofRealCLM.contDiff.comp (r.smooth n i)).mul (w.property i)
  · exact (r.compact_support n).of_isClosed_subset isClosed_closure
      (raw_cutoffSection_support r n w.val)
  · funext a x
    change _ = KPContActualSectorTestDifferentialDescent.cutoffLift
      (KPContActualSectorCutoffGraphLimit.realCutoff r n) a x * sectionFields w.val a x
    simp only [sectionFields, raw_coefficient_formula]
    rfl

private theorem raw_cutoff_test_common_support
    (r : KPContActualSectorCutoffGraphLimit.Cutoffs (U := U) (H := H)) (n : ℕ)
    (w : KPContActualSectorCutoffGraphLimit.SmoothSection (U := U) (H := H)) (b : Bool) :
    let φ := KPContActualSectorCutoffGraphLimit.cutoffTest r n w
    let σ := scalarSections
      (if b then KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U φ) else φ)
    IsSmoothSections F ζ hζ U R P H σ ∧
      tsupport (sectionNorm F ζ hζ U R P H σ) ⊆ tsupport (r.rho n) := by
  let φ := KPContActualSectorCutoffGraphLimit.cutoffTest r n w
  have hsm := raw_test_smooth φ
  have hsup : tsupport (sectionNorm F ζ hζ U R P H (scalarSections φ)) ⊆
      tsupport (r.rho n) := by
    rw [raw_cutoff_test_sections r n w]
    exact raw_cutoffSection_support r n w.val
  cases b
  · exact ⟨hsm, hsup⟩
  · apply KPContActualCompactSectionL2Jets.local_laplacian_smooth_support_source
      Set.univ (tsupport (r.rho n)) (fun _ => scalarSections φ)
      (fun _ => scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U φ)))
      (fun _ _ => hsm) (fun _ _ => hsup) ?_ 0 (Set.mem_univ 0)
    intro s hs a x
    rw [raw_test_laplacian_coefficient]
    rw [raw_test_representative]

private theorem raw_omega_open (a : ActualChart (U := U) (H := H)) :
    IsOpen (omega a) :=
  a.domain_open.preimage KPContActualGlobalGreen.contDiff_labeledA.continuous

private theorem raw_coefficient_smooth (a : ActualChart (U := U) (H := H))
    (s : Sections F ζ hζ U R P H) (hs : IsSmoothSections F ζ hζ U R P H s) :
    ContDiff ℝ (⊤ : ℕ∞) ((isotropyChart a).coefficient s) := by
  have he : (isotropyChart a).coefficient s = fun x => (s a.component).val
      (KPContCotangentActualOverlap.labeledA (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x) :=
    funext (raw_coefficient_formula a s)
  rw [he]
  exact (hs a.component).comp KPContActualGlobalGreen.contDiff_labeledA

private theorem raw_chart_sub (a : ActualChart (U := U) (H := H))
    (O : Set ℂ) (f g : ℂ → Sections F ζ hζ U R P H)
    (hf : ∀ s ∈ O, IsSmoothSections F ζ hζ U R P H (f s))
    (hg : ∀ s ∈ O, IsSmoothSections F ζ hζ U R P H (g s))
    (hfhol : KPContActualCompactSectionL2Jets.ChartHolomorphicOn a f O)
    (hghol : KPContActualCompactSectionL2Jets.ChartHolomorphicOn a g O) :
    KPContActualCompactSectionL2Jets.ChartHolomorphicOn a (fun s => f s - g s) O := by
  intro K hK hKω n v
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j,hj,hjval⟩ := hfhol K hK hKω n v
  obtain ⟨l,hl,hlval⟩ := hghol K hK hKω n v
  refine ⟨fun s => j s - l s, hj.sub hl, ?_⟩
  intro s hs x
  simp only [Pi.sub_apply, ContinuousMap.sub_apply, hjval s hs x, hlval s hs x]
  have he : (isotropyChart a).coefficient (f s - g s) =
      (isotropyChart a).coefficient (f s) - (isotropyChart a).coefficient (g s) := by
    funext y
    simp only [Pi.sub_apply, raw_coefficient_formula]
    rfl
  rw [he, iteratedFDerivWithin_sub_apply
    ((raw_coefficient_smooth a (f s) (hf s hs)).of_le (by simp)).contDiffWithinAt
    ((raw_coefficient_smooth a (g s) (hg s hs)).of_le (by simp)).contDiffWithinAt
    (raw_omega_open a).uniqueDiffOn (hKω x.property)]
  rfl

private theorem raw_cutoff_chart_holomorphic
    (r : KPContActualSectorCutoffGraphLimit.Cutoffs (U := U) (H := H)) (n : ℕ)
    (w : ℂ → KPContActualSectorCutoffGraphLimit.SmoothSection (U := U) (H := H))
    (O : Set ℂ) (a : ActualChart (U := U) (H := H))
    (hh : KPContActualCompactSectionL2Jets.ChartHolomorphicOn a (fun s => (w s).val) O) :
    KPContActualCompactSectionL2Jets.ChartHolomorphicOn a
      (fun s => scalarSections (KPContActualSectorCutoffGraphLimit.cutoffTest r n (w s))) O := by
  let h := fun s => (isotropyChart a).coefficient (w s).val
  let c := fun x : KPContCotangentActualOverlap.M F =>
    (r.rho n (q a x) : ℂ)
  have hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s) :=
    fun s _ => raw_coefficient_smooth a (w s).val (w s).property
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := by
    exact (Complex.ofRealCLM.contDiff.comp (r.smooth n a.component)).comp
      KPContActualGlobalGreen.contDiff_labeledA
  have hw := RawCalculus.word_holomorphic_of_jets (omega a) (raw_omega_open a) O h hs hh
  have hm := RawCalculus.word_holomorphic_mul (omega a) O h hs hw c hc
  have he : ∀ s, (isotropyChart a).coefficient
      (scalarSections (KPContActualSectorCutoffGraphLimit.cutoffTest r n (w s))) =
        fun x => c x * h s x := by
    intro s
    rw [raw_cutoff_test_sections]
    funext x
    dsimp only [h]
    simp only [raw_coefficient_formula]
    rfl
  intro K hK hKω m v
  obtain ⟨j,hj,hjval⟩ := RawCalculus.jets_of_word_holomorphic (omega a) (raw_omega_open a)
    O (fun s x => c x * h s x) (fun s hz => hc.mul (hs s hz)) hm K hK hKω m v
  refine ⟨j,hj,?_⟩
  intro s hz x
  rw [he, hjval s hz x]

open KPContCotangentActualOverlap
private theorem contDiff_exp_height (i : Fin (d F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => (Real.exp (2 * p (i, 2)) : ℂ)) := by
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => p (i, 2)) := by
    convert (EuclideanSpace.proj (i, 2) : KPContCotangentActualOverlap.M F →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞)) using 1
    ext p
    simp [PiLp.proj_apply]
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => 2 * p (i, 2)) :=
    (contDiff_const (c := (2 : ℝ))).mul hproj
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => ((2 * p (i, 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h2
  simpa only [Complex.ofReal_exp] using h.cexp

private theorem contDiff_coordinateDerivative (f : KPContCotangentActualOverlap.M F → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin (d F)) (k : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => HyperbolicChart.coordinateDerivative (d F) i k f p) := by
  have h := (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  simpa only [HyperbolicChart.coordinateDerivative] using h.clm_apply contDiff_const

private theorem contDiff_laplacian (f : KPContCotangentActualOverlap.M F → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => HyperbolicChart.laplacian (d F) f x) := by
  have key : ∀ i : Fin (d F), ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
      -HyperbolicChart.coordinateDerivative (d F) i 2
          (HyperbolicChart.coordinateDerivative (d F) i 2 f) p +
        2 * HyperbolicChart.coordinateDerivative (d F) i 2 f p -
      (Real.exp (2 * p (i, 2)) : ℂ) *
        (HyperbolicChart.coordinateDerivative (d F) i 0
            (HyperbolicChart.coordinateDerivative (d F) i 0 f) p +
          HyperbolicChart.coordinateDerivative (d F) i 1
            (HyperbolicChart.coordinateDerivative (d F) i 1 f) p)) := by
    intro i
    have h22 := contDiff_coordinateDerivative f hf i 2
    have h00 := contDiff_coordinateDerivative f hf i 0
    have h11 := contDiff_coordinateDerivative f hf i 1
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
        HyperbolicChart.coordinateDerivative (d F) i 2
          (HyperbolicChart.coordinateDerivative (d F) i 2 f) p) :=
      contDiff_coordinateDerivative _ h22 i 2
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
        HyperbolicChart.coordinateDerivative (d F) i 0
          (HyperbolicChart.coordinateDerivative (d F) i 0 f) p) :=
      contDiff_coordinateDerivative _ h00 i 0
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
        HyperbolicChart.coordinateDerivative (d F) i 1
          (HyperbolicChart.coordinateDerivative (d F) i 1 f) p) :=
      contDiff_coordinateDerivative _ h11 i 1
    have he : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => (Real.exp (2 * p (i, 2)) : ℂ)) :=
      contDiff_exp_height i
    have h22' : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
        2 * HyperbolicChart.coordinateDerivative (d F) i 2 f p) :=
      (contDiff_const (c := (2 : ℂ))).mul h22
    exact (h2.neg.add h22').sub (he.mul (h0.add h1))
  simpa only [HyperbolicChart.laplacian] using ContDiff.sum (fun i _ => key i)

private theorem raw_laplacian_word_holomorphic (W : Set (KPContCotangentActualOverlap.M F)) (O : Set ℂ)
    (h : ℂ → KPContCotangentActualOverlap.M F → ℂ) (hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hh : RawCalculus.WordHolomorphic W O h) :
    RawCalculus.WordHolomorphic W O (fun s x => HyperbolicChart.laplacian (d F) (h s) x) := by
  have hd (i : Fin (d F)) (k : Fin 3) : RawCalculus.WordHolomorphic W O
      (fun s x => HyperbolicChart.coordinateDerivative (d F) i k (h s) x) :=
    RawCalculus.word_holomorphic_derivative W O h hh [HyperbolicChart.coordinateVector (d F) i k]
  have hdd (i : Fin (d F)) (k : Fin 3) : RawCalculus.WordHolomorphic W O
      (fun s x => HyperbolicChart.coordinateDerivative (d F) i k
        (HyperbolicChart.coordinateDerivative (d F) i k (h s)) x) :=
    RawCalculus.word_holomorphic_derivative W O _ (hd i k)
      [HyperbolicChart.coordinateVector (d F) i k]
  have sd (i : Fin (d F)) (k : Fin 3) : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞)
      (fun x => HyperbolicChart.coordinateDerivative (d F) i k (h s) x) :=
    fun s hz => contDiff_coordinateDerivative _ (hs s hz) i k
  have sdd (i : Fin (d F)) (k : Fin 3) : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞)
      (fun x => HyperbolicChart.coordinateDerivative (d F) i k
        (HyperbolicChart.coordinateDerivative (d F) i k (h s)) x) :=
    fun s hz => contDiff_coordinateDerivative _ (sd i k s hz) i k
  let t := fun (i : Fin (d F)) s x =>
    -HyperbolicChart.coordinateDerivative (d F) i 2
        (HyperbolicChart.coordinateDerivative (d F) i 2 (h s)) x +
      2 * HyperbolicChart.coordinateDerivative (d F) i 2 (h s) x -
    (Real.exp (2 * x (i, 2)) : ℂ) *
      (HyperbolicChart.coordinateDerivative (d F) i 0
          (HyperbolicChart.coordinateDerivative (d F) i 0 (h s)) x +
        HyperbolicChart.coordinateDerivative (d F) i 1
          (HyperbolicChart.coordinateDerivative (d F) i 1 (h s)) x)
  have st : ∀ i s, s ∈ O → ContDiff ℝ (⊤ : ℕ∞) (t i s) := by
    intro i s hz
    exact ((sdd i 2 s hz).neg.add (contDiff_const.mul (sd i 2 s hz))).sub
      ((contDiff_exp_height i).mul ((sdd i 0 s hz).add (sdd i 1 s hz)))
  have ht : ∀ i, RawCalculus.WordHolomorphic W O (t i) := by
    intro i
    have H1 := RawCalculus.word_holomorphic_neg W O _ (sdd i 2) (hdd i 2)
    have H2 := RawCalculus.word_holomorphic_mul W O _ (sd i 2) (hd i 2)
      (fun _ => (2 : ℂ)) contDiff_const
    have H3 := RawCalculus.word_holomorphic_add W O _ _ (sdd i 0) (sdd i 1) (hdd i 0) (hdd i 1)
    have H4 := RawCalculus.word_holomorphic_mul W O _
      (fun s hz => (sdd i 0 s hz).add (sdd i 1 s hz)) H3
      (fun x => (Real.exp (2 * x (i,2)) : ℂ)) (contDiff_exp_height i)
    have H5 := RawCalculus.word_holomorphic_add W O _ _
      (fun s hz => (sdd i 2 s hz).neg)
      (fun s hz => contDiff_const.mul (sd i 2 s hz)) H1 H2
    have H6 := RawCalculus.word_holomorphic_neg W O _
      (fun s hz => (contDiff_exp_height i).mul ((sdd i 0 s hz).add (sdd i 1 s hz))) H4
    exact RawCalculus.word_holomorphic_add W O _ _
      (fun s hz => (sdd i 2 s hz).neg.add (contDiff_const.mul (sd i 2 s hz)))
      (fun s hz => ((contDiff_exp_height i).mul ((sdd i 0 s hz).add (sdd i 1 s hz))).neg) H5 H6
  have H := RawCalculus.word_holomorphic_sum (Finset.univ.toList : List (Fin (d F))) W O t
    (fun i _ s hz => st i s hz) ht
  have he : (fun s x => ((Finset.univ.toList : List (Fin (d F))).map
      (fun i => t i s x)).sum) =
      (fun s x => HyperbolicChart.laplacian (d F) (h s) x) := by
    funext s x
    rw [Finset.sum_map_toList]
    rfl
  rw [he] at H
  exact H

private theorem cd_congr (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (he : f =ᶠ[𝓝 x] g)
    (i : Fin (d F)) (k : Fin 3) :
    HyperbolicChart.coordinateDerivative (d F) i k f x =
      HyperbolicChart.coordinateDerivative (d F) i k g x := by
  simp only [HyperbolicChart.coordinateDerivative]
  rw [he.fderiv_eq]

private theorem cd_eventuallyEq (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (he : f =ᶠ[𝓝 x] g)
    (i : Fin (d F)) (k : Fin 3) :
    (fun y => HyperbolicChart.coordinateDerivative (d F) i k f y) =ᶠ[𝓝 x]
      (fun y => HyperbolicChart.coordinateDerivative (d F) i k g y) := by
  filter_upwards [he.eventuallyEq_nhds] with y hy using cd_congr f g y hy i k

private theorem laplacian_congr (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (he : f =ᶠ[𝓝 x] g) :
    HyperbolicChart.laplacian (d F) f x = HyperbolicChart.laplacian (d F) g x := by
  unfold HyperbolicChart.laplacian
  apply Finset.sum_congr rfl
  intro i _
  have h22 := cd_eventuallyEq f g x he i 2
  have h00 := cd_eventuallyEq f g x he i 0
  have h11 := cd_eventuallyEq f g x he i 1
  rw [cd_congr _ _ x h22 i 2, cd_congr f g x he i 2,
    cd_congr _ _ x h00 i 0, cd_congr _ _ x h11 i 1]

private theorem raw_test_laplacian_chart_holomorphic
    (φ : ℂ → S_U F ζ hζ U R P H) (O : Set ℂ)
    (a : ActualChart (U := U) (H := H))
    (hh : KPContActualCompactSectionL2Jets.ChartHolomorphicOn a
      (fun s => scalarSections (φ s)) O) :
    KPContActualCompactSectionL2Jets.ChartHolomorphicOn a
      (fun s => scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U (φ s)))) O := by
  let h := fun s => (isotropyChart a).coefficient (scalarSections (φ s))
  have hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s) :=
    fun s _ => raw_coefficient_smooth a _ (raw_test_smooth (φ s))
  have hw := RawCalculus.word_holomorphic_of_jets (omega a) (raw_omega_open a) O h hs hh
  have hl := raw_laplacian_word_holomorphic (omega a) O h hs hw
  have he : ∀ s y, y ∈ omega a → (isotropyChart a).coefficient
      (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U (φ s)))) y =
        HyperbolicChart.laplacian (d F) (h s) y := by
    intro s y hy
    rw [raw_test_laplacian_coefficient (φ s) a ⟨y,hy⟩]
    apply laplacian_congr
    filter_upwards [(raw_omega_open a).mem_nhds hy] with z hz
    change (if hx : z ∈ omega a then (φ s).val a ⟨z,hx⟩ else 0) = h s z
    rw [dif_pos hz]
    exact (congrFun (congrFun (raw_test_representative (φ s)) a) ⟨z,hz⟩).symm
  intro K hK hKω n v
  obtain ⟨j,hj,hjval⟩ := RawCalculus.jets_of_word_holomorphic (omega a) (raw_omega_open a)
    O (fun s x => HyperbolicChart.laplacian (d F) (h s) x)
    (fun s hz => contDiff_laplacian _ (hs s hz)) hl K hK hKω n v
  refine ⟨j,hj,?_⟩
  intro s hz x
  rw [hjval s hz x]
  have hge : (fun y => HyperbolicChart.laplacian (d F) (h s) y) =ᶠ[𝓝 x.val]
      (isotropyChart a).coefficient
        (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
          (KPContActualSectorTestDifferentialDescent.D_U (φ s)))) :=
    Filter.eventually_of_mem ((raw_omega_open a).mem_nhds (hKω x.property))
      (fun y hy => (he s y hy).symm)
  rw [iteratedFDerivWithin_of_isOpen n (raw_omega_open a) (hKω x.property),
    iteratedFDerivWithin_of_isOpen n (raw_omega_open a) (hKω x.property)]
  have hgew : _ := hge.filter_mono (nhdsWithin_le_nhds (s := Set.univ))
  simpa only [iteratedFDerivWithin_univ] using
    congrArg (fun L => L v) (hgew.iteratedFDerivWithin_eq (𝕜 := ℝ) hge.self_of_nhds n)

private theorem raw_coordinate_word (w : List (Fin (d F) × Fin 3)) (u : KPContCotangentActualOverlap.M F → ℂ) :
    RightFrame.PullbackWords.directionalWord
      (fun i _ => HyperbolicChart.coordinateVector (d F) i.1 i.2) w u =
    RightFrame.PullbackWords.constantDirectionWord
      (w.map (fun i => HyperbolicChart.coordinateVector (d F) i.1 i.2)) u := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons, RightFrame.PullbackWords.constantDirectionWord,
      RightFrame.PullbackWords.directionalWord] at *; rw [ih]

private theorem raw_coordinate_parameter_commute (W : Set (KPContCotangentActualOverlap.M F)) (hW : IsOpen W)
    (O : Set ℂ) (hO : IsOpen O) (h : ℂ → KPContCotangentActualOverlap.M F → ℂ)
    (hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hh : RawCalculus.WordHolomorphic W O h)
    (k : ℕ) (s : ℂ) (hz : s ∈ O) (w : List (Fin (d F) × Fin 3)) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ W) :
    RightFrame.PullbackWords.directionalWord
      (fun i _ => HyperbolicChart.coordinateVector (d F) i.1 i.2) w
        (fun y => iteratedDerivWithin k (fun z => h z y) O s) x =
      iteratedDerivWithin k (fun z => RightFrame.PullbackWords.directionalWord
        (fun i _ => HyperbolicChart.coordinateVector (d F) i.1 i.2) w (h z) x) O s := by
  apply RawCauchy.parameter_word_commute W hW
    (fun i _ => HyperbolicChart.coordinateVector (d F) i.1 i.2)
    (fun _ => contDiffOn_const) ?_ O hO h (fun z hz => (hs z hz).contDiffOn) ?_ ?_ k s hz w x hx
  · intro y hy
    refine ⟨(EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℝ).toBasis, ?_⟩
    intro i
    change EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℝ i = _
    rw [EuclideanSpace.basisFun_apply]
    ext j
    simp [PiLp.single_apply, HyperbolicChart.coordinateVector]
  · intro w K hK hKW
    simp_rw [raw_coordinate_word]
    exact RawCauchy.joint_of_compact_family O W _
      (hh (w.map (fun i => HyperbolicChart.coordinateVector (d F) i.1 i.2))) K hK hKW
  · intro w y hy
    simp_rw [raw_coordinate_word]
    exact RawCauchy.point_of_compact_family O W _
      (hh (w.map (fun i => HyperbolicChart.coordinateVector (d F) i.1 i.2))) y hy

private theorem raw_coordinate_parameter_smooth (W : Set (KPContCotangentActualOverlap.M F)) (O : Set ℂ) (hO : IsOpen O)
    (h : ℂ → KPContCotangentActualOverlap.M F → ℂ) (hh : RawCalculus.WordHolomorphic W O h)
    (w : List (Fin (d F) × Fin 3)) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ W) (k : ℕ) :
    ContDiffOn ℂ k (fun z => RightFrame.PullbackWords.directionalWord
      (fun i _ => HyperbolicChart.coordinateVector (d F) i.1 i.2) w (h z) x) O := by
  simp_rw [raw_coordinate_word]
  exact (RawCauchy.point_of_compact_family O W _
    (hh (w.map (fun i => HyperbolicChart.coordinateVector (d F) i.1 i.2))) x hx).contDiffOn hO

private theorem raw_laplacian_parameter_commute (W : Set (KPContCotangentActualOverlap.M F)) (hW : IsOpen W)
    (O : Set ℂ) (hO : IsOpen O) (h : ℂ → KPContCotangentActualOverlap.M F → ℂ)
    (hs : ∀ s ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hh : RawCalculus.WordHolomorphic W O h)
    (k : ℕ) (s : ℂ) (hz : s ∈ O) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ W) :
    HyperbolicChart.laplacian (d F)
      (fun y => iteratedDerivWithin k (fun z => h z y) O s) x =
      iteratedDerivWithin k (fun z => HyperbolicChart.laplacian (d F) (h z) x) O s := by
  have hd (i : Fin (d F)) (j : Fin 3) :=
    raw_coordinate_parameter_commute W hW O hO h hs hh k s hz [(i,j)] x hx
  have hdd (i : Fin (d F)) (j : Fin 3) :=
    raw_coordinate_parameter_commute W hW O hO h hs hh k s hz [(i,j),(i,j)] x hx
  have sd (i : Fin (d F)) (j : Fin 3) : ContDiffOn ℂ k
      (fun z => HyperbolicChart.coordinateDerivative (d F) i j (h z) x) O :=
    raw_coordinate_parameter_smooth W O hO h hh [(i,j)] x hx k
  have sdd (i : Fin (d F)) (j : Fin 3) : ContDiffOn ℂ k
      (fun z => HyperbolicChart.coordinateDerivative (d F) i j
        (HyperbolicChart.coordinateDerivative (d F) i j (h z)) x) O :=
    raw_coordinate_parameter_smooth W O hO h hh [(i,j),(i,j)] x hx k
  simp only [RightFrame.PullbackWords.directionalWord] at hd hdd
  change (∀ i j, HyperbolicChart.coordinateDerivative (d F) i j
    (fun y => iteratedDerivWithin k (fun z => h z y) O s) x = _) at hd
  change (∀ i j, HyperbolicChart.coordinateDerivative (d F) i j
    (HyperbolicChart.coordinateDerivative (d F) i j
      (fun y => iteratedDerivWithin k (fun z => h z y) O s)) x = _) at hdd
  unfold HyperbolicChart.laplacian
  rw [iteratedDerivWithin_fun_sum hz hO.uniqueDiffOn
    (fun i _ => (((sdd i 2).neg.add (contDiffOn_const.mul (sd i 2))).sub
      (contDiffOn_const.mul ((sdd i 0).add (sdd i 1)))).contDiffWithinAt hz)]
  apply Finset.sum_congr rfl
  intro i hi
  conv_rhs =>
    change iteratedDerivWithin k
      ((fun z => -HyperbolicChart.coordinateDerivative (d F) i 2
        (HyperbolicChart.coordinateDerivative (d F) i 2 (h z)) x +
        2 * HyperbolicChart.coordinateDerivative (d F) i 2 (h z) x) -
       (fun z => (Real.exp (2 * x (i,2)) : ℂ) *
        (HyperbolicChart.coordinateDerivative (d F) i 0
          (HyperbolicChart.coordinateDerivative (d F) i 0 (h z)) x +
         HyperbolicChart.coordinateDerivative (d F) i 1
          (HyperbolicChart.coordinateDerivative (d F) i 1 (h z)) x))) O s
  rw [iteratedDerivWithin_sub hz hO.uniqueDiffOn
    (((sdd i 2).neg.add ((contDiffOn_const (c := (2:ℂ))).mul (sd i 2))).contDiffWithinAt hz)
    (((contDiffOn_const (c := (Real.exp (2 * x (i,2)) : ℂ))).mul ((sdd i 0).add (sdd i 1))).contDiffWithinAt hz),
    iteratedDerivWithin_fun_add hz hO.uniqueDiffOn ((sdd i 2).neg.contDiffWithinAt hz)
      (((contDiffOn_const (c := (2:ℂ))).mul (sd i 2)).contDiffWithinAt hz),
    iteratedDerivWithin_fun_neg,
    iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_fun_add hz hO.uniqueDiffOn
      ((sdd i 0).contDiffWithinAt hz) ((sdd i 1).contDiffWithinAt hz)]
  simp only [HyperbolicChart.coordinateDerivative] at *
  rw [hd i 2, hdd i 2, hdd i 0, hdd i 1]
  rfl

open KPContSectorCoveredQuotientVocabulary
private theorem shrink_at (i : Fin (H.atlas U).componentCount) (p : SymmetricSpace F) :
    ∃ C : ActualChart (U := U) (H := H), C.component = i ∧ C.center = p ∧ p ∈ C.domain := by
  let O := Classical.choice (KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ U R P H i p)
  letI : Finite (MulAction.stabilizer
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) p) :=
    KPContSectorPhaseComponentCharts.chart_stabilizer_finite F ζ hζ U R P H i p O
  letI := Fintype.ofFinite (MulAction.stabilizer
    (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) p)
  obtain ⟨W, hWo, hpW, hWsub, hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) O.isOpen (Set.singleton_subset_iff.mpr O.center_mem)
  let V := ⋂ g : MulAction.stabilizer
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) p,
    (fun x : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • x) ⁻¹' W
  have hopen : IsOpen V := isOpen_iInter_of_finite fun g =>
    hWo.preimage (KPCuspSiegel.continuous_action F g.val.val)
  have hsub : V ⊆ W := by
    intro x hx
    simpa using Set.mem_iInter.mp hx (1 : MulAction.stabilizer
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) p)
  have hp : p ∈ V := by
    apply Set.mem_iInter.mpr; intro g
    change g.val • p ∈ W
    rw [MulAction.mem_stabilizer_iff.mp g.property]
    exact hpW (Set.mem_singleton p)
  refine ⟨⟨i, p, O, V, hopen, hWc.of_isClosed_subset isClosed_closure (closure_mono hsub),
    (closure_mono hsub).trans hWsub, ?_⟩, rfl, rfl, hp⟩
  intro g
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using Set.mem_iInter.mp hy (h * g)
  · intro hx
    refine ⟨(g.val : KPCuspArithmetic.PGL2 F)⁻¹ • x, ?_, smul_inv_smul _ _⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]
      using Set.mem_iInter.mp hx (h * g⁻¹)

private theorem raw_test_laplacian_parameter_jets
    (φ : ℕ → ℂ → S_U F ζ hζ U R P H) (O : Set ℂ) (hO : IsOpen O)
    (hj : ∀ k s, s ∈ O → ∀ i x,
      (scalarSections (φ k s) i).val x =
        iteratedDerivWithin k (fun t => (scalarSections (φ 0 t) i).val x) O s)
    (hh : ∀ a : ActualChart (U := U) (H := H),
      KPContActualCompactSectionL2Jets.ChartHolomorphicOn a (fun s => scalarSections (φ 0 s)) O)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) : ∀ i x,
      (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U (φ k s))) i).val x =
        iteratedDerivWithin k (fun t =>
          (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
            (KPContActualSectorTestDifferentialDescent.D_U (φ 0 t))) i).val x) O s := by
  intro i x
  obtain ⟨a,ha,hcenter,hx⟩ := shrink_at (F := F) (ζ := ζ) (hζ := hζ) i x
  let y := labeledAInv (placeEquiv F ζ hζ) x
  have hcoord : labeledA (placeEquiv F ζ hζ) y = x := by
    funext j
    simp only [y, labeledA, labeledAInv]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp
  have hy : y ∈ omega a := by change labeledA (placeEquiv F ζ hζ) y ∈ a.domain; rwa [hcoord]
  let h := fun t => (isotropyChart a).coefficient (scalarSections (φ 0 t))
  have hsm : ∀ t ∈ O, ContDiff ℝ (⊤ : ℕ∞) (h t) :=
    fun t _ => raw_coefficient_smooth a _ (raw_test_smooth (φ 0 t))
  have hw := RawCalculus.word_holomorphic_of_jets (omega a) (raw_omega_open a) O h hsm (hh a)
  have hk : (isotropyChart a).coefficient (scalarSections (φ k s)) =
      fun z => iteratedDerivWithin k (fun t => h t z) O s := by
    funext z
    dsimp only [h]
    simp only [raw_coefficient_formula]
    exact hj k s hs a.component _
  have hl : ∀ t m z, z ∈ omega a →
      (isotropyChart a).coefficient
        (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
          (KPContActualSectorTestDifferentialDescent.D_U (φ m t)))) z =
        HyperbolicChart.laplacian (d F)
          ((isotropyChart a).coefficient (scalarSections (φ m t))) z := by
    intro t m z hz
    rw [raw_test_laplacian_coefficient (φ m t) a ⟨z,hz⟩]
    apply laplacian_congr
    filter_upwards [(raw_omega_open a).mem_nhds hz] with v hv
    change (if hx : v ∈ omega a then (φ m t).val a ⟨v,hx⟩ else 0) = _
    rw [dif_pos hv]
    exact (congrFun (congrFun (raw_test_representative (φ m t)) a) ⟨v,hv⟩).symm
  have he := hl s k y hy
  rw [hk, raw_laplacian_parameter_commute (omega a) (raw_omega_open a) O hO h hsm hw k s hs y hy] at he
  have he' : (isotropyChart a).coefficient
      (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U (φ k s)))) y =
      iteratedDerivWithin k (fun t => (isotropyChart a).coefficient
        (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
          (KPContActualSectorTestDifferentialDescent.D_U (φ 0 t)))) y) O s := by
    rw [he]
    apply iteratedDerivWithin_congr (s := O) ?_ hs
    intro t ht
    exact (hl t 0 y hy).symm
  simp only [raw_coefficient_formula, hcoord] at he'
  change (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
      (KPContActualSectorTestDifferentialDescent.D_U (φ k s))) a.component).val x =
    iteratedDerivWithin k (fun t => (scalarSections (KPContActualSectorTestDifferentialDescent.δ_U
      (KPContActualSectorTestDifferentialDescent.D_U (φ 0 t))) a.component).val x) O s at he'
  rw [ha] at he'
  exact he'

end RawTestGeometry

section Actual
open KPContActualChamberThreeL2Tails
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
  KPContinuation.spectralDomain f χ)

private theorem incoming_cutoff_chart_holomorphic
    (a : KPContActualSectorSmoothTestModules.ActualChart
      (U := level F ζ hζ C R P H U) (H := H)) :
    KPContActualCompactSectionL2Jets.ChartHolomorphicOn a
      (fun t => (source.descent.cutoff t).val) V := by
  let ψ : KPContCotangentActualOverlap.M F → KPContLocalNorm.Space (KPCuspLogShape.dimension F * 3) :=
    fun x => WithLp.toLp 2 (fun k =>
      x (finProdFinEquiv.symm k |>.1 |> (KPContCotangentActualOverlap.placeEquiv F ζ hζ).symm,
        (finProdFinEquiv.symm k).2))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro k
    exact (EuclideanSpace.proj (𝕜 := ℝ)
      ((KPContCotangentActualOverlap.placeEquiv F ζ hζ).symm (finProdFinEquiv.symm k).1,
        (finProdFinEquiv.symm k).2)).contDiff
  have hcoords : ∀ x, KPContActualChartRestrictionDensity.coordinates F (ψ x) =
      KPContCotangentActualOverlap.labeledA (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x := by
    intro x
    have hp : ∀ i j, (finProdFinEquiv.symm (finProdFinEquiv (i,j)) :
        Fin (KPCuspLogShape.dimension F) × Fin 3) = (i,j) := fun _ _ => Equiv.symm_apply_apply _ _
    funext i
    apply Prod.ext
    · apply Complex.ext <;> change x ((KPContCotangentActualOverlap.placeEquiv F ζ hζ).symm
        (finProdFinEquiv.symm (finProdFinEquiv (i,_))).1,
        (finProdFinEquiv.symm (finProdFinEquiv (i,_))).2) = _
      all_goals rw [hp]; simp [KPContCotangentActualOverlap.labeledA, CotangentLogCoframe.A]
    · change x ((KPContCotangentActualOverlap.placeEquiv F ζ hζ).symm
        (finProdFinEquiv.symm (finProdFinEquiv (i,2))).1,
        (finProdFinEquiv.symm (finProdFinEquiv (i,2))).2) = _
      rw [hp]
      rfl
  let g := fun t => KPContActualAllCuspSource.chartCoefficient F ζ hζ C R P H U
    (source.descent.cutoff t) a.component
    (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ (level F ζ hζ C R P H U) 1)
  have hvalue : ∀ t x,
      g t (ψ x) = (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient
        (source.descent.cutoff t).val x := by
    intro t x
    unfold g KPContActualAllCuspSource.chartCoefficient
    rw [KPContActualChartRestrictionDensity.frameCoefficient_class]
    simp only [map_one, Circle.coe_one, one_mul]
    rw [show KPContSectorScalarLineAlgebra.S F ζ hζ (level F ζ hζ C R P H U) R P H
      (((KPContSectorSmoothFramesSupport.smoothS F ζ hζ (level F ζ hζ C R P H U) R P H).symm
        (source.descent.cutoff t)).val) = (source.descent.cutoff t).val from
        congrArg Subtype.val ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
          (level F ζ hζ C R P H U) R P H).apply_symm_apply _)]
    rw [hcoords]
    simp only [KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
      KPContCotangentActualOverlap.LiftedChart.coefficient,
      KPContCotangentActualOverlap.ChartKind.representative, map_one, Units.val_one, one_mul, one_smul]
  intro K hK hKω n v
  apply KPContActualChamberCasimirJets.normalSeries_compact_family_of_local V
    KPChamberL2Defect.chamber_isOpen (KPContCotangentOverlapRationalBranches.omega a)
    (fun t x => iteratedFDerivWithin ℝ n
      ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient
        (source.descent.cutoff t).val) (KPContCotangentOverlapRationalBranches.omega a) x v)
    ?_ K hK hKω
  intro x hx
  have hd : IsOpen (KPContActualChartRestrictionDensity.chartDomain F ζ hζ
      (level F ζ hζ C R P H U) R P H a.component a.center a.larger) :=
    a.larger.isOpen.preimage (KPContActualChartRestrictionDensity.coordinates F).continuous
  have hxD : ψ x ∈ KPContActualChartRestrictionDensity.chartDomain F ζ hζ
      (level F ζ hζ C R P H U) R P H a.component a.center a.larger := by
    change KPContActualChartRestrictionDensity.coordinates F (ψ x) ∈ a.larger.neighborhood
    rw [hcoords]
    exact a.closure_subset (subset_closure hx)
  obtain ⟨r,hr,hrD⟩ := Metric.mem_nhds_iff.mp (hd.mem_nhds hxD)
  let B : KPContLocalNorm.LocalBall (KPCuspLogShape.dimension F * 3) :=
    ⟨by simpa [KPCuspLogShape.dimension] using
      mul_pos (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.2 (by norm_num : (0:ℕ)<3),
      ψ x, r/2, by positivity⟩
  have hBD : KPContLocalCubeEmbedding.closedCarrier B ⊆
      KPContActualChartRestrictionDensity.chartDomain F ζ hζ
      (level F ζ hζ C R P H U) R P H a.component a.center a.larger :=
    (Metric.closedBall_subset_ball (by dsimp [B]; linarith)).trans hrD
  have hVs : V ⊆ KPContinuation.spectralDomain := by
    intro t ht
    change -(1:ℝ)/6 < t.re
    change (1:ℝ)/3 < t.re at ht
    linarith
  have hg : KPCutoffSource.ChartSmoothHolomorphicOn B g V := by
    have hh := (source.local_holomorphy a.component a.center a.larger
      (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ (level F ζ hζ C R P H U) 1) B hBD).1
    exact ⟨fun t hz => hh.1 t (hVs hz),
      fun C hC hCB m => by
        obtain ⟨j,hj,hjval⟩ := hh.2 C hC hCB m
        exact ⟨j,hj.mono hVs,
          fun t hz => hjval t (hVs hz)⟩⟩
  let D := ψ ⁻¹' B.carrier
  have hD : IsOpen D := Metric.isOpen_ball.preimage hψ.continuous
  have hxD' : x ∈ D := Metric.mem_ball_self B.radius_pos
  have hω : IsOpen (KPContCotangentOverlapRationalBranches.omega a) := by
    apply a.domain_open.preimage
    apply continuous_pi
    intro i
    exact (continuous_apply _).comp (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).continuous
  obtain ⟨C,hC,hxC,hCD⟩ := exists_compact_subset (hD.inter hω) ⟨hxD',hx⟩
  refine ⟨C,hC,hxC,fun y hy => (hCD hy).2,?_⟩
  obtain ⟨j,hj,hjval⟩ := compact_coordinate_jets_transport B V g hg D hD ψ hψ.contDiffOn
    (fun y hy => hy) C hC (fun y hy => (hCD hy).1) n v
  refine ⟨j,hj,?_⟩
  intro t hz y
  rw [hjval t hz y]
  have he : (g t ∘ ψ) = (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient
      (source.descent.cutoff t).val := funext (fun x => hvalue t x)
  rw [he, iteratedFDerivWithin_of_isOpen n hD ((hCD y.property).1),
    iteratedFDerivWithin_of_isOpen n hω ((hCD y.property).2)]

private theorem raw_defect_line_parameter_jets (k : ℕ) (s : ℂ) (hs : s ∈ V) :
    ∀ i x, (lineG F ζ hζ C R P H U ι f buffer χ source hι hf k s i).val x =
      iteratedDerivWithin k
        (fun t => (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 t i).val x -
          ((source.descent.cutoff t).val i).val x) V s := by
  intro i x
  rw [lineG, KPContSectorScalarLineAlgebra.S_apply]
  simp only [coveredG, dif_pos hs]
  change iteratedDerivWithin k (fun t => KPContActualChamberNormalSeries.E F ζ hζ U ι f t
      (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
        (Quotient.mk _ (x,(H.atlas (level F ζ hζ C R P H U)).representative i))) -
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.cutoff t)
        (Quotient.mk _ (x,(H.atlas (level F ζ hζ C R P H U)).representative i))) V s = _
  apply iteratedDerivWithin_congr (s := V) ?_ hs
  intro t ht
  have hE : (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 t i).val x =
      KPContActualChamberNormalSeries.E F ζ hζ U ι f t
        (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
          (Quotient.mk _ (x,(H.atlas (level F ζ hζ C R P H U)).representative i))) := by
    simp only [KPContActualChamberCasimirJets.lineJet, KPContSectorScalarLineAlgebra.S_apply,
      KPContActualChamberCasimirJets.coveredJet, dif_pos ht,
      KPContActualChamberCasimirJets.jet, iteratedDerivWithin_zero]
  have hC : KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.cutoff t)
      (Quotient.mk _ (x,(H.atlas (level F ζ hζ C R P H U)).representative i)) =
      ((source.descent.cutoff t).val i).val x := by
    unfold KPContActualCutoffSmoothDescent.scalar
    rw [← KPContSectorScalarLineAlgebra.S_apply F ζ hζ (level F ζ hζ C R P H U) R P H]
    change (((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
      (level F ζ hζ C R P H U) R P H)
      ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
        (level F ζ hζ C R P H U) R P H).symm (source.descent.cutoff t))).val i).val x = _
    rw [LinearEquiv.apply_symm_apply]
  change _ = (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 t i).val x -
    ((source.descent.cutoff t).val i).val x
  dsimp only
  rw [hE,hC]

private theorem raw_lineG_parameter_jets (k : ℕ) (s : ℂ) (hs : s ∈ V) :
    ∀ i x, (lineG F ζ hζ C R P H U ι f buffer χ source hι hf k s i).val x =
      iteratedDerivWithin k
        (fun t => (lineG F ζ hζ C R P H U ι f buffer χ source hι hf 0 t i).val x) V s := by
  intro i x
  rw [raw_defect_line_parameter_jets F ζ hζ C R P H U ι hι f hf buffer χ source k s hs]
  apply iteratedDerivWithin_congr (s := V) ?_ hs
  intro t ht
  exact (raw_defect_line_parameter_jets F ζ hζ C R P H U ι hι f hf buffer χ source 0 t ht i x).symm

private theorem raw_cutoff_parameter_jets
    (r : KPContActualSectorCutoffGraphLimit.Cutoffs
      (U := level F ζ hζ C R P H U) (H := H)) (n k : ℕ) (s : ℂ) (hs : s ∈ V) :
    ∀ i x,
      (KPContActualSectorSmoothTestModules.scalarSections
        (KPContActualSectorCutoffGraphLimit.cutoffTest r n
          (smoothG F ζ hζ C R P H U ι f buffer χ source hι hf k s)) i).val x =
      iteratedDerivWithin k
        (fun t => (KPContActualSectorSmoothTestModules.scalarSections
          (KPContActualSectorCutoffGraphLimit.cutoffTest r n
            (smoothG F ζ hζ C R P H U ι f buffer χ source hι hf 0 t)) i).val x) V s := by
  intro i x
  simp_rw [raw_cutoff_test_sections]
  change (r.rho n (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
      (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) i x) : ℂ) *
    (lineG F ζ hζ C R P H U ι f buffer χ source hι hf k s i).val x = _
  rw [raw_lineG_parameter_jets F ζ hζ C R P H U ι hι f hf buffer χ source k s hs i x]
  exact (iteratedDerivWithin_const_mul_field _ _).symm

private theorem raw_defect_chart_holomorphic
    (a : KPContActualSectorSmoothTestModules.ActualChart
      (U := level F ζ hζ C R P H U) (H := H)) :
    KPContActualCompactSectionL2Jets.ChartHolomorphicOn a
      (lineG F ζ hζ C R P H U ι f buffer χ source hι hf 0) V := by
  have hhol := raw_chart_sub a V
    (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0)
    (fun s => (source.descent.cutoff s).val)
    (fun s hs => KPContActualChamberCasimirJets.lineJet_smooth
      F ζ hζ C R P H U ι f hι hf 0 s hs)
    (fun s _ => (source.descent.cutoff s).property)
    (KPContActualChamberCasimirJets.actual_normal_series_chart_holomorphic
      F ζ hζ C R P H U ι f hι hf 0 a)
    (incoming_cutoff_chart_holomorphic F ζ hζ C R P H U ι f buffer χ source a)
  intro K hK hKω n v
  obtain ⟨j,hj,hjval⟩ := hhol K hK hKω n v
  refine ⟨j,hj,?_⟩
  intro s hs x
  rw [hjval s hs x]
  have he : lineG F ζ hζ C R P H U ι f buffer χ source hι hf 0 s =
      KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 s -
        (source.descent.cutoff s).val := by
    funext i
    apply Subtype.ext
    funext y
    exact raw_defect_line_parameter_jets F ζ hζ C R P H U ι hι f hf buffer χ source
      0 s hs i y
  rw [he]

end Actual

theorem raw_actual_cutoff_test_section_jets
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
      KPContinuation.spectralDomain f χ)
    (r : KPContActualSectorCutoffGraphLimit.Cutoffs
      (U := KPContActualAllCuspSource.level F ζ hζ C R P H U) (H := H)) (n : ℕ) :
    let φ := fun k s => KPContActualSectorCutoffGraphLimit.cutoffTest r n
      (KPContActualChamberThreeL2Tails.smoothG F ζ hζ C R P H U ι f buffer χ source hι hf k s)
    let σ := fun (b : Bool) k s => KPContActualSectorSmoothTestModules.scalarSections
      (if b then KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U (φ k s)) else φ k s)
    ∃ K : Set (KPContActualAllCuspSource.Base F ζ hζ C R P H U), IsCompact K ∧
      (∀ (b : Bool) s, s ∈ KPContActualChamberThreeL2Tails.V →
        KPContSectorSmoothFramesSupport.IsSmoothSections F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H (σ b 0 s) ∧
        tsupport (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H (σ b 0 s)) ⊆ K) ∧
      (∀ (b : Bool) (a : KPContActualSectorSmoothTestModules.ActualChart
          (U := KPContActualAllCuspSource.level F ζ hζ C R P H U) (H := H)),
        KPContActualCompactSectionL2Jets.ChartHolomorphicOn a (σ b 0)
          KPContActualChamberThreeL2Tails.V) ∧
      (∀ (b : Bool) (k : ℕ) (s : ℂ), s ∈ KPContActualChamberThreeL2Tails.V → ∀ i x,
        (σ b k s i).val x = iteratedDerivWithin k (fun t => (σ b 0 t i).val x)
          KPContActualChamberThreeL2Tails.V s) := by
  intro φ σ
  have hh : ∀ a : KPContActualSectorSmoothTestModules.ActualChart
      (U := KPContActualAllCuspSource.level F ζ hζ C R P H U) (H := H),
      KPContActualCompactSectionL2Jets.ChartHolomorphicOn a
        (fun s => KPContActualSectorSmoothTestModules.scalarSections (φ 0 s))
        KPContActualChamberThreeL2Tails.V := by
    intro a
    exact raw_cutoff_chart_holomorphic r n
      (KPContActualChamberThreeL2Tails.smoothG F ζ hζ C R P H U ι f buffer χ source hι hf 0)
      KPContActualChamberThreeL2Tails.V a
      (raw_defect_chart_holomorphic F ζ hζ C R P H U ι hι f hf buffer χ source a)
  refine ⟨tsupport (r.rho n), r.compact_support n, ?_, ?_, ?_⟩
  · intro b s hs
    exact raw_cutoff_test_common_support r n
      (KPContActualChamberThreeL2Tails.smoothG F ζ hζ C R P H U ι f buffer χ source hι hf 0 s) b
  · intro b a
    cases b
    · exact hh a
    · exact raw_test_laplacian_chart_holomorphic (φ 0) KPContActualChamberThreeL2Tails.V a (hh a)
  · intro b k s hs
    cases b
    · exact raw_cutoff_parameter_jets F ζ hζ C R P H U ι hι f hf buffer χ source r n k s hs
    · exact raw_test_laplacian_parameter_jets φ KPContActualChamberThreeL2Tails.V
        KPChamberL2Defect.chamber_isOpen
        (fun k s hs => raw_cutoff_parameter_jets F ζ hζ C R P H U ι hι f hf buffer χ source r n k s hs)
        hh k s hs

end DedekindZetaZeroFree.KPContActualChamberGraphHolomorphy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chamber.GraphHolomorphy
section








noncomputable section
open scoped Classical NumberField BigOperators ContDiff
open MeasureTheory Topology Filter
set_option maxHeartbeats 2400000

namespace DedekindZetaZeroFree.KPContActualChamberGraphHolomorphy

section CompactClassIdentification
open KPContActualCompactSectionL2Jets
open KPContSectorSmoothFramesSupport
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem compact_section_classes_successor_derivatives
    (O : Set ℂ) (hO : IsOpen O)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (w : ℂ → Sections F ζ hζ U R P H) (hc : Conclusions w O K)
    (wk : ℕ → ℂ → Sections F ζ hζ U R P H)
    (hd : ∀ k s, s ∈ O → ∀ i x,
      (wk k s i).val x = iteratedDerivWithin k (fun t => (w t i).val x) O s)
    (W : ℕ → ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hW : ∀ k s, s ∈ O → Represents (W k s) (wk k s)) :
    ∀ k s, s ∈ O → HasDerivWithinAt (W k) (W (k+1) s) O s := by
  obtain ⟨v,V,hv0,hsupp,hvder,hrep,hhol,hiter,hbound,hframe,hlift⟩ := hc
  have hsame : ∀ k s, s ∈ O → wk k s = v k s := by
    intro k s hs
    funext i
    apply Subtype.ext
    funext x
    exact (hd k s hs i x).trans (hvder k s hs i x).symm
  have hclasses : ∀ k, Set.EqOn (W k) (V k) O := by
    intro k s hs
    apply represents_unique (hW k s hs)
    rw [hsame k s hs]
    exact (hrep k s hs).1
  have hstep : ∀ k s, s ∈ O → HasDerivWithinAt (V k) (V (k+1) s) O s := by
    intro k s hs
    have he : derivWithin (V k) O s = V (k+1) s := by
      rw [← hiter (k+1) s hs, iteratedDerivWithin_succ]
      exact (derivWithin_congr (fun t ht => hiter k t ht) (hiter k s hs)).symm
    exact he ▸ (hhol k s hs).hasDerivWithinAt
  intro k s hs
  have hh := (hstep k s hs).congr (fun t ht => hclasses k ht) (hclasses k hs)
  have he : W (k+1) s = V (k+1) s := hclasses (k+1) hs
  exact he.symm ▸ hh

theorem actual_test_iota_represents
    (φ : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    Represents (KPContActualSectorTestEmbeddings.iota φ)
      (KPContActualSectorSmoothTestModules.scalarSections φ) := by
  have hspec := Classical.choose_spec (KPContActualSectorSmoothTestModules.scalar_gluing φ)
  have hmeas : Measurable (KPContActualSectorSmoothTestModules.scalarCovered φ).val := by
    exact ((KPContSectorLineL2Isometry.continuous_iff F ζ hζ U R P H _).mp
      (fun i => (hspec.1.1 i).continuous)).measurable
  let b : KPContSectorLineL2Isometry.BorelL2Scalars F ζ hζ U R :=
    ⟨KPContActualSectorSmoothTestModules.scalarCovered φ,
      hmeas, KPContActualSectorTestEmbeddings.scalar_memLp φ⟩
  have he : KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ U R P H b =
      KPContActualSectorTestEmbeddings.iota φ := by
    apply Subtype.ext
    exact KPContSectorLineL2Isometry.scalarEmbedding_coe F ζ hζ U R P H b
  have hval : (KPContSectorLineL2Isometry.borelS F ζ hζ U R P H b).val =
      KPContActualSectorSmoothTestModules.scalarSections φ := by
    change KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
      (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H
        (KPContActualSectorSmoothTestModules.scalarSections φ)) = _
    rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply]
  rw [← he, ← hval]
  exact toSector_represents (KPContSectorLineL2Isometry.borelS F ζ hζ U R P H b)

theorem actual_test_graph_successor_of_section_jets
    (O : Set ℂ) (hO : IsOpen O) (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (φ : ℕ → ℂ → KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (hc : Conclusions (fun s => KPContActualSectorSmoothTestModules.scalarSections (φ 0 s)) O K)
    (hΔc : Conclusions (fun s => KPContActualSectorSmoothTestModules.scalarSections
      (KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U (φ 0 s)))) O K)
    (hd : ∀ k s, s ∈ O → ∀ i x,
      (KPContActualSectorSmoothTestModules.scalarSections (φ k s) i).val x =
        iteratedDerivWithin k (fun t =>
          (KPContActualSectorSmoothTestModules.scalarSections (φ 0 t) i).val x) O s)
    (hΔd : ∀ k s, s ∈ O → ∀ i x,
      (KPContActualSectorSmoothTestModules.scalarSections
        (KPContActualSectorTestDifferentialDescent.δ_U
          (KPContActualSectorTestDifferentialDescent.D_U (φ k s))) i).val x =
        iteratedDerivWithin k (fun t =>
          (KPContActualSectorSmoothTestModules.scalarSections
            (KPContActualSectorTestDifferentialDescent.δ_U
              (KPContActualSectorTestDifferentialDescent.D_U (φ 0 t))) i).val x) O s) :
    ∀ k s, s ∈ O → HasDerivWithinAt
      (fun t => (KPContActualSectorTestEmbeddings.iota (φ k t),
        KPContActualSectorTestEmbeddings.iota (KPContActualSectorTestDifferentialDescent.δ_U
          (KPContActualSectorTestDifferentialDescent.D_U (φ k t)))))
      (KPContActualSectorTestEmbeddings.iota (φ (k+1) s),
        KPContActualSectorTestEmbeddings.iota (KPContActualSectorTestDifferentialDescent.δ_U
          (KPContActualSectorTestDifferentialDescent.D_U (φ (k+1) s)))) O s := by
  have hv := compact_section_classes_successor_derivatives O hO K _ hc
    (fun k s => KPContActualSectorSmoothTestModules.scalarSections (φ k s)) hd
    (fun k s => KPContActualSectorTestEmbeddings.iota (φ k s))
    (fun k s _ => actual_test_iota_represents (φ k s))
  have hδ := compact_section_classes_successor_derivatives O hO K _ hΔc
    (fun k s => KPContActualSectorSmoothTestModules.scalarSections
      (KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U (φ k s)))) hΔd
    (fun k s => KPContActualSectorTestEmbeddings.iota
      (KPContActualSectorTestDifferentialDescent.δ_U
        (KPContActualSectorTestDifferentialDescent.D_U (φ k s))))
    (fun k s _ => actual_test_iota_represents _)
  exact fun k s hs => (hv k s hs).prodMk (hδ k s hs)

theorem finite_actual_chart_cover
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K) :
    ∃ (m : ℕ) (charts : Fin m → KPContActualSectorSmoothTestModules.ActualChart (U := U) (H := H)),
      K ⊆ ⋃ i, (charts i).baseDomain := by
  obtain ⟨_,hc⟩ := kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H
  let c := Classical.choice hc
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover (fun n => (c.chart n).baseDomain)
    (fun n => (c.properties n).base_open) (by rw [c.covers]; exact Set.subset_univ K)
  refine ⟨I.card,fun i => c.chart ((I.equivFin.symm i).val),?_⟩
  intro x hx
  obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp (hI hx)
  exact Set.mem_iUnion.mpr ⟨I.equivFin ⟨j,hj⟩, by simpa only [Equiv.symm_apply_apply] using hxj⟩

end CompactClassIdentification

section CoordinateConversion
open KPContLocalNorm

end CoordinateConversion

private theorem graph_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Submodule ℂ E) (g : ℂ → p) (g' : p) (O : Set ℂ) (s : ℂ) (hs : s ∈ O)
    (hd : HasDerivWithinAt (fun z => (g z : E)) (g' : E) O s) :
    HasDerivWithinAt g g' O s := by
  have hc : ContinuousWithinAt g O s :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hd.continuousWithinAt
  have hcomp : p.subtypeL ∘ g =ᶠ[𝓝[O] s] (fun z => (g z : E)) := Filter.EventuallyEq.rfl
  have hh : HasFDerivWithinAt (fun z => (g z : E))
      (p.subtypeL ∘L (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) g')) O s := by
    convert hd.hasFDerivWithinAt using 1
    ext
    simp [ContinuousLinearMap.toSpanSingleton]
  have hf := HasFDerivWithinAt.of_comp_of_isEmbedding
    (t := Set.univ) (g := g) (f := p.subtypeL)
    (hc.tendsto.mono_right (by simp))
    p.subtypeL.hasFDerivWithinAt
    Topology.IsEmbedding.subtypeVal hh hcomp hs
  simpa using hf.hasDerivWithinAt

private theorem jets_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : ℕ → ℂ → E) (O : Set ℂ)
    (hd : ∀ k, DifferentiableOn ℂ (u k) O)
    (hi : ∀ k s, s ∈ O → iteratedDerivWithin k (u 0) O s = u k s)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) : HasDerivWithinAt (u k) (u (k+1) s) O s := by
  have hD : derivWithin (u k) O s = u (k+1) s := by
    rw [← hi (k+1) s hs, iteratedDerivWithin_succ]
    exact (derivWithin_congr (hi k) (hi k s hs)).symm
  exact hD ▸ (hd k s hs).hasDerivWithinAt

private theorem jets_identification {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : ℕ → ℂ → E) (O : Set ℂ) (hO : UniqueDiffOn ℂ O)
    (hd : ∀ k s, s ∈ O → HasDerivWithinAt (u k) (u (k+1) s) O s) :
    ∀ k s, s ∈ O → iteratedDerivWithin k (u 0) O s = u k s := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro s hs
    rw [iteratedDerivWithin_succ]
    rw [derivWithin_congr ih (ih s hs)]
    exact (hd k s hs).derivWithin (hO s hs)

theorem successor_derivatives_of_locally_uniform_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (O : Set ℂ) (hO : IsOpen O) (f : ℕ → ℕ → ℂ → E) (u : ℕ → ℂ → E)
    (hlim : ∀ k, TendstoLocallyUniformlyOn (fun n => f n k) (u k) (atTop : Filter ℕ) O)
    (hstep : ∀ n k s, s ∈ O → HasDerivWithinAt (f n k) (f n (k+1) s) O s) :
    ∀ k s, s ∈ O → HasDerivWithinAt (u k) (u (k+1) s) O s := by
  have hhol : ∀ n k, DifferentiableOn ℂ (f n k) O :=
    fun n k s hs => (hstep n k s hs).differentiableWithinAt
  intro k s hs
  have hd := (hlim k).differentiableOn (Eventually.of_forall (fun n => hhol n k)) hO
  have hderlim := ((hlim k).deriv (Eventually.of_forall (fun n => hhol n k)) hO).tendsto_at hs
  have hder : ∀ n, deriv (f n k) s = f n (k+1) s := by
    intro n
    rw [← derivWithin_of_isOpen hO hs]
    exact (hstep n k s hs).derivWithin (hO.uniqueDiffWithinAt hs)
  have heq : deriv (u k) s = u (k+1) s := by
    apply tendsto_nhds_unique hderlim
    simpa only [Function.comp_apply, hder] using (hlim (k+1)).tendsto_at hs
  have hhd := (hd s hs).hasDerivWithinAt
  rwa [derivWithin_of_isOpen hO hs, heq] at hhd

open KPContActualChamberThreeL2Tails

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (level F ζ hζ C R P H U) R P H)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
  KPContinuation.spectralDomain f χ)
variable {r : KPContActualSectorCutoffGraphLimit.Cutoffs
  (U := level F ζ hζ C R P H U) (H := H)}
variable (domainEquations : KPContActualChamberDomainEquations.Properties
  F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source r)

local notation "Δ" => KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ
  (level F ζ hζ C R P H U) R P H μG hμG hR realization
local notation "u" => UJet F ζ hζ C R P H U ι f buffer χ source hι hf
local notation "h" => HJet F ζ hζ C R P H U ι f buffer χ source hι hf

def ZJet (k : ℕ) (s : ℂ) : Sector F ζ hζ C R P H U × Sector F ζ hζ C R P H U :=
  if hs : s ∈ V then
    (u k s, (Δ) ⟨u k s, domainEquations.mem_domain k s hs⟩)
  else 0

def graphJet (k : ℕ) (s : ℂ) : (Δ).graph :=
  ⟨ZJet F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source
      domainEquations k s, by
    by_cases hs : s ∈ V
    · simp only [ZJet, dif_pos hs]
      exact LinearPMap.mem_graph (Δ) ⟨u k s, domainEquations.mem_domain k s hs⟩
    · simp only [ZJet, dif_neg hs]
      exact Submodule.zero_mem _⟩

local notation "z" => ZJet F ζ hζ C R P H U μG hμG hR realization
  ι hι f hf buffer χ source domainEquations
local notation "zg" => graphJet F ζ hζ C R P H U μG hμG hR realization
  ι hι f hf buffer χ source domainEquations

structure Properties : Prop where
  value_holomorphic : ∀ k : ℕ, DifferentiableOn ℂ (u k) V
  product_holomorphic : ∀ k : ℕ, DifferentiableOn ℂ (z k) V
  value_derivatives : ∀ (k : ℕ) (s : ℂ), s ∈ V →
    iteratedDerivWithin k (u 0) V s = u k s
  product_derivatives : ∀ (k : ℕ) (s : ℂ), s ∈ V →
    iteratedDerivWithin k (z 0) V s = z k s

  graph_holomorphic : ∀ k : ℕ, DifferentiableOn ℂ (zg k) V
  graph_inclusion : ∀ (k : ℕ) (s : ℂ),
    (zg k s : Sector F ζ hζ C R P H U × Sector F ζ hζ C R P H U) = z k s
  graph_derivatives : ∀ (k : ℕ) (s : ℂ), s ∈ V →
    iteratedDerivWithin k (zg 0) V s = zg k s

  graph_closed : (Δ).IsClosed
  graph_complete : CompleteSpace (Δ).graph

  graph_norm_equivalence : ∀ x : (Δ).graph,
    ‖x‖ ≤ ‖x.val.1‖ + ‖x.val.2‖ ∧ ‖x.val.1‖ + ‖x.val.2‖ ≤ 2 * ‖x‖
  derivative_mem_domain : ∀ (k : ℕ) (s : ℂ), s ∈ V →
    iteratedDerivWithin k (u 0) V s ∈ (Δ).domain

  derivative_graph_bounds : ∀ (L : Set ℂ), IsCompact L → ∀ (hL : L ⊆ V) (k : ℕ),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℂ) (hs : s ∈ L),
      KPChamberL2Defect.graphNorm (Δ)
        ⟨iteratedDerivWithin k (u 0) V s, derivative_mem_domain k s (hL hs)⟩ ≤ B

  differentiated_equation : ∀ (k : ℕ) (s : ℂ) (hs : s ∈ V),
    (Δ) ⟨iteratedDerivWithin k (u 0) V s, derivative_mem_domain k s hs⟩ -
      KPContActualChamberCasimirJets.lambda F s • iteratedDerivWithin k (u 0) V s =
    -h k s + ∑ j ∈ Finset.Icc 1 (min k 2),
      ((Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s) •
        iteratedDerivWithin (k-j) (u 0) V s

theorem actual_graph_pairs_tendsto_locally_uniformly (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n s => KPContActualSectorCutoffGraphLimit.graphPair μG hμG hR realization r n
        (smoothG F ζ hζ C R P H U ι f buffer χ source hι hf k s))
      (z k) (atTop : Filter ℕ) V := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact KPChamberL2Defect.chamber_isOpen]
  intro L hLV hL
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := domainEquations.uniform_graph_limit L hL hLV k ε hε
  filter_upwards [eventually_ge_atTop N] with n hn s hs
  have hb := hN n hn s hs
  have he : z k s = (u k s, (Δ) ⟨u k s, domainEquations.mem_domain k s (hLV hs)⟩) := by
    simp only [ZJet, dif_pos (hLV hs)]
  rw [he, dist_comm]
  exact hb

theorem properties_of_product_jets
    (hhol : ∀ k : ℕ, DifferentiableOn ℂ (z k) V)
    (hjets : ∀ (k : ℕ) (s : ℂ), s ∈ V →
      iteratedDerivWithin k (z 0) V s = z k s) :
    Properties F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source domainEquations := by
  have hV : IsOpen V := KPChamberL2Defect.chamber_isOpen
  have hstep := jets_step z V hhol hjets
  have hfirst : ∀ k, Set.EqOn (fun s => (z k s).1) (u k) V := by
    intro k s hs
    simp only [ZJet, dif_pos hs]
  have hvalue : ∀ k s, s ∈ V → HasDerivWithinAt (u k) (u (k+1) s) V s := by
    intro k s hs
    have hp := (ContinuousLinearMap.fst ℂ (Sector F ζ hζ C R P H U)
      (Sector F ζ hζ C R P H U)).hasFDerivAt.comp_hasDerivWithinAt s (hstep k s hs)
    have hp' : HasDerivWithinAt (fun z' => (z k z').1) (u (k+1) s) V s := by
      change HasDerivWithinAt (fun z' => (z k z').1) (z (k+1) s).1 V s at hp
      have he : (z (k+1) s).1 = u (k+1) s := hfirst (k+1) hs
      exact he ▸ hp
    exact hp'.congr (fun t ht => (hfirst k ht).symm) (hfirst k hs).symm
  have hvid := jets_identification u V hV.uniqueDiffOn hvalue
  have hgstep : ∀ k s, s ∈ V → HasDerivWithinAt (zg k) (zg (k+1) s) V s := by
    intro k s hs
    exact graph_deriv (Δ).graph (zg k) (zg (k+1) s) V s hs (hstep k s hs)
  have hgid := jets_identification zg V hV.uniqueDiffOn hgstep
  have hclosed : (Δ).IsClosed :=
    (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG
      (level F ζ hζ C R P H U) R hR P H realization).friedrichs.laplacian_closed
  have hmem : ∀ k s, s ∈ V → iteratedDerivWithin k (u 0) V s ∈ (Δ).domain := by
    intro k s hs
    rw [hvid k s hs]
    exact domainEquations.mem_domain k s hs
  refine {
    value_holomorphic := fun k s hs => (hvalue k s hs).differentiableWithinAt
    product_holomorphic := hhol
    value_derivatives := hvid
    product_derivatives := hjets
    graph_holomorphic := ?_
    graph_inclusion := fun _ _ => rfl
    graph_derivatives := hgid
    graph_closed := hclosed
    graph_complete := hclosed.isComplete.completeSpace_coe
    graph_norm_equivalence := ?_
    derivative_mem_domain := hmem
    derivative_graph_bounds := ?_
    differentiated_equation := ?_ }
  · intro k s hs
    exact (hgstep k s hs).hasFDerivWithinAt.differentiableWithinAt
  · intro x
    change max ‖x.val.1‖ ‖x.val.2‖ ≤ ‖x.val.1‖ + ‖x.val.2‖ ∧
      ‖x.val.1‖ + ‖x.val.2‖ ≤ 2 * max ‖x.val.1‖ ‖x.val.2‖
    constructor
    · exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    · have ha := le_max_left ‖x.val.1‖ ‖x.val.2‖
      have hb := le_max_right ‖x.val.1‖ ‖x.val.2‖
      linarith
  · intro L hL hLV k
    obtain ⟨B, hB, hbound⟩ := domainEquations.uniform_bounds L hL hLV k
    refine ⟨B, hB, ?_⟩
    intro s hs
    simpa only [KPChamberL2Defect.graphNorm, hvid k s (hLV hs)] using (hbound s hs).2
  · intro k s hs
    simpa only [hvid k s hs, hvid (k-_) s hs] using domainEquations.equation k s hs

theorem properties_of_product_successor_derivatives
    (hstep : ∀ (k : ℕ) (s : ℂ), s ∈ V →
      HasDerivWithinAt (z k) (z (k+1) s) V s) :
    Properties F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source domainEquations := by
  apply properties_of_product_jets F ζ hζ C R P H U μG hμG hR realization
    ι hι f hf buffer χ source domainEquations
  · exact fun k s hs => (hstep k s hs).differentiableWithinAt
  · exact jets_identification z V KPChamberL2Defect.chamber_isOpen.uniqueDiffOn hstep

theorem properties_of_raw_compact_test_jets
    (hr : KPContActualSectorCutoffGraphLimit.Properties F ζ hζ
      (level F ζ hζ C R P H U) R P H μG hμG hR realization r)
    (hraw : ∀ n : ℕ,
      let φ := fun k s => KPContActualSectorCutoffGraphLimit.cutoffTest r n
        (smoothG F ζ hζ C R P H U ι f buffer χ source hι hf k s)
      let σ := fun (b : Bool) k s => KPContActualSectorSmoothTestModules.scalarSections
        (if b then KPContActualSectorTestDifferentialDescent.δ_U
          (KPContActualSectorTestDifferentialDescent.D_U (φ k s)) else φ k s)
      ∃ K : Set (Base F ζ hζ C R P H U), IsCompact K ∧
        (∀ (b : Bool) s, s ∈ V →
          KPContSectorSmoothFramesSupport.IsSmoothSections F ζ hζ
            (level F ζ hζ C R P H U) R P H (σ b 0 s) ∧
          tsupport (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ
            (level F ζ hζ C R P H U) R P H (σ b 0 s)) ⊆ K) ∧
        (∀ (b : Bool) (a : KPContActualSectorSmoothTestModules.ActualChart
            (U := level F ζ hζ C R P H U) (H := H)),
          KPContActualCompactSectionL2Jets.ChartHolomorphicOn a (σ b 0) V) ∧
        (∀ (b : Bool) (k : ℕ) (s : ℂ), s ∈ V → ∀ i x,
          (σ b k s i).val x = iteratedDerivWithin k (fun t => (σ b 0 t i).val x) V s)) :
    Properties F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source domainEquations := by
  apply properties_of_product_successor_derivatives F ζ hζ C R P H U μG hμG hR realization
    ι hι f hf buffer χ source domainEquations
  apply successor_derivatives_of_locally_uniform_limit V KPChamberL2Defect.chamber_isOpen
    (fun n k s => KPContActualSectorCutoffGraphLimit.graphPair μG hμG hR realization r n
      (smoothG F ζ hζ C R P H U ι f buffer χ source hι hf k s))
  · exact fun k => actual_graph_pairs_tendsto_locally_uniformly F ζ hζ C R P H U μG hμG hR realization
      ι hι f hf buffer χ source domainEquations k
  · intro n
    obtain ⟨K,hK,hsmooth,hholo,hder⟩ := hraw n
    obtain ⟨m,charts,hcover⟩ := finite_actual_chart_cover K hK
    let φ := fun k s => KPContActualSectorCutoffGraphLimit.cutoffTest r n
      (smoothG F ζ hζ C R P H U ι f buffer χ source hι hf k s)
    have hc (b : Bool) := (kp_cont_actual_compact_section_l2_jets F ζ hζ
      (level F ζ hζ C R P H U) R P H realization V KPChamberL2Defect.chamber_isOpen K hK
      (fun s => KPContActualSectorSmoothTestModules.scalarSections
        (if b then KPContActualSectorTestDifferentialDescent.δ_U
          (KPContActualSectorTestDifferentialDescent.D_U (φ 0 s)) else φ 0 s))
      (fun s hs => (hsmooth b s hs).1) (fun s hs => (hsmooth b s hs).2)
      m charts hcover (fun i => hholo b (charts i))).1
    have hstep := actual_test_graph_successor_of_section_jets V
      KPChamberL2Defect.chamber_isOpen K φ (hc false) (hc true) (hder false) (hder true)
    intro k s hs
    have he (k : ℕ) (t : ℂ) :
        KPContActualSectorCutoffGraphLimit.graphPair μG hμG hR realization r n
          (smoothG F ζ hζ C R P H U ι f buffer χ source hι hf k t) =
        (KPContActualSectorTestEmbeddings.iota (φ k t),
          KPContActualSectorTestEmbeddings.iota (KPContActualSectorTestDifferentialDescent.δ_U
            (KPContActualSectorTestDifferentialDescent.D_U (φ k t)))) := by
      apply Prod.ext
      · rfl
      · exact hr.test_action n _
    simpa only [he] using hstep k s hs

end DedekindZetaZeroFree.KPContActualChamberGraphHolomorphy

namespace DedekindZetaZeroFree

theorem kp_cont_actual_chamber_graph_holomorphy
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
      KPContinuation.spectralDomain f χ) :
    ∃ r : KPContActualSectorCutoffGraphLimit.Cutoffs
        (U := KPContActualAllCuspSource.level F ζ hζ C R P H U) (H := H),
      KPContActualSectorCutoffGraphLimit.Properties F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization r ∧
      ∃ domainEquations : KPContActualChamberDomainEquations.Properties
          F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source r,
        KPContActualChamberGraphHolomorphy.Properties
          F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source domainEquations := by
  obtain ⟨r, hr, domainEquations⟩ := kp_cont_actual_chamber_domain_equations
    F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source
  refine ⟨r, hr, domainEquations, ?_⟩
  apply KPContActualChamberGraphHolomorphy.properties_of_raw_compact_test_jets
    F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source domainEquations hr

  intro n
  exact KPContActualChamberGraphHolomorphy.raw_actual_cutoff_test_section_jets
    F ζ hζ C R P H U ι hι f hf buffer χ source r n

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chamber.FriedrichsDomainDefect
section






noncomputable section
open scoped Classical NumberField BigOperators ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualChamberDomainDefect

abbrev V : Set ℂ := KPContActualChamberNormalSeries.V

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

abbrev level := KPContActualAllCuspSource.level F ζ hζ C R P H U
abbrev Covered := KPContActualAllCuspSource.Covered F ζ hζ C R P H U
abbrev Sector := KPContActualAllCuspSource.Sector F ζ hζ C R P H U
abbrev SmoothSections := KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
abbrev measure := KPContActualAllCuspSource.measure F ζ hζ C R P H U

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S)

def seriesScalar (s : ℂ) : Covered F ζ hζ C R P H U → ℂ :=
  KPChamberL2Defect.series (KPContActualChamberNormalSeries.lift F ζ hζ)
    (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U)
    (KPContActualSphericalFlatStage.L F ζ hζ U ι) f s

variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U →
  KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B
  KPContinuation.spectralDomain f χ)

def defectScalar (s : ℂ) : Covered F ζ hζ C R P H U → ℂ :=
  seriesScalar F ζ hζ C R P H U ι f s -
    KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.cutoff s)

def sourceScalar (s : ℂ) : Covered F ζ hζ C R P H U → ℂ :=
  KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.commutator s)

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (level F ζ hζ C R P H U) R P H)

abbrev laplacian := KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ
  (level F ζ hζ C R P H U) R P H μG hμG hR realization

local notation "Δ" => laplacian F ζ hζ C R P H U μG hμG hR realization
local notation "HU" => Sector F ζ hζ C R P H U
local notation "L2" => KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R
  (level F ζ hζ C R P H U)
local notation "lam" => KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ)

structure DomainConclusions (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) where

  normal : KPContActualChamberNormalSeries.ChamberConclusions F ζ hζ C R P H U ι f hι hf

  series : ℂ → SmoothSections F ζ hζ C R P H U
  series_formula : ∀ s ∈ V,
    KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (series s) =
      seriesScalar F ζ hζ C R P H U ι f s

  series_lift : ∀ s ∈ V, ∀ g : KPContActualChamberNormalSeries.G F ζ hζ,
    KPContActualCutoffSmoothDescent.lift F ζ hζ C R P H U (series s)
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
        KPContActualChamberNormalSeries.E F ζ hζ U ι f s g

  series_casimir : ∀ s ∈ V,
    ∀ (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
      (z : KPFiniteCuspAtlas.SymmetricSpace F),
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      ((series s).val i).val z = lam s * ((series s).val i).val z

  u : ℕ → ℂ → (Δ).domain
  defect_memLp : ∀ k s, s ∈ V → MemLp
    (KPChamberL2Defect.scalarJet (defectScalar F ζ hζ C R P H U ι f B χ source) k s)
    2 (measure F ζ hζ C R P H U)

  defect_ae : ∀ k s, s ∈ V →
    ((u k s : HU) : L2) =ᵐ[measure F ζ hζ C R P H U]
      KPChamberL2Defect.scalarJet (defectScalar F ζ hζ C R P H U ι f B χ source) k s
  source_jet_memLp : ∀ k s, s ∈ V → MemLp
    (KPChamberL2Defect.scalarJet (sourceScalar F ζ hζ C R P H U ι f B χ source) k s)
    2 (measure F ζ hζ C R P H U)

  source_jet_ae : ∀ k s, s ∈ V →
    ((iteratedDerivWithin k source.h V s : HU) : L2) =ᵐ[measure F ζ hζ C R P H U]
      KPChamberL2Defect.scalarJet (sourceScalar F ζ hζ C R P H U ι f B χ source) k s
  equation : ∀ s ∈ V, Δ (u 0 s) - lam s • (u 0 s : HU) = -source.h s

  differentiated_equation : ∀ k s, s ∈ V →
    Δ (u k s) - lam s • (u k s : HU) = -iteratedDerivWithin k source.h V s +
      KPChamberL2Defect.spectralCorrection (Module.finrank ℚ F / 2)
        (fun j z => (u j z : HU)) k s
  derivative_identification : ∀ k s, s ∈ V →
    iteratedDerivWithin k (fun z => (u 0 z : HU)) V s = (u k s : HU)

  graph_holomorphic : ∀ k,
    DifferentiableOn ℂ (fun s => ((u k s : HU), Δ (u k s))) V

  graph_derivative_identification : ∀ k s, s ∈ V →
    iteratedDerivWithin k (fun z => ((u 0 z : HU), Δ (u 0 z))) V s =
      ((u k s : HU), Δ (u k s))
  graph_locally_bounded : ∀ k, ∀ K : Set ℂ, IsCompact K → K ⊆ V →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K,
      ‖(u k s : HU)‖ ≤ M ∧ KPChamberL2Defect.graphNorm Δ (u k s) ≤ M

end DedekindZetaZeroFree.KPContActualChamberDomainDefect

namespace DedekindZetaZeroFree

private theorem domainDefect_clm_jet
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (L : A →L[ℂ] B) (g : ℂ → A) (O : Set ℂ) (hO : UniqueDiffOn ℂ O)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) (hg : ContDiffWithinAt ℂ k g O s) :
    iteratedDerivWithin k (fun z => L (g z)) O s = L (iteratedDerivWithin k g O s) := by
  unfold iteratedDerivWithin
  change ((iteratedFDerivWithin ℂ k (L ∘ g) O s) _) = _
  rw [L.iteratedFDerivWithin_comp_left hg hO hs le_rfl]
  rfl

private theorem domainDefect_leibniz
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    (F : Type) [Field F] [NumberField F]
    (u : ℕ → ℂ → A) (z : ℕ → ℂ → A × A) (h : ℂ → A)
    (hu : DifferentiableOn ℂ (u 0) KPContActualChamberDomainDefect.V)
    (hz : DifferentiableOn ℂ (z 0) KPContActualChamberDomainDefect.V)
    (huj : ∀ k s, s ∈ KPContActualChamberDomainDefect.V →
      iteratedDerivWithin k (u 0) KPContActualChamberDomainDefect.V s = u k s)
    (hzj : ∀ k s, s ∈ KPContActualChamberDomainDefect.V →
      iteratedDerivWithin k (z 0) KPContActualChamberDomainDefect.V s = z k s)
    (he : ∀ s ∈ KPContActualChamberDomainDefect.V,
      h s = KPContActualChamberCasimirJets.lambda F s • u 0 s - (z 0 s).2)
    (k : ℕ) (s : ℂ) (hs : s ∈ KPContActualChamberDomainDefect.V) :
    iteratedDerivWithin k h KPContActualChamberDomainDefect.V s =
      KPContActualChamberCasimirJets.lambda F s • u k s - (z k s).2 +
        ∑ j ∈ Finset.Icc 1 (min k 2),
          ((Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s) • u (k-j) s := by
  let V := KPContActualChamberDomainDefect.V
  have hopen : IsOpen V := KPChamberL2Defect.chamber_isOpen
  have hdiff : UniqueDiffOn ℂ V := hopen.uniqueDiffOn
  have hl : ContDiffWithinAt ℂ k (KPContActualChamberCasimirJets.lambda F) V s := by
    unfold KPContActualChamberCasimirJets.lambda KPContinuation.spectralCoordinate
    fun_prop
  have hu' : ContDiffWithinAt ℂ k (u 0) V s := (hu.contDiffOn hopen).contDiffWithinAt hs
  have hz' : ContDiffWithinAt ℂ k (z 0) V s := (hz.contDiffOn hopen).contDiffWithinAt hs
  have hsub := iteratedDerivWithin_sub hs hdiff (hl.smul hu') hz'.snd
  rw [(iteratedDerivWithin_congr he) hs]
  rw [show (fun t => KPContActualChamberCasimirJets.lambda F t • u 0 t - (z 0 t).2) =
    (KPContActualChamberCasimirJets.lambda F • u 0) - (fun t => (z 0 t).2) from rfl]
  rw [hsub]
  have hsnd := domainDefect_clm_jet (ContinuousLinearMap.snd ℂ A A) (z 0) V hdiff k s hs hz'
  change iteratedDerivWithin k (fun t => (z 0 t).2) V s = (iteratedDerivWithin k (z 0) V s).2 at hsnd
  rw [hsnd, hzj k s hs]
  rw [iteratedDerivWithin_smul hs hdiff hl hu']
  simp_rw [huj _ s hs]
  have hcast (j : ℕ) (v : A) (c : ℂ) : (Nat.choose k j) • c • v = ((Nat.choose k j : ℂ) * c) • v := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp_rw [hcast]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, iteratedDerivWithin_zero, Nat.cast_one, one_mul]
  have hsum : (∑ j ∈ Finset.range k,
      ((Nat.choose k (j+1) : ℂ) * KPContActualChamberCasimirJets.lambdaJet F (j+1) s) • u (k-(j+1)) s) =
      ∑ j ∈ Finset.Icc 1 (min k 2),
      ((Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s) • u (k-j) s := by
    let T := fun j => ((Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s) • u (k-j) s
    change (∑ j ∈ Finset.range k, T (j+1)) = ∑ j ∈ Finset.Icc 1 (min k 2), T j
    rw [show (∑ j ∈ Finset.range k, T (j+1)) = ∑ j ∈ Finset.Icc 1 k, T j by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]; simp [add_comm]]
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      exact ⟨hj.1, hj.2.trans (min_le_left _ _)⟩
    · intro j hj hn
      have hj2 : 2 < j := by simp only [Finset.mem_Icc] at hj hn; omega
      simp [T, (KPContActualChamberCasimirJets.spectral_jets F s hs).2.2.2.2 j hj2]
  change (_ + _ • _) - _ = _
  have hsum' : (∑ j ∈ Finset.range k,
      ((Nat.choose k (j+1) : ℂ) * iteratedDerivWithin (j+1) (KPContActualChamberCasimirJets.lambda F) V s) • u (k-(j+1)) s) = _ := hsum
  rw [hsum']
  abel

open KPContActualSphericalFlatStage in
private theorem domainDefect_stage
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (hι : Function.Injective ι) :
    KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι := by
  refine {
    source := sourceFlat_eq F ζ hζ C R P H U ι
    covariance := covariance F ζ hζ U ι
    smooth_holomorphy := smoothHolomorphy F ζ hζ U ι hι
    archimedean_parameter := ?_
    incoming := ?_
    coefficient := ?_
    frame_recipe := ?_
    transition := ?_
    metric_radial := ?_
    casimir := ?_
    rational_index := ?_ }
  · intro s v u g
    have he : 1 + 2 * KPIncomingCasimir.nu s = 4 / 3 + 2 * s := by
      unfold KPIncomingCasimir.nu
      ring
    rw [he]
    exact KPContFlatArchDiagonalMultiplier.flatR_covariance F ζ hζ s u
      (coreInclusion F ζ hζ U ι v) g
  · intro a s hs v t b
    simpa [KPIncomingCasimir.heightFactor, KPIncomingCasimir.nu] using
      incoming_formula F ζ hζ C R P H U ι a s hs v t b
  · intro a j
    exact ⟨fun s hs v => KPContFlatCuspCoefficientTransition.locally_parallel
      F ζ hζ C R P H U a ι s hs v j,
      fun b => KPContFlatCuspCoefficientTransition.frameCoefficient_holomorphic
        F ζ hζ C R P H U a ι j b⟩
  · intro a s hs v b
    exact KPContFlatCuspCoefficientTransition.frameCoefficient_formula
      F ζ hζ C R P H U a ι s hs v b
  · intro a s hs v g b q
    exact ⟨(KPContFlatCuspCoefficientTransition.transport_formula F ζ hζ C R P H U a ι
      s hs v g b).1,
      (KPContFlatCuspIncomingEvaluation.frequencies F ζ hζ C R P H U a).constantSystem.transition_formula
        g ((KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v).val b) q⟩
  · intro a s hs v p q
    change KPContFlatCuspCasimirSpecialization.Δloc _ _ _ = _
    exact KPContFlatCuspCasimirSpecialization.metric_radial_scalar F ζ hζ C R P H U ι a s hs v p q
  · intro a s hs v q z
    change KPContFlatCuspCasimirSpecialization.Δloc _ _ _ = _
    exact KPContFlatCuspCasimirSpecialization.incoming_casimir_scalar F ζ hζ C R P H U ι a s hs v q z
  · intro s v g γ
    simpa only [KPContFlatRationalCosetCovariance.cosetEquiv_mk,
      KPContFlatRationalCosetCovariance.L, L,
      KPContFlatCommonLevelKernel.L, LinearMap.comp_apply, Submodule.coe_subtype] using
      KPContFlatRationalCosetCovariance.rationalTerm_transport_mk F ζ hζ s
        (coreInclusion F ζ hζ U ι v) g γ

set_option maxHeartbeats 4000000 in

theorem kp_cont_actual_chamber_domain_defect
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualChamberDomainDefect.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (T : ℝ)
    (hT : (H.atlas (KPContActualChamberDomainDefect.level F ζ hζ C R P H U)).threshold < T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T) :
    ∃ B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
        (KPContActualChamberDomainDefect.level F ζ hζ C R P H U) R P H T,
      ∃ source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B
          KPContinuation.spectralDomain f χ,
        Nonempty (KPContActualChamberDomainDefect.DomainConclusions F ζ hζ C R P H U
          ι f B χ source μG hμG hR realization hι hf) := by
  classical
  open KPContActualChamberDomainDefect in
  have hStage := domainDefect_stage F ζ hζ C R P H U ι hι
  obtain ⟨B, ⟨source⟩⟩ := kp_cont_actual_all_cusp_source F ζ hζ C R P H U realization
    ι hι hStage KPContinuation.spectralDomain KPContinuation.spectralDomain_isOpen
    (fun _ h => h) f hf T hT χ
  have htail := kp_cont_actual_chamber_three_l2_tails F ζ hζ C R P H U realization
    ι hι f hf B χ source
  obtain ⟨r, hr, de, gh⟩ := kp_cont_actual_chamber_graph_holomorphy.{_, 0} F ζ hζ C R P H U
    μG hμG hR realization ι hι f hf B χ source
  let v := KPContActualChamberThreeL2Tails.UJet F ζ hζ C R P H U ι f B χ source hι hf
  let h := KPContActualChamberThreeL2Tails.HJet F ζ hζ C R P H U ι f B χ source hι hf
  let z := KPContActualChamberGraphHolomorphy.ZJet F ζ hζ C R P H U μG hμG hR realization
    ι hι f hf B χ source de
  let Δ := KPContActualChamberDomainDefect.laplacian F ζ hζ C R P H U μG hμG hR realization
  let u : ℕ → ℂ → Δ.domain := fun k s =>
    if hs : s ∈ KPContActualChamberDomainDefect.V then ⟨v k s, de.mem_domain k s hs⟩ else 0
  have hu : ∀ k s, s ∈ KPContActualChamberDomainDefect.V →
      (u k s : KPContActualChamberDomainDefect.Sector F ζ hζ C R P H U) = v k s := by
    intro k s hs
    simp [u, hs]
  have hz : ∀ k s, s ∈ KPContActualChamberDomainDefect.V →
      z k s = ((u k s : KPContActualChamberDomainDefect.Sector F ζ hζ C R P H U), Δ (u k s)) := by
    intro k s hs
    simp [z, KPContActualChamberGraphHolomorphy.ZJet, u, hs, v, Δ]
  have hV : KPContActualChamberDomainDefect.V ⊆ KPContinuation.spectralDomain := by
    intro s hs
    change (1 : ℝ)/3 < s.re at hs
    change -(1 : ℝ)/6 < s.re
    linarith
  have hh0 : ∀ s ∈ KPContActualChamberDomainDefect.V, h 0 s = source.h s := by
    intro s hs
    apply Subtype.ext
    apply MeasureTheory.Lp.ext
    exact (de.zero_representatives s hs).2.trans (source.source_ae s (hV hs)).symm
  have he : ∀ s ∈ KPContActualChamberDomainDefect.V,
      source.h s = KPContActualChamberCasimirJets.lambda F s • v 0 s - (z 0 s).2 := by
    intro s hs
    have hd := de.zero_equation s hs
    change Δ ⟨v 0 s, de.mem_domain 0 s hs⟩ - KPContActualChamberCasimirJets.lambda F s • v 0 s = -h 0 s at hd
    rw [hh0 s hs] at hd
    have hz' := hz 0 s hs
    have huv := hu 0 s hs
    have hdu : u 0 s = ⟨v 0 s, de.mem_domain 0 s hs⟩ := by apply Subtype.ext; exact huv
    rw [hdu] at hz'
    rw [hz']
    dsimp only
    have hh := congrArg Neg.neg hd
    simp only [neg_sub, neg_neg] at hh
    exact hh.symm
  have hhj : ∀ k s, s ∈ KPContActualChamberDomainDefect.V →
      iteratedDerivWithin k source.h KPContActualChamberDomainDefect.V s = h k s := by
    intro k s hs
    have hj := domainDefect_leibniz F v z source.h (gh.value_holomorphic 0)
      (gh.product_holomorphic 0) gh.value_derivatives gh.product_derivatives he k s hs
    have hd := de.equation k s hs
    have hz' : (z k s).2 = Δ ⟨v k s, de.mem_domain k s hs⟩ := by
      simp [z, KPContActualChamberGraphHolomorphy.ZJet, hs, v, Δ]
    change Δ ⟨v k s, de.mem_domain k s hs⟩ - KPContActualChamberCasimirJets.lambda F s • v k s =
      -h k s + ∑ j ∈ Finset.Icc 1 (min k 2), ((Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s) • v (k-j) s at hd
    rw [hj, hz']
    have hh := congrArg Neg.neg hd
    simp only [neg_sub, neg_add, neg_neg] at hh
    rw [hh]
    abel
  let series : ℂ → KPContActualChamberDomainDefect.SmoothSections F ζ hζ C R P H U := fun s =>
    if hs : s ∈ KPContActualChamberDomainDefect.V then
      ⟨KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 s,
        KPContActualChamberCasimirJets.lineJet_smooth F ζ hζ C R P H U ι f hι hf 0 s hs⟩
    else 0
  have hseries : ∀ s ∈ KPContActualChamberDomainDefect.V,
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (series s) =
        KPContActualChamberDomainDefect.seriesScalar F ζ hζ C R P H U ι f s := by
    intro s hs
    have hline : (series s).val = KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 s := by
      simp [series, hs]
    have hscalar : KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (series s) =
        (KPContActualChamberCasimirJets.coveredJet F ζ hζ C R P H U ι f hι hf 0 s).val := by
      unfold KPContActualCutoffSmoothDescent.scalar
      change ((KPContSectorScalarLineAlgebra.S F ζ hζ
        (KPContActualChamberDomainDefect.level F ζ hζ C R P H U) R P H).symm (series s).val).val = _
      rw [hline]
      simp only [KPContActualChamberCasimirJets.lineJet, LinearEquiv.symm_apply_apply]
    rw [hscalar]
    funext x
    simp [KPContActualChamberCasimirJets.coveredJet, hs, KPContActualChamberCasimirJets.jet,
      KPContActualChamberDomainDefect.seriesScalar, KPContActualChamberNormalSeries.E,
      KPChamberL2Defect.series, KPContActualChamberNormalSeries.term]
  have hgscalar : ∀ k s,
      KPContActualChamberThreeL2Tails.g F ζ hζ C R P H U ι f B χ source k s =
      KPChamberL2Defect.scalarJet (KPContActualChamberDomainDefect.defectScalar
        F ζ hζ C R P H U ι f B χ source) k s := by
    intro k s
    rfl
  refine ⟨B, source, ⟨{
    normal := kp_cont_actual_chamber_normal_series F ζ hζ C R P H U ι hι f hf
    series := series
    series_formula := hseries
    series_lift := ?_
    series_casimir := ?_
    u := u
    defect_memLp := ?_
    defect_ae := ?_
    source_jet_memLp := ?_
    source_jet_ae := ?_
    equation := ?_
    differentiated_equation := ?_
    derivative_identification := ?_
    graph_holomorphic := ?_
    graph_derivative_identification := ?_
    graph_locally_bounded := ?_ }⟩⟩
  · intro s hs g
    unfold KPContActualCutoffSmoothDescent.lift
    rw [hseries s hs]
    obtain ⟨e, he, heval, _⟩ := KPContActualChamberNormalSeries.descent_series F ζ hζ C R P H U ι f hι hf
    change KPContActualChamberDomainDefect.seriesScalar F ζ hζ C R P H U ι f s _ = _
    unfold KPContActualChamberDomainDefect.seriesScalar
    rw [← heval s hs]
    exact he s hs g
  · intro s hs i x
    simpa only [series, dif_pos hs, KPContActualChamberCasimirJets.lambda, KPContActualChamberCasimirJets.d] using
      KPGlobalResidualConstruction.ActualMeanZeroSection.actual_component_casimir
        F ζ hζ C R P H U ι hι f hf s hs i x
  · intro k s hs
    rw [← hgscalar]
    exact (htail.covered_memLp k s hs).1
  · intro k s hs
    rw [hu k s hs, ← hgscalar]
    exact (htail.actual_ae k s hs).1
  · intro k s hs
    exact (htail.covered_memLp k s hs).2
  · intro k s hs
    rw [hhj k s hs]
    exact (htail.actual_ae k s hs).2.1
  · intro s hs
    have hd := de.zero_equation s hs
    have hu' : u 0 s = ⟨v 0 s, de.mem_domain 0 s hs⟩ := by apply Subtype.ext; exact hu 0 s hs
    rw [hu', ← hh0 s hs]
    exact hd
  · intro k s hs
    have hu' : u k s = ⟨v k s, de.mem_domain k s hs⟩ := by apply Subtype.ext; exact hu k s hs
    rw [hu', hhj k s hs]
    have hc : KPChamberL2Defect.spectralCorrection (Module.finrank ℚ F / 2)
        (fun j t => (u j t : KPContActualChamberDomainDefect.Sector F ζ hζ C R P H U)) k s =
        KPChamberL2Defect.spectralCorrection (Module.finrank ℚ F / 2) v k s := by
      unfold KPChamberL2Defect.spectralCorrection
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only
      rw [hu (k-j) s hs]
    rw [hc]
    exact de.equation k s hs
  · intro k s hs
    have heq : Set.EqOn (fun t => (u 0 t : KPContActualChamberDomainDefect.Sector F ζ hζ C R P H U)) (v 0)
        KPContActualChamberDomainDefect.V := fun t ht => hu 0 t ht
    rw [(iteratedDerivWithin_congr heq) hs, gh.value_derivatives k s hs, hu k s hs]
  · intro k
    apply (gh.product_holomorphic k).congr
    intro s hs
    exact (hz k s hs).symm
  · intro k s hs
    have heq : Set.EqOn (fun t => ((u 0 t : KPContActualChamberDomainDefect.Sector F ζ hζ C R P H U), Δ (u 0 t))) (z 0)
        KPContActualChamberDomainDefect.V := fun t ht => (hz 0 t ht).symm
    rw [(iteratedDerivWithin_congr heq) hs, gh.product_derivatives k s hs]
    exact hz k s hs
  · intro k K hK hKV
    obtain ⟨M, hM, hbound⟩ := de.uniform_bounds K hK hKV k
    refine ⟨M, hM, ?_⟩
    intro s hs
    have hu' : u k s = ⟨v k s, de.mem_domain k s (hKV hs)⟩ := by apply Subtype.ext; exact hu k s (hKV hs)
    rw [hu']
    exact hbound s hs

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Resolvent.ClearedSmoothRepresentatives
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualClearedSmoothRepresentatives

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Hactual" => KPContActualAllCuspSource.Sector F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "Represents" => KPContActualSmoothLineGluing.Represents F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)

local notation "vactual" => KPContActualHilbertSimpleGerms.v
  F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source
local notation "Σactual" => KPContActualHilbertSimpleGerms.Sigma
  F ζ hζ C R P H U μG hμG hR realization Ω

structure GermPromotion (V : ℂ → Smooth) (s₀ : ℂ) (r : ℝ) (w : ℂ → Hactual) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ r

  graph : KPContActualClearedNegativeGraph.GraphEquationOn
    F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s₀ w
    (Metric.ball s₀ radius)
  cleared : KPContActualCutoffPlusClearedGerm.ClearedNumerator
    F ζ hζ C R P H U μG hμG hR ι Ω f χ realization buffer source V s₀ radius w

  representative_data : KPContActualCutoffPlusClearedGerm.SmoothTaylorData
    F ζ hζ C R P H U (Metric.ball s₀ radius) cleared.W

structure Properties (V : ℂ → Smooth) : Prop where
  continuation : KPContActualCutoffPlusClearedGerm.Properties
    F ζ hζ C R P H U μG hμG hR ι Ω f χ realization buffer source V

  every_germ : ∀ s₀ ∈ Ω, ∀ r : ℝ, 0 < r → Metric.ball s₀ r ⊆ Ω →
    Metric.ball s₀ r ∩ Σactual ⊆ {s₀} →
    ∀ w : ℂ → Hactual, DifferentiableOn ℂ w (Metric.ball s₀ r) →
    (∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s - s₀) • vactual s) →
    Nonempty (GermPromotion F ζ hζ C R P H U μG hμG hR realization
      ι buffer Ω f χ source V s₀ r w)

  overlaps : KPContActualSmoothLineGluing.Separation F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H

  same_class : ∀ (u : Hactual) (Z Z' : Smooth),
    Represents Z.val u → Represents Z'.val u → Z = Z'

end DedekindZetaZeroFree.KPContActualClearedSmoothRepresentatives

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cleared_smooth_representatives
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (_hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (_hΩopen : IsOpen Ω) (_hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (f : ℂ → S) (_hf : DifferentiableOn ℂ f Ω)
    {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ) :
    ∃ V : ℂ → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U,
      KPContActualClearedSmoothRepresentatives.Properties
        F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source V := by
  classical

  obtain ⟨V, hV⟩ := kp_cont_actual_cutoff_plus_cleared_germ F ζ hζ C R P H U μG hμG hR
    realization ι _hι _hStage Ω _hΩopen _hΩ f _hf buffer χ source
  refine ⟨V, ?_⟩
  refine ⟨hV, ?_, ?_, ?_⟩
  ·

    intro s₀ hs₀ r hr hball hisol w hw hclears
    obtain ⟨cn⟩ := hV.every_germ s₀ hs₀ r hr hball hisol w hw hclears
    obtain ⟨hg, _⟩ := kp_cont_actual_cleared_negative_graph F ζ hζ C R P H U μG hμG hR
      realization ι _hι _hStage Ω _hΩopen _hΩ f _hf buffer χ source s₀ hs₀ r hr hball
      hisol w hw hclears
    exact ⟨{ radius := r
             radius_pos := hr
             radius_le := le_rfl
             graph := hg
             cleared := cn
             representative_data :=
               kp_cont_actual_cleared_smooth_promotion F ζ hζ C R P H U realization
                 (Metric.ball s₀ r) Metric.isOpen_ball w cn.W cn.correction_holomorphy }⟩
  ·
    exact (kp_cont_actual_smooth_line_gluing F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H realization).separation
  ·
    intro u Z Z' hZ hZ'
    obtain ⟨hf, hfeq⟩ := hZ
    obtain ⟨hf', hf'eq⟩ := hZ'
    haveI : (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R (KPContActualAllCuspSource.level F ζ hζ C R P H U)).IsOpenPosMeasure :=
      realization.support.covered_open_positive
    have hae : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z.val).val
        =ᵐ[KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R (KPContActualAllCuspSource.level F ζ hζ C R P H U)]
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z'.val).val :=
      (MeasureTheory.MemLp.toLp_eq_toLp_iff hf hf').mp (hfeq.trans hf'eq.symm)
    have hcont : Continuous
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z.val).val :=
      (KPContSectorLineL2Isometry.continuous_iff F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z.val).mp
        (fun i => (Z.2 i).continuous)
    have hcont' : Continuous
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z'.val).val :=
      (KPContSectorLineL2Isometry.continuous_iff F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z'.val).mp
        (fun i => (Z'.2 i).continuous)
    have hfun := MeasureTheory.Measure.eq_of_ae_eq hae hcont hcont'
    have hscalar : KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z.val =
        KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z'.val :=
      Subtype.ext hfun
    have hsymm : (KPContSectorScalarLineAlgebra.S F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm Z.val =
        (KPContSectorScalarLineAlgebra.S F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm Z'.val := by
      rw [← KPContSectorLineL2Isometry.scalarRepresentative_eq_symm F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z.val,
        ← KPContSectorLineL2Isometry.scalarRepresentative_eq_symm F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H Z'.val]
      exact hscalar
    refine Subtype.ext ?_
    have := congrArg (KPContSectorScalarLineAlgebra.S F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H) hsymm
    simpa using this

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chamber.ResolventSeriesEquality
section








noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualChamberFormulaEquality

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "HU" => KPContActualAllCuspSource.Sector F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "Tests" => KPContActualAllCuspSource.Tests F ζ hζ C R P H U
local notation "μ" => KPContActualAllCuspSource.measure F ζ hζ C R P H U
local notation "Ω" => KPContinuation.spectralDomain
local notation "V" => KPContActualChamberDomainDefect.V
local notation "scalar" => KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
local notation "testScalar" => KPContActualAllCuspSource.testScalar F ζ hζ C R P H U
local notation "Represents" => KPContActualSmoothLineGluing.Represents F ζ hζ level R P H
local notation "Charts" => KPContActualSmoothLineGluing.ChartBall F ζ hζ level R P H
local notation "coefficient" => KPContActualSmoothLineGluing.coefficient F ζ hζ level R P H
local notation "groupScalar" => KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ C R P H U
local notation "coveredPair" => KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
local notation "quotientPair" => KPContActualCutoffTestPairingHolomorphy.quotientPair F ζ hζ C R P H U

structure FormulaConclusions
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (f : ℂ → S)
    {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f Ω)
    (domain : KPContActualChamberDomainDefect.DomainConclusions F ζ hζ C R P H U
      ι f buffer χ source μG hμG hR realization hι hf)
    (W : ℂ → Smooth) where

  chamber_regular : V ⊆ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω)

  u_resolvent : ∀ s ∈ V,
    (domain.u 0 s : HU) = -(KPResolventPencil.shiftedResolvent (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ
      level R P H μG hμG hR realization) (KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s)
      (source.h s))
  u_correction : ∀ s ∈ V, (domain.u 0 s : HU) = (KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR
    realization ι buffer Ω f χ source) s

  sections_equal : ∀ s ∈ V, (KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω
    (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W s =
    domain.series s
  covered_equal : ∀ s ∈ V,
    scalar ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C
      R P H U μG hμG hR realization Ω) source.descent.cutoff) W s) = KPContActualChamberDomainDefect.seriesScalar F
      ζ hζ C R P H U ι f s
  charts_equal : ∀ s ∈ V, ∀ A : Charts,
    Set.EqOn (coefficient ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω
      (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W
      s).val A)
      (coefficient (domain.series s).val A) A.ball.carrier

  group_equal : ∀ s ∈ V, ∀ g : KPContActualChamberNormalSeries.G F ζ hζ,
    groupScalar ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ
      hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W s) g = KPContActualChamberNormalSeries.E F ζ
      hζ U ι f s g

  chamber_smooth_holomorphic : KPContActualCutoffPlusClearedGerm.SmoothTaylorData
    F ζ hζ C R P H U V ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω
      (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W)
  series_smooth_holomorphic : KPContActualCutoffPlusClearedGerm.SmoothTaylorData
    F ζ hζ C R P H U V domain.series
  test_memLp : ∀ φ : Tests, MemLp (testScalar φ) 2 μ
  testClass : Tests →ₗ[ℂ] HU
  test_class_represents : ∀ φ : Tests,
    Represents (KPContActualAllCuspSource.testSection F ζ hζ C R P H U φ).val (testClass φ)

  covered_integrable : ∀ φ : Tests, ∀ s ∈ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR
    realization Ω),
    Integrable (coveredPair ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω
      (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W s)
      (testScalar φ)) μ ∧
    Integrable (coveredPair (source.descent.cutoff s) (testScalar φ)) μ
  quotient_integrable : ∀ φ : Tests, ∀ s ∈ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR
    realization Ω),
    Integrable (quotientPair ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω
      (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W s)
      (testScalar φ)) R.quotientHaar ∧
    Integrable (quotientPair (source.descent.cutoff s) (testScalar φ)) R.quotientHaar

  integral_identification : ∀ φ : Tests, ∀ s ∈ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR
    realization Ω),
    (∫ x, quotientPair ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω
      (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W s)
      (testScalar φ) x ∂(R.quotientHaar)) =
      (∫ x, coveredPair ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω
        (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W s)
        (testScalar φ) x ∂μ) ∧
    (∫ x, quotientPair (source.descent.cutoff s) (testScalar φ) x ∂(R.quotientHaar)) =
      (∫ x, coveredPair (source.descent.cutoff s) (testScalar φ) x ∂μ)
  covered_formula : ∀ φ : Tests, ∀ s ∈ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR
    realization Ω),
    (∫ x, coveredPair ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω
      (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W s)
      (testScalar φ) x ∂μ) =
      (∫ x, coveredPair (source.descent.cutoff s) (testScalar φ) x ∂μ) +
        inner ℂ (testClass φ) ((KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω
          f χ source) s)
  quotient_formula : ∀ φ : Tests, ∀ s ∈ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR
    realization Ω),
    (∫ x, quotientPair ((KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω
      (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) W s)
      (testScalar φ) x ∂(R.quotientHaar)) =
      (∫ x, quotientPair (source.descent.cutoff s) (testScalar φ) x ∂(R.quotientHaar)) +
        inner ℂ (testClass φ) ((KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω
          f χ source) s)

  correction_pairing_meromorphic : ∀ φ : Tests,
    MeromorphicOn (fun s => inner ℂ (testClass φ) ((KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR
      realization ι buffer Ω f χ source) s)) Ω
  covered_pairing_meromorphic : ∀ φ : Tests,
    MeromorphicOn (fun s =>
      (∫ x, coveredPair (source.descent.cutoff s) (testScalar φ) x ∂μ) +
        inner ℂ (testClass φ) ((KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω
          f χ source) s)) Ω
  quotient_pairing_meromorphic : ∀ φ : Tests,
    MeromorphicOn (fun s =>
      (∫ x, quotientPair (source.descent.cutoff s) (testScalar φ) x ∂(R.quotientHaar)) +
        inner ℂ (testClass φ) ((KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω
          f χ source) s)) Ω

open KPContLocalNorm KPContRightJets

private theorem derivative_add {n : ℕ} (B : LocalBall n)
    {f g : Space n → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g B.carrier) (l : List (Fin n)) :
    Set.EqOn (coordinateDerivativeList l (f + g))
      (coordinateDerivativeList l f + coordinateDerivativeList l g) B.carrier := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    have he : coordinateDerivativeList l (f + g) =ᶠ[𝓝 x]
        coordinateDerivativeList l f + coordinateDerivativeList l g :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) ih
    change fderiv ℝ (coordinateDerivativeList l (f + g)) x (EuclideanSpace.single i 1) = _
    rw [he.fderiv_eq, fderiv_add]
    · rfl
    · exact ((KPContLocalHolomorphyUpgrade.CauchyAssembly.finite_coordinate_derivative_smooth B hf l).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    · exact ((KPContLocalHolomorphyUpgrade.CauchyAssembly.finite_coordinate_derivative_smooth B hg l).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

private theorem chart_add {n : ℕ} (B : LocalBall n) {O : Set ℂ} {f g : ℂ → Space n → ℂ}
    (hf : KPCutoffSource.ChartSmoothHolomorphicOn B f O)
    (hg : KPCutoffSource.ChartSmoothHolomorphicOn B g O) :
    KPCutoffSource.ChartSmoothHolomorphicOn B (fun s => f s + g s) O := by
  refine ⟨fun s hs => (hf.1 s hs).add (hg.1 s hs), ?_⟩
  intro K hK hKB m
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j,hj,hje⟩ := hf.2 K hK hKB m
  obtain ⟨k,hk,hke⟩ := hg.2 K hK hKB m
  refine ⟨fun s => j s + k s, hj.add hk, ?_⟩
  intro s hs α x
  change j s α x + k s α x = _
  rw [hje s hs α x, hke s hs α x]
  exact (derivative_add B (hf.1 s hs) (hg.1 s hs) α.directions (hKB x.property)).symm

private theorem series_add {n : ℕ} (B : LocalBall n) (c : ℂ) (ρ : ℝ)
    {b d : ℕ → Space n → ℂ} {f g : ℂ → Space n → ℂ}
    (hb : SmoothPowerSeriesOn B c ρ b f) (hd : SmoothPowerSeriesOn B c ρ d g) :
    SmoothPowerSeriesOn B c ρ (fun j => b j + d j) (fun s => f s + g s) := by
  refine ⟨fun j => (hb.1 j).add (hd.1 j), fun s hs => (hb.2.1 s hs).add (hd.2.1 s hs), ?_⟩
  intro K hK hKB m r hr hrρ ε hε
  obtain ⟨N,hN⟩ := hb.2.2 K hK hKB m r hr hrρ (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := hd.2.2 K hK hKB m r hr hrρ (ε/2) (by positivity)
  refine ⟨max N M,?_⟩
  intro L hL s hs α x
  have hsb : s ∈ Metric.ball c ρ := Metric.closedBall_subset_ball hrρ hs
  have he : (fun y => (∑ j ∈ Finset.range L, (s-c)^j * (b j + d j) y) - (f s + g s) y) =
      (fun y => (∑ j ∈ Finset.range L, (s-c)^j * b j y) - f s y) +
      (fun y => (∑ j ∈ Finset.range L, (s-c)^j * d j y) - g s y) := by
    funext y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  rw [he]
  have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (∑ j ∈ Finset.range L, (s-c)^j * b j y) - f s y) B.carrier :=
    (ContDiffOn.sum fun j _ => contDiffOn_const.mul (hb.1 j)).sub (hb.2.1 s hsb)
  have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (∑ j ∈ Finset.range L, (s-c)^j * d j y) - g s y) B.carrier :=
    (ContDiffOn.sum fun j _ => contDiffOn_const.mul (hd.1 j)).sub (hd.2.1 s hsb)
  simp only [coordinateDerivative]
  rw [derivative_add B hc1 hc2 α.directions (hKB x.property)]
  exact (norm_add_le _ _).trans_lt (by
    have h1 := hN L (le_trans (le_max_left _ _) hL) s hs α x
    have h2 := hM L (le_trans (le_max_right _ _) hL) s hs α x
    simp only [coordinateDerivative] at h1 h2
    linarith)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (f : ℂ → S)
variable {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer KPContinuation.spectralDomain f χ)
variable (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (domain : KPContActualChamberDomainDefect.DomainConclusions F ζ hζ C R P H U ι f buffer χ source μG hμG hR realization hι hf)
local notation "v" => KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source
local notation "poles" => KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω

include H in
theorem actual_spectralCoordinate : KPContActualChamberInverse.a_U F =
    KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) := by
  funext s
  unfold KPContActualChamberInverse.a_U KPContinuation.spectralCoordinate
  congr 1
  have ht : NumberField.IsTotallyComplex F := NumberField.nrRealPlaces_eq_zero_iff.mp H.totallyComplex
  have hfin := @NumberField.IsTotallyComplex.finrank F _ _ ht
  have hnat : Module.finrank ℚ F / 2 = NumberField.InfinitePlace.nrComplexPlaces F := by rw [hfin]; omega
  rw [hnat, hfin]
  push_cast
  ring

include realization in
theorem chamber_regular_actual : V ⊆ Ω \ poles := by
  have hi := kp_cont_actual_chamber_inverse F ζ hζ μG hμG level R hR P H realization
  have ht : NumberField.IsTotallyComplex F := NumberField.nrRealPlaces_eq_zero_iff.mp H.totallyComplex
  have hfin := @NumberField.IsTotallyComplex.finrank F _ _ ht
  have hd : ((Module.finrank ℚ F / 2 : ℕ) : ℝ) = (Module.finrank ℚ F : ℝ) / 2 := by
    rw [hfin, Nat.mul_div_right _ (by norm_num)]; push_cast; ring
  intro s hs
  have hr := (hi.chamber_regular s hs).1
  unfold KPContActualChamberInverse.Sigma_U at hr
  rw [actual_spectralCoordinate F ζ hζ R P H] at hr
  simpa only [KPContActualHilbertSimpleGerms.Sigma, hd, Nat.cast_ofNat, Nat.cast_mul,
    Int.natCast_div, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq] using hr

include realization buffer in
theorem domain_class_correction : ∀ s ∈ V, (domain.u 0 s : HU) = v s := by
  have hi := kp_cont_actual_chamber_inverse F ζ hζ μG hμG level R hR P H realization
  intro s hs
  have hh := (hi.genuine_inverse s hs).choose_spec.2
  rw [actual_spectralCoordinate F ζ hζ R P H] at hh
  have ht := hh (domain.u 0 s)
  rw [domain.equation s hs, map_neg] at ht
  exact ht.symm

include realization buffer in
theorem domain_defect_represents (s : ℂ) (hs : s ∈ V) :
    Represents (domain.series s - source.descent.cutoff s).val (domain.u 0 s : HU) := by
  have hae := domain.defect_ae 0 s hs
  have hr : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H
      (domain.series s - source.descent.cutoff s).val).val =
      KPContActualChamberDomainDefect.defectScalar F ζ hζ C R P H U ι f buffer χ source s := by
    rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
    change ((KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm
      ((domain.series s).val - (source.descent.cutoff s).val)).val = _
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (source.descent.cutoff s).val,
      (KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm.map_add,
      (KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm.map_smul]
    change scalar (domain.series s) + (-1 : ℂ) • scalar (source.descent.cutoff s) = _
    rw [neg_one_smul, ← sub_eq_add_neg]
    rw [domain.series_formula s hs]
    rfl
  have hmem := domain.defect_memLp 0 s hs
  change MemLp (KPContActualChamberDomainDefect.defectScalar F ζ hζ C R P H U ι f buffer χ source s) 2 μ at hmem
  change ((domain.u 0 s : HU) : Lp ℂ 2 μ) =ᵐ[μ] KPContActualChamberDomainDefect.defectScalar F ζ hζ C R P H U ι f buffer χ source s at hae
  have hf' : MemLp (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H
      (domain.series s - source.descent.cutoff s).val).val 2 μ := hr ▸ hmem
  refine ⟨hf', ?_⟩
  apply Lp.ext
  refine hf'.coeFn_toLp.trans ?_
  have ht : _ =ᵐ[μ] _ := Filter.Eventually.of_forall (congrFun hr)
  exact ht.trans hae.symm
variable (W : ℂ → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
variable (hW : KPContActualClearedSmoothRepresentatives.Properties F ζ hζ C R P H U μG hμG hR realization ι buffer KPContinuation.spectralDomain f χ source W)

include hW in
theorem literal_sections_equal : ∀ s ∈ V,
    KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω poles source.descent.cutoff W s = domain.series s := by
  intro s hs
  have hr := chamber_regular_actual F ζ hζ C R P H U μG hμG hR realization hs
  apply Eq.symm
  apply hW.continuation.off_pole_unique s hr
  rw [← domain_class_correction F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf domain s hs]
  exact domain_defect_represents F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf domain s hs

theorem actual_test_memLp (φ : Tests) : MemLp (testScalar φ) 2 μ := by
  let Z := KPContActualAllCuspSource.testSection F ζ hζ C R P H U φ
  let g := (KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm Z.val
  have hc : Continuous g.val := (KPContSectorLineL2Isometry.continuous_iff F ζ hζ level R P H Z.val).mp
    (fun i => (φ.property.1 i).continuous)
  have hk : HasCompactSupport g.val := by
    apply (KPContSectorSmoothFramesSupport.hasCompactSupport_iff F ζ hζ level R P H g).mpr
    rw [(KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).apply_symm_apply]
    obtain ⟨K,hK,hzero⟩ := φ.property.2
    let := KPContSectorQuotientRelationsComparison.instPolishSpaceRawXU F ζ hζ level
    apply HasCompactSupport.intro hK
    intro x hx
    obtain ⟨⟨i,y⟩,rfl⟩ := (H.atlas level).components.surjective x
    revert hx
    refine Quotient.inductionOn y ?_
    intro z hx
    rw [KPContSectorSmoothFramesSupport.sectionNorm_component]
    have hh := hzero i z
    have he : KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex level (H.atlas level) i z =
        (H.atlas level).components ⟨i, Quotient.mk _ z⟩ := by
      exact ((H.atlas level).components_formula i (Quotient.mk _ z)).symm
    rw [he] at hh
    change ‖(φ.val i).val z‖ = 0
    rw [hh hx]
    exact norm_zero
  exact KPContSectorFixedMeasureLocalFiniteness.compactSupport_memLp F ζ hζ R level g.val hc hk

def actualTestEmbedding : Tests →ₗ[ℂ]
    KPContSectorLineL2Isometry.BorelL2Scalars F ζ hζ level R where
  toFun φ := ⟨(KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm φ.val,
    ⟨((KPContSectorLineL2Isometry.continuous_iff F ζ hζ level R P H φ.val).mp
      (fun i => (φ.property.1 i).continuous)).measurable,
      actual_test_memLp F ζ hζ C R P H U φ⟩⟩
  map_add' φ ψ := by
    apply Subtype.ext
    exact (KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm.map_add φ.val ψ.val
  map_smul' a φ := by
    apply Subtype.ext
    exact (KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm.map_smul a φ.val

def actualTestClass : Tests →ₗ[ℂ] HU :=
  (KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ level R P H).comp
    (actualTestEmbedding F ζ hζ C R P H U)

theorem actual_test_class_represents (φ : Tests) :
    Represents (KPContActualAllCuspSource.testSection F ζ hζ C R P H U φ).val
      (actualTestClass F ζ hζ C R P H U φ) := by
  have hr : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H
      (KPContActualAllCuspSource.testSection F ζ hζ C R P H U φ).val).val = testScalar φ := rfl
  refine ⟨hr ▸ actual_test_memLp F ζ hζ C R P H U φ, ?_⟩
  exact (KPContSectorLineL2Isometry.scalarEmbedding_coe F ζ hζ level R P H
    (actualTestEmbedding F ζ hζ C R P H U φ)).symm

private theorem chart_parameter_congr {n : ℕ} (B : LocalBall n)
    {O : Set ℂ} {f g : ℂ → Space n → ℂ} (he : Set.EqOn f g O)
    (hf : KPCutoffSource.ChartSmoothHolomorphicOn B f O) :
    KPCutoffSource.ChartSmoothHolomorphicOn B g O := by
  refine ⟨fun s hs => by rw [← he hs]; exact hf.1 s hs, ?_⟩
  intro K hK hKB m
  obtain ⟨j,hj,hje⟩ := hf.2 K hK hKB m
  refine ⟨j,hj,?_⟩
  intro s hs α x
  rw [← he hs]
  exact hje s hs α x

private theorem series_parameter_congr {n : ℕ} (B : LocalBall n)
    {c : ℂ} {ρ : ℝ} {b : ℕ → Space n → ℂ} {f g : ℂ → Space n → ℂ}
    (he : Set.EqOn f g (Metric.ball c ρ)) (hf : SmoothPowerSeriesOn B c ρ b f) :
    SmoothPowerSeriesOn B c ρ b g := by
  refine ⟨hf.1, fun s hs => by rw [← he hs]; exact hf.2.1 s hs, ?_⟩
  intro K hK hKB m r hr hrρ ε hε
  obtain ⟨N,hN⟩ := hf.2.2 K hK hKB m r hr hrρ ε hε
  refine ⟨N,?_⟩
  intro L hL s hs α x
  rw [← he (Metric.closedBall_subset_ball hrρ hs)]
  exact hN L hL s hs α x

private theorem chamber_isOpen : IsOpen V := by
  exact isOpen_lt continuous_const Complex.continuous_re

include hW in
theorem formula_smoothTaylorData :
    KPContActualCutoffPlusClearedGerm.SmoothTaylorData F ζ hζ C R P H U V
      (KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω poles source.descent.cutoff W) := by
  have hreg := chamber_regular_actual F ζ hζ C R P H U μG hμG hR realization
  have hC : ∀ A : Charts, KPCutoffSource.ChartSmoothHolomorphicOn A.ball
      (fun s => coefficient (source.descent.cutoff s).val A) Ω := by
    intro A
    have hh := (source.local_holomorphy A.component A.center A.chart A.phase A.ball A.contained).1
    have hcoef (w : Smooth) : KPContActualAllCuspSource.chartCoefficient F ζ hζ C R P H U w A.component A.phase = coefficient w.val A := by
      unfold KPContActualAllCuspSource.chartCoefficient KPContActualSmoothLineGluing.coefficient
      rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
      rfl
    simpa only [hcoef] using hh
  have hholW := hW.continuation.correction_holomorphy
  have he : ∀ s ∈ V, ∀ A : Charts,
      coefficient (KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω poles source.descent.cutoff W s).val A =
        coefficient (source.descent.cutoff s).val A + coefficient (W s).val A := by
    intro s hs A
    rw [KPContActualCutoffPlusClearedGerm.E, if_pos (hreg hs),
      KPContActualCutoffPlusClearedGerm.coefficient_add]
  apply KPContActualCutoffPlusClearedGerm.smoothTaylorData_of_chart_series F ζ hζ C R P H U realization V chamber_isOpen
  · intro A
    apply chart_parameter_congr A.ball (fun s hs => (he s hs A).symm)
    apply chart_add A.ball
    · exact ⟨fun s hs => (hC A).1 s (hreg hs).1, fun K hK hKB m => by
        obtain ⟨j,hj,hje⟩ := (hC A).2 K hK hKB m
        exact ⟨j,hj.mono (fun s hs => (hreg hs).1),fun s hs => hje s (hreg hs).1⟩⟩
    · exact ⟨fun s hs => (hholW.holomorphic A).1 s (hreg hs), fun K hK hKB m => by
        obtain ⟨j,hj,hje⟩ := (hholW.holomorphic A).2 K hK hKB m
        exact ⟨j,hj.mono hreg,fun s hs => hje s (hreg hs)⟩⟩
  · intro c ρ hρ hclosed
    obtain ⟨b,hb⟩ := KPContActualCutoffPlusClearedGerm.actual_cutoff_common_disk_coefficients
      F ζ hζ C R P H U ι Ω f χ buffer source KPContinuation.spectralDomain_isOpen c ρ hρ
      (fun s hs => (hreg (hclosed hs)).1)
    obtain ⟨d,_,_,hd,_⟩ := hholW.disks c ρ hρ (hclosed.trans hreg)
    refine ⟨fun j => b j + d j, ?_⟩
    intro A
    have hsum := series_add A.ball c ρ (hb A) (hd A)
    have hbadd : (fun j => coefficient (b j + d j).val A) =
        (fun j => coefficient (b j).val A + coefficient (d j).val A) := by
      funext j
      exact KPContActualCutoffPlusClearedGerm.coefficient_add F ζ hζ C R P H U (b j) (d j) A
    rw [hbadd]
    apply series_parameter_congr A.ball _ hsum
    intro s hs
    exact (he s (hclosed (Metric.ball_subset_closedBall hs)) A).symm

include hW in
theorem literal_series_smoothTaylorData :
    KPContActualCutoffPlusClearedGerm.SmoothTaylorData F ζ hζ C R P H U V domain.series := by
  have hE := formula_smoothTaylorData F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source W hW
  have he := literal_sections_equal F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf domain W hW
  apply KPContActualCutoffPlusClearedGerm.smoothTaylorData_of_chart_series F ζ hζ C R P H U realization V chamber_isOpen
  · intro A
    apply chart_parameter_congr A.ball _ (hE.holomorphic A)
    intro s hs
    exact congrArg (fun Z : Smooth => coefficient Z.val A) (he s hs)
  · intro c ρ hρ hclosed
    obtain ⟨b,hb,_⟩ := hE.disks c ρ hρ hclosed
    refine ⟨b,fun A => series_parameter_congr A.ball ?_ (hb A)⟩
    intro s hs
    exact congrArg (fun Z : Smooth => coefficient Z.val A)
      (he s (hclosed (Metric.ball_subset_closedBall hs)))
open KPContActualSphericalFlatStage in
private theorem formula_stage
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (hι : Function.Injective ι) :
    KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι := by
  refine {
    source := sourceFlat_eq F ζ hζ C R P H U ι
    covariance := covariance F ζ hζ U ι
    smooth_holomorphy := smoothHolomorphy F ζ hζ U ι hι
    archimedean_parameter := ?_
    incoming := ?_
    «coefficient» := ?_
    frame_recipe := ?_
    transition := ?_
    metric_radial := ?_
    casimir := ?_
    rational_index := ?_ }
  · intro s vv u g
    have he : 1 + 2 * KPIncomingCasimir.nu s = 4 / 3 + 2 * s := by
      unfold KPIncomingCasimir.nu
      ring
    rw [he]
    exact KPContFlatArchDiagonalMultiplier.flatR_covariance F ζ hζ s u
      (coreInclusion F ζ hζ U ι vv) g
  · intro a s hs vv t b
    simpa [KPIncomingCasimir.heightFactor, KPIncomingCasimir.nu] using
      incoming_formula F ζ hζ C R P H U ι a s hs vv t b
  · intro a j
    exact ⟨fun s hs vv => KPContFlatCuspCoefficientTransition.locally_parallel
      F ζ hζ C R P H U a ι s hs vv j,
      fun b => KPContFlatCuspCoefficientTransition.frameCoefficient_holomorphic
        F ζ hζ C R P H U a ι j b⟩
  · intro a s hs vv b
    exact KPContFlatCuspCoefficientTransition.frameCoefficient_formula
      F ζ hζ C R P H U a ι s hs vv b
  · intro a s hs vv g b q
    exact ⟨(KPContFlatCuspCoefficientTransition.transport_formula F ζ hζ C R P H U a ι
      s hs vv g b).1,
      (KPContFlatCuspIncomingEvaluation.frequencies F ζ hζ C R P H U a).constantSystem.transition_formula
        g ((KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs vv).val b) q⟩
  · intro a s hs vv p q
    change KPContFlatCuspCasimirSpecialization.Δloc _ _ _ = _
    exact KPContFlatCuspCasimirSpecialization.metric_radial_scalar F ζ hζ C R P H U ι a s hs vv p q
  · intro a s hs vv q z
    change KPContFlatCuspCasimirSpecialization.Δloc _ _ _ = _
    exact KPContFlatCuspCasimirSpecialization.incoming_casimir_scalar F ζ hζ C R P H U ι a s hs vv q z
  · intro s vv g γ
    simpa only [KPContFlatRationalCosetCovariance.cosetEquiv_mk,
      KPContFlatRationalCosetCovariance.L, L,
      KPContFlatCommonLevelKernel.L, LinearMap.comp_apply, Submodule.coe_subtype] using
      KPContFlatRationalCosetCovariance.rationalTerm_transport_mk F ζ hζ s
        (coreInclusion F ζ hζ U ι vv) g γ

private theorem represented_pairing (Z Z' : Smooth) (u u' : HU)
    (hZ : Represents Z.val u) (hZ' : Represents Z'.val u') :
    Integrable (coveredPair Z' (scalar Z)) μ ∧
      (∫ x, coveredPair Z' (scalar Z) x ∂μ) = inner ℂ u u' := by
  obtain ⟨hf,he⟩ := hZ
  obtain ⟨hg,he'⟩ := hZ'
  have ha : ((u : Lp ℂ 2 μ) : _ → ℂ) =ᵐ[μ] scalar Z := by
    rw [← he]
    exact hf.coeFn_toLp
  have hb : ((u' : Lp ℂ 2 μ) : _ → ℂ) =ᵐ[μ] scalar Z' := by
    rw [← he']
    exact hg.coeFn_toLp
  have hab : (fun x => inner ℂ ((u : Lp ℂ 2 μ) x) ((u' : Lp ℂ 2 μ) x)) =ᵐ[μ]
      coveredPair Z' (scalar Z) := by
    filter_upwards [ha,hb] with x hx hy
    rw [hx,hy]
    simp only [KPContActualCutoffTestPairingHolomorphy.coveredPair, RCLike.inner_apply',
      RCLike.star_def]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (u : Lp ℂ 2 μ) (u' : Lp ℂ 2 μ)).congr hab, ?_⟩
  change _ = inner ℂ (u : Lp ℂ 2 μ) (u' : Lp ℂ 2 μ)
  rw [L2.inner_def]
  exact integral_congr_ae hab.symm

private theorem quotient_transfer (Z : Smooth) (ψ : KPContActualAllCuspSource.Covered F ζ hζ C R P H U → ℂ)
    (hint : Integrable (coveredPair Z ψ) μ) :
    Integrable (quotientPair Z ψ) R.quotientHaar ∧
      (∫ x, quotientPair Z ψ x ∂(R.quotientHaar)) = ∫ x, coveredPair Z ψ x ∂μ := by
  have hp : AEMeasurable (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ level) R.quotientHaar :=
    (KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ level).aemeasurable
  have hm : Integrable (coveredPair Z ψ)
      (Measure.map (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ level) R.quotientHaar) := hint
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable hp).1 hm,
    (integral_map hp hm.aestronglyMeasurable).symm⟩

include hW hι hf in
theorem covered_formula_actual (φ : Tests) (s : ℂ) (hs : s ∈ Ω \ poles) :
    Integrable (coveredPair (KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω poles source.descent.cutoff W s) (testScalar φ)) μ ∧
    Integrable (coveredPair (source.descent.cutoff s) (testScalar φ)) μ ∧
    (∫ x, coveredPair (KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω poles source.descent.cutoff W s) (testScalar φ) x ∂μ) =
      (∫ x, coveredPair (source.descent.cutoff s) (testScalar φ) x ∂μ) +
        inner ℂ (actualTestClass F ζ hζ C R P H U φ) (v s) := by
  have hStage := formula_stage F ζ hζ C R P H U ι hι
  have hC := (kp_cont_actual_cutoff_test_pairing_holomorphy F ζ hζ C R P H U realization buffer
    ι hι hStage Ω Set.Subset.rfl KPContinuation.spectralDomain_isOpen f hf χ source.descent).cutoff_tests φ
  have hWpair := represented_pairing F ζ hζ C R P H U
    (KPContActualAllCuspSource.testSection F ζ hζ C R P H U φ) (W s)
    (actualTestClass F ζ hζ C R P H U φ) (v s)
    (actual_test_class_represents F ζ hζ C R P H U φ) (hW.continuation.correction_represents s hs)
  have he : coveredPair (KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω poles source.descent.cutoff W s) (testScalar φ) =
      coveredPair (source.descent.cutoff s) (testScalar φ) + coveredPair (W s) (testScalar φ) := by
    unfold KPContActualCutoffPlusClearedGerm.E
    rw [if_pos hs]
    unfold KPContActualCutoffTestPairingHolomorphy.coveredPair KPContActualCutoffSmoothDescent.scalar
    rw [map_add]
    funext x
    exact add_mul _ _ _
  rw [he]
  refine ⟨(hC.covered_integrable s hs.1).add hWpair.1, hC.covered_integrable s hs.1, ?_⟩
  change (∫ x, coveredPair (source.descent.cutoff s) (testScalar φ) x + coveredPair (W s) (testScalar φ) x ∂μ) = _
  exact (integral_add (hC.covered_integrable s hs.1) hWpair.1).trans
    (congrArg (fun z => (∫ x, coveredPair (source.descent.cutoff s) (testScalar φ) x ∂μ) + z) hWpair.2)

private theorem meromorphic_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {O : Set ℂ} (L : E →L[ℂ] ℂ) (hg : MeromorphicOn g O) :
    MeromorphicOn (fun s => L (g s)) O := by
  intro s hs
  obtain ⟨n,hn⟩ := hg s hs
  refine ⟨n, ?_⟩
  have h : AnalyticAt ℂ (fun z : ℂ => L ((z-s)^n • g z)) s :=
    AnalyticAt.comp (f := fun z : ℂ => (z-s)^n • g z) (L.analyticAt _) hn
  simpa only [Function.comp_def, map_smul] using h

include hW hι hf in
theorem correction_pairing_meromorphic_actual (φ : Tests) :
    MeromorphicOn (fun s => inner ℂ (actualTestClass F ζ hζ C R P H U φ) (v s)) Ω := by
  have hh := kp_cont_actual_hilbert_simple_germs F ζ hζ C R P H U μG hμG hR realization
    ι hι (formula_stage F ζ hζ C R P H U ι hι) Ω KPContinuation.spectralDomain_isOpen Set.Subset.rfl f hf buffer χ source
  exact meromorphic_clm (InnerProductSpace.toDual ℂ HU (actualTestClass F ζ hζ C R P H U φ)) hh.hilbert_meromorphic

include hW in
theorem conclusions_same_domain : Nonempty (FormulaConclusions F ζ hζ C R P H U
    μG hμG hR realization ι f buffer χ source hι hf domain W) := by
  let testClass := actualTestClass F ζ hζ C R P H U
  have hr := chamber_regular_actual F ζ hζ C R P H U μG hμG hR realization
  have he := literal_sections_equal F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf domain W hW
  have hp := covered_formula_actual F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf W hW
  have hq (φ : Tests) (s : ℂ) (hs : s ∈ Ω \ poles) :=
    quotient_transfer F ζ hζ C R P H U
      (KPContActualCutoffPlusClearedGerm.E F ζ hζ C R P H U Ω poles source.descent.cutoff W s) (testScalar φ) (hp φ s hs).1
  have hqc (φ : Tests) (s : ℂ) (hs : s ∈ Ω \ poles) :=
    quotient_transfer F ζ hζ C R P H U (source.descent.cutoff s) (testScalar φ) (hp φ s hs).2.1
  have hpair := kp_cont_actual_cutoff_test_pairing_holomorphy F ζ hζ C R P H U realization buffer
    ι hι (formula_stage F ζ hζ C R P H U ι hι) Ω Set.Subset.rfl KPContinuation.spectralDomain_isOpen f hf χ source.descent
  have hm := correction_pairing_meromorphic_actual F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf W hW
  refine ⟨{
    chamber_regular := hr
    u_resolvent := domain_class_correction F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf domain
    u_correction := domain_class_correction F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf domain
    sections_equal := he
    covered_equal := ?_
    charts_equal := ?_
    group_equal := ?_
    chamber_smooth_holomorphic := formula_smoothTaylorData F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source W hW
    series_smooth_holomorphic := literal_series_smoothTaylorData F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf domain W hW
    test_memLp := actual_test_memLp F ζ hζ C R P H U
    testClass := testClass
    test_class_represents := actual_test_class_represents F ζ hζ C R P H U
    covered_integrable := fun φ s hs => ⟨(hp φ s hs).1,(hp φ s hs).2.1⟩
    quotient_integrable := fun φ s hs => ⟨(hq φ s hs).1,(hqc φ s hs).1⟩
    integral_identification := fun φ s hs => ⟨(hq φ s hs).2,(hqc φ s hs).2⟩
    covered_formula := fun φ s hs => (hp φ s hs).2.2
    quotient_formula := ?_
    correction_pairing_meromorphic := hm
    covered_pairing_meromorphic := ?_
    quotient_pairing_meromorphic := ?_ }⟩
  · intro s hs
    rw [he s hs]
    exact domain.series_formula s hs
  · intro s hs A
    rw [he s hs]
    exact fun _ _ => rfl
  · intro s hs g
    rw [he s hs]
    exact domain.series_lift s hs g
  · intro φ s hs
    rw [(hq φ s hs).2,(hqc φ s hs).2]
    exact (hp φ s hs).2.2
  · intro φ
    have hc := ((hpair.cutoff_tests φ).covered_holomorphic.analyticOnNhd KPContinuation.spectralDomain_isOpen).meromorphicOn
    exact hc.add (hm φ)
  · intro φ
    have hc := ((hpair.cutoff_tests φ).quotient_holomorphic.analyticOnNhd KPContinuation.spectralDomain_isOpen).meromorphicOn
    exact hc.add (hm φ)

end DedekindZetaZeroFree.KPContActualChamberFormulaEquality

namespace DedekindZetaZeroFree

theorem kp_cont_actual_chamber_formula_equality
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (T : ℝ)
    (hT : (H.atlas (KPContActualAllCuspSource.level F ζ hζ C R P H U)).threshold < T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T) :
    ∃ buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T,
      ∃ source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
          KPContinuation.spectralDomain f χ,
        ∃ domain : KPContActualChamberDomainDefect.DomainConclusions F ζ hζ C R P H U
            ι f buffer χ source μG hμG hR realization hι hf,
          ∃ W : ℂ → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U,
            KPContActualClearedSmoothRepresentatives.Properties
              F ζ hζ C R P H U μG hμG hR realization ι buffer
                KPContinuation.spectralDomain f χ source W ∧
            Nonempty (KPContActualChamberFormulaEquality.FormulaConclusions
              F ζ hζ C R P H U μG hμG hR realization ι f buffer χ source hι hf domain W) := by
  obtain ⟨buffer,source,⟨domain⟩⟩ := kp_cont_actual_chamber_domain_defect
    F ζ hζ C μG hμG R hR P H U realization ι hι f hf T hT χ
  have hStage := KPContActualChamberFormulaEquality.formula_stage F ζ _ C R P H U ι hι
  obtain ⟨W,hW⟩ := kp_cont_actual_cleared_smooth_representatives F ζ _ C R P H U μG hμG hR realization
    ι hι hStage KPContinuation.spectralDomain KPContinuation.spectralDomain_isOpen Set.Subset.rfl
    f hf buffer χ source
  refine ⟨buffer,source,domain,W,hW,?_⟩
  exact KPContActualChamberFormulaEquality.conclusions_same_domain
    F ζ _ C R P H U μG hμG hR realization ι f buffer χ source hι hf domain W hW

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SphericalScalarPoleClearing
section








noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

 def cutoff (T : ℝ) : KPCutoffSource.SmoothCuspCutoff T where
  toFun t := Real.smoothTransition (t - T)
  smooth := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  zero_below t ht := Real.smoothTransition.zero_of_nonpos (by linarith)
  one_above t ht := Real.smoothTransition.one_of_one_le (by linarith)

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem word_smul (w : List (Fin (groupDimension F))) (c : ℂ)
    (u : KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ → ℂ) :
    actualRightWord F ζ hζ w (c • u) = c • actualRightWord F ζ hζ w u := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [actualRightWord, ih]
    funext g
    exact deriv_const_mul_field c

variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ

 theorem scalar_analytic_of_right_holomorphic
    (u : ℂ → G → ℂ) (O : Set ℂ) (hO : IsOpen O)
    (hu : ∀ D : GroupChart F ζ hζ level R P H,
      KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
        (fun s x => u s (D.groupLift x)) O) (g : G) :
    AnalyticOnNhd ℂ (fun s => u s g) O := by
  obtain ⟨D, hD⟩ := chart_at_point F ζ hζ level R P H g
  let K : Set (KPContLocalNorm.Space (groupDimension F)) := {0}
  have hK : IsCompact K := isCompact_singleton
  have hKT : K ⊆ D.T.carrier := by
    intro x hx
    simpa only [K, Set.mem_singleton_iff.mp hx] using D.zero_mem
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j, hj, he⟩ := (hu D).2 K hK hKT [(1, [])]
  let x : K := ⟨0, Set.mem_singleton 0⟩
  have hjg : Set.EqOn (fun s => j s x) (fun s => u s g) O := by
    intro s hs
    simpa only [KPContRightJets.rightCombination, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, KPContRightJets.rightWord, one_mul, add_zero,
      x, hD] using he s hs x
  have hd : DifferentiableOn ℂ (fun s => j s x) O := by
    let L : C(K, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM (R := ℂ) x
    exact L.differentiable.comp_differentiableOn hj
  exact (hd.congr hjg.symm).analyticOnNhd hO

 theorem scalar_line_construction
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U) (hv : v ≠ 0) :
    ∃ Z : ℂ → Smooth,
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g : G,
        groupScalar F ζ hζ C R P H U (Z s) g =
          ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * g)) ∧
      ∀ c ∈ KPContinuation.spectralDomain,
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → Smooth,
            SmoothTaylorData F ζ hζ C R P H U (Metric.ball c r) N ∧
            ∀ s ∈ Metric.ball c r, s ≠ c →
              groupScalar F ζ hζ C R P H U (N s) =
                (s - c) • groupScalar F ζ hζ C R P H U (Z s) := by
  let ι : ℂ →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U :=
    LinearMap.toSpanSingleton ℂ _ v
  have hι : Function.Injective ι := by
    intro a b hab
    exact (smul_left_injective ℂ (m := v) hv) hab
  let realization : KPContActualFixedSectorRealization.LevelRealization
      F ζ hζ level R P H := canonicalRealization
  let T : ℝ := (H.atlas level).threshold + 1
  have hT : (H.atlas level).threshold < T := by dsimp [T]; linarith
  let χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U →
      KPCutoffSource.SmoothCuspCutoff T := fun _ => cutoff T
  have hf : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) KPContinuation.spectralDomain :=
    differentiableOn_const _
  obtain ⟨buffer, source, domain, W, hW, ⟨formula⟩⟩ :=
    kp_cont_actual_chamber_formula_equality F ζ hζ C R.adelicHaar R.adelic_isHaar R rfl
      P H U realization ι hι (fun _ => 1) hf T hT χ
  let Z : ℂ → Smooth := E F ζ hζ C R P H U KPContinuation.spectralDomain
    (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U
      R.adelicHaar R.adelic_isHaar rfl realization KPContinuation.spectralDomain)
    source.descent.cutoff W
  refine ⟨Z, ?_, ?_⟩
  · intro s hs g
    rw [formula.group_equal s hs g]
    unfold KPContActualChamberNormalSeries.E
    congr 1
    funext q
    unfold KPContActualChamberNormalSeries.term KPContActualSphericalFlatStage.L
      KPContFlatCommonLevelKernel.L
    simp [ι, lift_eq]
  · have hStage := stageConclusions F ζ hζ C R P H U ι hι
    have hHilb := kp_cont_actual_hilbert_simple_germs F ζ hζ C R P H U
      R.adelicHaar R.adelic_isHaar rfl realization ι hι hStage
      KPContinuation.spectralDomain KPContinuation.spectralDomain_isOpen Set.Subset.rfl
      (fun _ => 1) hf buffer χ source
    intro c hc
    obtain ⟨r, hr, hb, hi, w, hw, he, _⟩ := hHilb.simple_germs c hc
    obtain ⟨N⟩ := hW.continuation.every_germ c hc r hr hb hi w hw he
    exact ⟨r, hr, hb, numerator F ζ hζ C R P H U source.descent.cutoff c N.W,
      N.numerator_data, N.punctured_group⟩

 theorem spherical_word_scalar_producer
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (w : List (Fin (groupDimension F))) :
    ∃ A N : ℂ → G → ℂ,
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g,
        A s g = actualRightWord F ζ hζ w
          (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h)) g) ∧
      (∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
        (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → N s = s • A s) ∧
        (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball (0 : ℂ) r)) ∧
        (∀ D : GroupChart F ζ hζ level R P H,
          KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
            (fun s x => N s (D.groupLift x)) (Metric.ball (0 : ℂ) r)) := by
  by_cases hv : v = 0
  · subst v
    refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, 1 / 6, by norm_num,
      KPContinuation.exceptionalBall_subset_spectralDomain, ?_, ?_, ?_⟩
    · intro s hs g
      have hz : (KPContFlatSourceRecipe.flatR F ζ hζ s
          (0 : KPContActualSphericalFlatStage.Stage F ζ hζ U).val).val = fun _ => 0 := by
        funext h
        simp
      rw [hz]
      simp only [tsum_zero]
      have hwz : actualRightWord F ζ hζ w (fun _ => 0) = fun _ => 0 := by
        induction w with
        | nil => rfl
        | cons b w ih =>
          simp only [actualRightWord, ih]
          funext h
          exact deriv_const _ _
      exact (congrFun hwz g).symm
    · intro g s hs
      exact (analyticAt_const (v := (0 : ℂ))).meromorphicAt
    · intro s hs hne
      ext g
      simp
    · intro g s hs
      exact analyticAt_const
    · intro D
      refine ⟨fun s hs => contDiffOn_const, ?_⟩
      intro K hK hKT terms
      exact ⟨fun _ => 0, differentiableOn_const _, fun s hs x => by
        have hz (a : List (Fin (groupDimension F))) :
            KPContRightJets.rightWord D.fields a (fun _ => (0 : ℂ)) = fun _ => 0 := by
          induction a with
          | nil => rfl
          | cons b a ih => simp [KPContRightJets.rightWord, ih]
        simp [KPContRightJets.rightCombination, hz]⟩
  · obtain ⟨Z, hch, hlocal⟩ := scalar_line_construction F ζ hζ C R P H U v hv
    let A : ℂ → G → ℂ := fun s => actualRightWord F ζ hζ w
      (groupScalar F ζ hζ C R P H U (Z s))
    have hwordlocal (c : ℂ) (hc : c ∈ KPContinuation.spectralDomain) :
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → G → ℂ,
            (∀ D : GroupChart F ζ hζ level R P H,
              KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
                (fun s x => N s (D.groupLift x)) (Metric.ball c r)) ∧
            (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball c r)) ∧
            ∀ s ∈ Metric.ball c r, s ≠ c → N s = (s - c) • A s := by
      obtain ⟨r, hr, hb, N, hN, he⟩ := hlocal c hc
      let M : ℂ → G → ℂ := fun s => actualRightWord F ζ hζ w
        (groupScalar F ζ hζ C R P H U (N s))
      have hM (D : GroupChart F ζ hζ level R P H) :
          KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
            (fun s x => M s (D.groupLift x)) (Metric.ball c r) :=
        actualRightWord_compact_holomorphy D _ _ (hN.right_holomorphic D) w
      refine ⟨r, hr, hb, M, hM,
        scalar_analytic_of_right_holomorphic F ζ hζ C R P H U M _ Metric.isOpen_ball hM, ?_⟩
      intro s hs hne
      dsimp [M, A]
      rw [he s hs hne, word_smul]
    have hm (g : G) : MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain := by
      intro c hc
      obtain ⟨r, hr, hb, N, hNj, hNa, he⟩ := hwordlocal c hc
      have hcenter : c ∈ Metric.ball c r := Metric.mem_ball_self hr
      have hn := ((hNa g) c hcenter).meromorphicAt
      have hq : MeromorphicAt (fun s => N s g / (s - c)) c :=
        hn.div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
      apply hq.congr
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hcenter),
        self_mem_nhdsWithin] with s hs hne
      have hsne : s ≠ c := by simpa using hne
      have heq := congrFun (he s hs hsne) g
      change N s g = (s - c) * A s g at heq
      rw [heq]
      exact mul_div_cancel_left₀ (A s g) (sub_ne_zero.mpr hsne)
    have hzero : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
      norm_num [KPContinuation.spectralDomain]
    obtain ⟨r, hr, hb, N, hNj, hNa, he⟩ := hwordlocal 0 hzero
    refine ⟨A, N, ?_, hm, r, hr, hb, ?_, hNa, hNj⟩
    · intro s hs g
      have hz : groupScalar F ζ hζ C R P H U (Z s) =
          fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h) :=
        funext (hch s hs)
      exact congrFun (congrArg (actualRightWord F ζ hζ w) hz) g
    · simpa only [sub_zero] using he

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FiniteWordNumerator
section






noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.FiniteWordNumerator
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming spherical_word_scalar_producer → spherical_word_scalar_producer
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

include C R P H

 theorem finite_word_numerator
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (Q : ℂ → ℂ) (S T : ℂ → G F ζ hζ → ℂ) (r : ℝ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      (∀ g, MeromorphicOn (fun s => S s g) KPContinuation.spectralDomain) ∧
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g,
        S s g = Q s * eisenstein F ζ hζ K f s g) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, Q s ≠ 0) ∧
      (∀ g, AnalyticOnNhd ℂ (fun s => T s g) (Metric.ball (0 : ℂ) r)) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → ∀ g, T s g = s * S s g := by
  obtain ⟨n, U, m, v, w, Q, B, hQ, hQ0, ⟨r₀, hr₀, hb₀, hne₀⟩, hB, hrec, hch⟩ :=
    literal_finite_word_chamber F ζ hζ K hK f
  have hp (i : Fin n) (j : Fin (m i)) :=
    spherical_word_scalar_producer F ζ hζ C R P H (U i) (v i j) (w i j)
  choose A N hAc hAm r hr hb hclear hNa hNj using hp
  let S : ℂ → G F ζ hζ → ℂ := fun s g => ∑ i, ∑ j, B i j s * A i j s g
  let T : ℂ → G F ζ hζ → ℂ := fun s g => ∑ i, ∑ j, B i j s * N i j s g
  have hall : ∀ᶠ s in 𝓝 (0 : ℂ),
      s ∈ Metric.ball (0 : ℂ) r₀ ∧ ∀ i j, s ∈ Metric.ball (0 : ℂ) (r i j) := by
    apply Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr i j))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨Q, S, T, ρ, hQ, hQ0, ?_, ?_, hρ,
    (fun s hs => hb₀ (hρsub hs).1), (fun s hs => hne₀ s (hρsub hs).1), ?_, ?_⟩
  · intro g s hs
    apply MeromorphicAt.fun_sum
    intro i _
    apply MeromorphicAt.fun_sum
    intro j _
    exact ((hB i j) s hs).meromorphicAt.mul (hAm i j g s hs)
  · intro s hs g
    dsimp [S]
    simp_rw [hAc _ _ s hs]
    exact (hch s hs g).symm
  · intro g s hs
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact ((hB i j) s (hb₀ (hρsub hs).1)).mul
      ((hNa i j g) s ((hρsub hs).2 i j))
  · intro s hs hne g
    dsimp [T, S]
    have he (i : Fin n) (j : Fin (m i)) : N i j s g = s * A i j s g :=
      congrFun (hclear i j s ((hρsub hs).2 i j) hne) g
    simp_rw [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.FiniteWordNumerator

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SphericalWordLocalContinuation
section






noncomputable section
open scoped Classical NumberField Topology
open Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource
open KPLiteralRaw KPContActualSphericalRightFieldIdentification
open KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_line_construction → scalar_line_construction
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ

include C R P H in

theorem spherical_word_local_continuation
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (w : List (Fin (groupDimension F))) :
    ∃ A : ℂ → G → ℂ,
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g,
        A s g = actualRightWord F ζ hζ w
          (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (rationalLift F ζ hζ (Quotient.out c) * h)) g) ∧
      ∀ c ∈ KPContinuation.spectralDomain,
        ∃ (r : ℝ) (N : ℂ → G → ℂ),
          0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball c r)) ∧
          ∀ s ∈ Metric.ball c r, s ≠ c → ∀ g, N s g = (s-c) * A s g := by
  by_cases hv : v = 0
  · subst v
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro s hs g
      have hz : (KPContFlatSourceRecipe.flatR F ζ hζ s
          (0 : KPContActualSphericalFlatStage.Stage F ζ hζ U).val).val = fun _ => 0 := by
        funext h
        simp
      rw [hz]
      simp only [tsum_zero, word_zero]
    · intro c hc
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp KPContinuation.spectralDomain_isOpen c hc
      exact ⟨r, fun _ _ => 0, hr, hb, fun _ _ _ => analyticAt_const,
        fun _ _ _ _ => by simp⟩
  · obtain ⟨Z, hch, hlocal⟩ := scalar_line_construction F ζ hζ C R P H U v hv
    let A : ℂ → G → ℂ := fun s => actualRightWord F ζ hζ w
      (groupScalar F ζ hζ C R P H U (Z s))
    refine ⟨A, ?_, ?_⟩
    · intro s hs g
      have hz : groupScalar F ζ hζ C R P H U (Z s) =
          fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (rationalLift F ζ hζ (Quotient.out c) * h) := funext (hch s hs)
      exact congrFun (congrArg (actualRightWord F ζ hζ w) hz) g
    · intro c hc
      obtain ⟨r, hr, hb, N, hN, he⟩ := hlocal c hc
      let M : ℂ → G → ℂ := fun s => actualRightWord F ζ hζ w
        (groupScalar F ζ hζ C R P H U (N s))
      have hM (D : GroupChart F ζ hζ level R P H) :
          KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
            (fun s x => M s (D.groupLift x)) (Metric.ball c r) :=
        actualRightWord_compact_holomorphy D _ _ (hN.right_holomorphic D) w
      refine ⟨r, M, hr, hb,
        scalar_analytic_of_right_holomorphic F ζ hζ C R P H U M _ Metric.isOpen_ball hM, ?_⟩
      intro s hs hne g
      change actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (N s)) g = _
      rw [he s hs hne, word_smul]
      rfl

end DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothGerms.JointNumeratorEvaluation
section






noncomputable section
open scoped Classical NumberField Topology
open Filter
namespace DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity
open KPContActualSphericalRightFieldIdentification KPContLocalNorm
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 theorem right_holomorphic_joint (D : GroupChart F ζ hζ U R P H)
    (O : Set ℂ) (hO : IsOpen O) (f : ℂ → Space (groupDimension F) → ℂ)
    (hf : KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields f O) :
    ContinuousOn (fun p : ℂ × Space (groupDimension F) => f p.1 p.2)
      (O ×ˢ D.T.carrier) := by
  intro p hp
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.isOpen_ball.mem_nhds hp.2)
  let K := Metric.closedBall p.2 r
  have hK : IsCompact K := isCompact_closedBall _ _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j, hj, he⟩ := hf.2 K hK hb [(1, [])]
  have hje : ∀ s ∈ O, ∀ x : K, j s x = f s x := by
    intro s hs x
    simpa [KPContRightJets.rightCombination, KPContRightJets.rightWord] using he s hs x
  have hsN : ∀ᶠ q : ℂ × Space (groupDimension F) in 𝓝 p, q.1 ∈ O :=
    continuous_fst.continuousAt.preimage_mem_nhds (hO.mem_nhds hp.1)
  have hxN : ∀ᶠ q : ℂ × Space (groupDimension F) in 𝓝 p, q.2 ∈ K :=
    continuous_snd.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)
  have hcj : ContinuousAt j p.1 := hj.continuousOn.continuousAt (hO.mem_nhds hp.1)
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hjN := Metric.tendsto_nhds.mp (hcj.comp continuous_fst.continuousAt) (ε / 2) (by positivity)
  have hx : ∀ᶠ q : ℂ × Space (groupDimension F) in 𝓝 p,
      dist (f p.1 q.2) (f p.1 p.2) < ε / 2 :=
    Metric.tendsto_nhds.mp
      (((hf.1 p.1 hp.1).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hp.2)).comp continuous_snd.continuousAt)
      (ε / 2) (by positivity)
  filter_upwards [hsN, hxN, hjN, hx] with q hqs hqx hqj hqd
  have hd : dist (f q.1 q.2) (f p.1 q.2) < ε / 2 := by
    rw [← hje q.1 hqs ⟨q.2, hqx⟩, ← hje p.1 hp.1 ⟨q.2, hqx⟩]
    exact (ContinuousMap.dist_apply_le_dist ⟨q.2, hqx⟩).trans_lt hqj
  exact (dist_triangle _ (f p.1 q.2) _).trans_lt (by linarith)

 theorem actual_joint_of_groupCharts (E : ℂ → KPSmoothLocalQuotientCharts.ActualCover F ζ hζ → ℂ)
    (O : Set ℂ) (hO : IsOpen O)
    (hlevel : ∀ s ∈ O, ∀ g, ∀ u : U.toOpenSubgroup,
      E s (g * (u.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) = E s g)
    (hchart : ∀ D : GroupChart F ζ hζ U R P H,
      KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
        (fun s x => E s (D.groupLift x)) O) :
    ContinuousOn (fun p : ℂ × KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => E p.1 p.2)
      (O ×ˢ Set.univ) := by
  intro p hp
  obtain ⟨D, hD⟩ := chart_at_point F ζ hζ U R P H p.2
  have hc := right_holomorphic_joint D O hO _ (hchart D)
  have hc0 : ContinuousAt (fun q : ℂ × Space (groupDimension F) => E q.1 (D.groupLift q.2)) (p.1, 0) :=
    hc.continuousAt ((hO.prod Metric.isOpen_ball).mem_nhds ⟨hp.1, D.zero_mem⟩)
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp hc0 ε hε
  change {q : ℂ × Space (groupDimension F) |
    dist (E q.1 (D.groupLift q.2)) (E p.1 (D.groupLift 0)) < ε} ∈ 𝓝 (p.1, 0) at he
  rw [nhds_prod_eq, Filter.mem_prod_iff] at he
  obtain ⟨A, hA, B, hB, hAB⟩ := he
  have hBT : B ∩ D.T.carrier ∈ 𝓝 (0 : Space (groupDimension F)) :=
    inter_mem hB (Metric.isOpen_ball.mem_nhds D.zero_mem)
  have hg := D.piece_nhds (B ∩ D.T.carrier) hBT Set.inter_subset_right
  have hsN : ∀ᶠ q : ℂ × KPSmoothLocalQuotientCharts.ActualCover F ζ hζ in 𝓝 p, q.1 ∈ A ∩ O :=
    continuous_fst.continuousAt.preimage_mem_nhds (inter_mem hA (hO.mem_nhds hp.1))
  have hgN : ∀ᶠ q : ℂ × KPSmoothLocalQuotientCharts.ActualCover F ζ hζ in 𝓝 p,
      q.2 ∈ D.piece (B ∩ D.T.carrier) :=
    continuous_snd.continuousAt.preimage_mem_nhds (hD ▸ hg)
  filter_upwards [hsN, hgN] with q hqs hqg
  obtain ⟨x, hx, u, heq⟩ := hqg
  rw [heq, hlevel q.1 hqs.2 _ u, ← hD]
  exact hAB (show (q.1, x) ∈ A ×ˢ B from ⟨hqs.1, hx.1⟩)

 theorem actual_word_right_level
    (f : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ → ℂ)
    (hf : ∀ g, ∀ u : U.toOpenSubgroup,
      f (g * (u.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) = f g)
    (w : List (Fin (groupDimension F))) (g) (u : U.toOpenSubgroup) :
    actualRightWord F ζ hζ w f (g * (u.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) =
      actualRightWord F ζ hζ w f g := by
  induction w generalizing g with
  | nil => exact hf g u
  | cons b w ih =>
    change deriv _ 0 = deriv _ 0
    congr 1
    funext t
    have hc := RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ
      (KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F b) 1))
      (show PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ from
        ⟨u.val.val, by
          have hu : u.val.val ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ := u.val.property
          simpa only [KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_finiteSubgroup_eq F ζ hζ] using hu⟩)
    change Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F b) 1)))
      (u.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) at hc
    rw [mul_assoc, hc.eq.symm, ← mul_assoc]
    exact ih _

end DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ChamberAnalyticity
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralChamberAnalytic
open KPLiteralRaw KPLiteralChamber

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem flat_entire (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (g : G F ζ hζ) :
    Differentiable ℂ (fun s => f.val s g) := by
  have he : (fun s => f.val s g) =
      (fun s => compactExtension F ζ hζ K hK (f.val 0) s g) := by
    funext s
    exact (compactExtension_eq_flat F ζ hζ K hK f s g).symm
  rw [he]
  unfold compactExtension KPGlobalExceptionalParameter.realLogPower
  fun_prop

theorem chamber_locally_uniform (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (g : G F ζ hζ) :
    SummableLocallyUniformlyOn
      (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
        fun s => f.val s (rationalLift F ζ hζ (Quotient.out c) * g))
      {s : ℂ | (1 : ℝ) / 3 < s.re} := by
  apply SummableLocallyUniformlyOn_of_locally_bounded
    (isOpen_lt continuous_const Complex.continuous_re)
  intro P hPc hP
  obtain ⟨b, hb, hbound⟩ := chamber_scalar_compact_majorants F ζ hζ K hK f
    P hP hPc {g} isCompact_singleton
  exact ⟨b, hb, fun c s hs => hbound c s hs g (Set.mem_singleton g)⟩

theorem raw_chamber_analytic (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (s : ℂ)
    (hs : (1 : ℝ) / 3 < s.re) (g : G F ζ hζ) :
    AnalyticAt ℂ (fun z => eisenstein F ζ hζ K f z g) s := by
  have ho : IsOpen {s : ℂ | (1 : ℝ) / 3 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hd := (chamber_locally_uniform F ζ hζ K hK f g).differentiableOn ho
    (fun c z _ => (flat_entire F ζ hζ K hK f
      (rationalLift F ζ hζ (Quotient.out c) * g)) z)
  exact hd.analyticAt (ho.mem_nhds hs)

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralChamberAnalytic

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarFlatSections
section







noncomputable section
open scoped Classical NumberField Topology
open Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.FiniteWordNumerator renaming finite_word_numerator → finite_word_numerator
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

 theorem normalize_div_chamber {O V : Set ℂ} (hO : IsPreconnected O)
    (hVO : V ⊆ O) (hV : IsOpen V)
    (q S E : ℂ → ℂ) (hq : AnalyticOnNhd ℂ q O) (hq0 : q 0 = 1)
    (hz : (0 : ℂ) ∈ O) (hS : MeromorphicOn S O) (hE : AnalyticOnNhd ℂ E V)
    (hpin : ∀ z ∈ V, S z = q z * E z) :
    ∀ z ∈ V, toMeromorphicNFOn (fun s => S s / q s) O z = E z := by
  have hqne : ∀ᶠ z in codiscreteWithin O, q z ≠ 0 := by
    rcases hq.eqOn_zero_or_eventually_ne_zero_of_preconnected hO with he | hn
    · have hh := he hz
      simp only [hq0, Pi.zero_apply] at hh
      exact (one_ne_zero hh).elim
    · exact hn
  have hm : MeromorphicOn (fun s => S s / q s) O := hS.div hq.meromorphicOn
  intro z hzV
  have hg : (fun s => S s / q s) =ᶠ[𝓝[≠] z] E := by
    have hn := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hqne z (hVO hzV)
    filter_upwards [hn, nhdsWithin_le_nhds (hV.mem_nhds hzV)] with s hs hv
    rw [hpin s hv, mul_div_cancel_left₀ _ (hs (hVO hv))]
  have hn := hm.toMeromorphicNFOn_eq_self_on_nhdsNE (hVO hzV)
  have hf := meromorphicNFOn_toMeromorphicNFOn (fun s => S s / q s) O (hVO hzV)
  exact ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hE z hzV).meromorphicNFAt).mp
    (hn.trans hg)).eq_of_nhds

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

include C R P H in

theorem literal_scalar_continuation
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ E : ℂ → G F ζ hζ → ℂ,
      (∀ g, MeromorphicNFOn (fun s => E s g) KPContinuation.spectralDomain) ∧
      ∀ s, (1 / 3 : ℝ) < s.re → ∀ g, E s g = eisenstein F ζ hζ K f s g := by
  obtain ⟨Q, S, T, r, hQ, hQ0, hS, hSc, hr, hb, hne, hT, hclear⟩ :=
    finite_word_numerator F ζ hζ C R P H K hK f
  let E : ℂ → G F ζ hζ → ℂ := fun s g =>
    toMeromorphicNFOn (fun z => S z g / Q z) KPContinuation.spectralDomain s
  refine ⟨E, fun g => meromorphicNFOn_toMeromorphicNFOn _ _, ?_⟩
  intro s hs g
  apply normalize_div_chamber KPContinuation.spectralDomain_isConnected.isPreconnected
    KPContinuation.convergenceHalfPlane_subset_spectralDomain
    (isOpen_lt continuous_const Complex.continuous_re) Q (fun z => S z g)
    (fun z => eisenstein F ζ hζ K f z g) hQ hQ0
    (by norm_num [KPContinuation.spectralDomain]) (hS g)
    (fun z hz => KPLiteralExceptionalResidue.LiteralChamberAnalytic.raw_chamber_analytic F ζ hζ K hK f z hz g)
    (fun z hz => hSc z hz g) s hs

end DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ChamberSeries
section







noncomputable section
namespace DedekindZetaZeroFree.EisensteinFourierContinuation
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem flat_entire (R : PrincipalMellin.ActualRecipe S η)
    (Q : AdmissibleFlatSources R) (v : R.A.UnitQuotient) (g : Group R) :
    Differentiable ℂ (fun s => (Q.flat v).val s g) :=
  KPLiteralExceptionalResidue.LiteralChamberAnalytic.flat_entire
    F R.A.zeta12 R.A.primitive_zeta12 Q.K Q.iwasawa (Q.flat v) g

end DedekindZetaZeroFree.EisensteinFourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FlatSectionResolvent
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_scalar_continuation
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (B : JointRootAlignedSources R N) (v : R.A.UnitQuotient) :
    ∃ E : ℂ → Functions R,
      (∀ g, MeromorphicNFOn (fun s => E s g) KPContinuation.spectralDomain) ∧
      ∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
        E s g = KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
          B.sources.K (B.sources.flat v) s g := by
  let ζ := R.A.zeta12
  let hζ := R.A.primitive_zeta12
  letI : T2Space (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨C, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨Haar, _, _, P, ⟨H⟩⟩ :=
    kp_ms_fixed_haar_disintegration F ζ hζ
      (Measure.haar : Measure (KPLiteralRaw.G F ζ hζ)) inferInstance
  exact literal_scalar_continuation F ζ hζ C Haar P H
    B.sources.K B.sources.iwasawa (B.sources.flat v)

end DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarRegularization
section






noncomputable section
open scoped Classical NumberField Topology
open Filter
namespace DedekindZetaZeroFree.SharedSource
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.FiniteWordNumerator renaming finite_word_numerator → finite_word_numerator
open _root_.DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource renaming normalize_div_chamber → normalize_div_chamber
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (μ : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ μ P)

include C μ P H in

theorem literal_scalar_clearing
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (E N : ℂ → Functions F ζ hζ) (r : ℝ),
      (∀ g, MeromorphicNFOn (fun s => E s g) KPContinuation.spectralDomain) ∧
      (∀ s, (1 / 3 : ℝ) < s.re → ∀ g, E s g = eisenstein F ζ hζ K f s g) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball (0 : ℂ) r)) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → N s = s • E s := by
  obtain ⟨Q, A, T, r, hQ, hQ0, hA, hAc, hr, hb, hQne, hT, hclear⟩ :=
    finite_word_numerator F ζ hζ C μ P H K hK f
  let E : ℂ → Functions F ζ hζ := fun s g =>
    toMeromorphicNFOn (fun z => A z g / Q z) KPContinuation.spectralDomain s
  let N : ℂ → Functions F ζ hζ := fun s g => T s g / Q s
  have hE (g) : MeromorphicNFOn (fun s => E s g) KPContinuation.spectralDomain :=
    meromorphicNFOn_toMeromorphicNFOn _ _
  refine ⟨E, N, r, hE, ?_, hr, hb, ?_, ?_⟩
  · intro s hs g
    exact normalize_div_chamber KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain
      (isOpen_lt continuous_const Complex.continuous_re) Q (fun z => A z g)
      (fun z => eisenstein F ζ hζ K f z g) hQ hQ0
      (by norm_num [KPContinuation.spectralDomain]) (hA g)
      (fun z hz => KPLiteralExceptionalResidue.LiteralChamberAnalytic.raw_chamber_analytic
        F ζ hζ K hK f z hz g) (fun z hz => hAc z hz g) s hs
  · intro g s hs
    exact (hT g s hs).div (hQ s (hb hs)) (hQne s hs)
  · intro s hs hs0
    funext g
    let B : ℂ → ℂ := fun z => T z g / Q z / z
    have hBa : AnalyticAt ℂ B s :=
      ((hT g s hs).div (hQ s (hb hs)) (hQne s hs)).div analyticAt_id hs0
    have he : (fun z => E z g) =ᶠ[𝓝[≠] s] B := by
      have hm := (hA g).div hQ.meromorphicOn
      have hn := hm.toMeromorphicNFOn_eq_self_on_nhdsNE (hb hs)
      filter_upwards [hn, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hs),
        nhdsWithin_le_nhds (eventually_ne_nhds hs0)] with z hz hzr hz0
      change E z g = A z g / Q z at hz
      rw [hz]
      dsimp [B]
      rw [hclear z hzr hz0 g]
      field_simp
    have heq := (((hE g) (hb hs)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      hBa.meromorphicNFAt).mp he |>.eq_of_nhds
    change E s g = T s g / Q s / s at heq
    change T s g / Q s = s * E s g
    rw [heq]
    field_simp

include C μ P H in

theorem literal_exceptional_germ
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) :
    ∃ E cleared : Flat F ζ hζ K → ℂ → Functions F ζ hζ,
      ExceptionalGerm F ζ hζ K E cleared ∧
      ∀ f g, MeromorphicNFOn (fun s => E f s g) KPContinuation.spectralDomain := by
  classical
  choose E N r hE hch hr hb hN hclear using
    literal_scalar_clearing F ζ hζ C μ P H K hK
  refine ⟨E, N, ⟨hch, ?_⟩, hE⟩
  intro f
  exact ⟨KPContinuation.spectralDomain, r f, KPContinuation.spectralDomain_isOpen,
    KPContinuation.spectralDomain_isConnected,
    KPContinuation.convergenceHalfPlane_subset_spectralDomain, hr f, hb f,
    fun g => (hE f g).meromorphicOn, hclear f, hN f⟩

section OwnedGeometry
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem literal_exceptional_germ_exists
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) :
    ∃ E cleared : Flat F ζ hζ K → ℂ → Functions F ζ hζ,
      ExceptionalGerm F ζ hζ K E cleared ∧
      ∀ f g, MeromorphicNFOn (fun s => E f s g) KPContinuation.spectralDomain := by
  letI : T2Space (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨M, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨μ, _, _, P, ⟨J⟩⟩ :=
    kp_ms_fixed_haar_disintegration F ζ hζ
      (MeasureTheory.Measure.haar : MeasureTheory.Measure (G F ζ hζ)) inferInstance
  exact literal_exceptional_germ F ζ hζ M μ P J K hK
end OwnedGeometry

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.FiniteTranslateExponentialExpansion
section









noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField
namespace DedekindZetaZeroFree.KPLiteralTensorEquivariance.FiniteClearedCovariance
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem finite_translate_orbit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (N K : Subgroup G) [N.Normal]
    (hK : IsCompact (K : Set G)) (U : OpenSubgroup N)
    (hnorm : ∀ k : K, ∀ j : U, k.val⁻¹ * j.val.val * k.val ∈ U.toSubgroup.map N.subtype)
    (f : V) (hU : ∀ j : U, ρ j.val.val f = f)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k : K => ρ k.val f))))
    (a : N) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k : K => ρ k.val (ρ a.val f)))) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let W := Submodule.span ℂ (Set.range (fun k : K => ρ k.val f))
  let : FiniteDimensional ℂ W := hfin
  have hUW (j : U) : ∀ w ∈ W, ρ j.val.val w = w := by
    intro w hw
    apply Submodule.span_induction (p := fun w _ => ρ j.val.val w = w) ?_ ?_ ?_ ?_ hw
    · rintro w ⟨k, rfl⟩
      obtain ⟨b, hb, he⟩ := hnorm k j
      have h := hU ⟨b, hb⟩
      change b.val = k.val⁻¹ * j.val.val * k.val at he
      have he' : k.val * b.val = j.val.val * k.val := by rw [he]; group
      calc
        ρ j.val.val (ρ k.val f) = ρ (j.val.val * k.val) f := by rw [map_mul]; rfl
        _ = ρ k.val (ρ b.val f) := by rw [← he', map_mul]; rfl
        _ = ρ k.val f := by rw [h]
    · simp
    · intro x y hx hy hxe hye
      simp only [map_add, hxe, hye]
    · intro c x hx hxe
      simp only [map_smul, hxe]
  let b : K → N := fun k => ⟨k.val * a.val * k.val⁻¹, Subgroup.Normal.conj_mem a.val a.property k.val⟩
  have hb : Continuous b := by
    exact ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv).subtype_mk _
  let c : K → N ⧸ U.toSubgroup := fun k => QuotientGroup.mk (b k)
  have hc : Continuous c := QuotientGroup.continuous_mk.comp hb
  have : DiscreteTopology (N ⧸ U.toSubgroup) := inferInstance
  have hB := ((IsLocallyConstant.iff_continuous c).mpr hc).range_finite
  let B := Set.range c
  let : Finite B := hB.to_subtype
  let r : B → K := fun m => Classical.choose m.property
  have hr (m : B) : c (r m) = m.val := Classical.choose_spec m.property
  let spaces : B → Submodule ℂ V := fun m => W.map (ρ (b (r m)).val)
  have : ∀ m, FiniteDimensional ℂ (spaces m) := fun _ => inferInstance
  have : FiniteDimensional ℂ ↥(⨆ m, spaces m) := inferInstance
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ m, spaces m)
  apply Submodule.span_le.mpr
  rintro w ⟨k, rfl⟩
  let m : B := ⟨c k, Set.mem_range_self k⟩
  have hmk : c (r m) = c k := hr m
  have hj : (b (r m))⁻¹ * b k ∈ U := QuotientGroup.eq.mp hmk
  let j : U := ⟨(b (r m))⁻¹ * b k, hj⟩
  have he : b k = b (r m) * j.val := by simp [j]
  have he' : (b k).val * k.val = k.val * a.val := by simp [b, mul_assoc]
  apply Submodule.mem_iSup_of_mem m
  apply Submodule.mem_map.mpr
  refine ⟨ρ k.val f, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  calc
    ρ (b (r m)).val (ρ k.val f) = ρ (b (r m)).val (ρ j.val.val (ρ k.val f)) := by
      rw [hUW j _ (Submodule.subset_span ⟨k, rfl⟩)]
    _ = ρ (b k).val (ρ k.val f) := by rw [he]; simp [map_mul]
    _ = ρ k.val (ρ a.val f) := by
      change (ρ (b k).val * ρ k.val) f = (ρ k.val * ρ a.val) f
      rw [← map_mul, ← map_mul, he']

 def orbitMask {G : Type*} (m : G → ℝ) (a : ℝ) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f g := if m g = a then f g else 0
  map_add' f h := by ext g; by_cases hh : m g = a <;> simp [hh]
  map_smul' c f := by ext g; by_cases hh : m g = a <;> simp [hh]

private theorem masked_orbit_finite {G : Type*} [Group G]
    (K : Subgroup G) (f : G → ℂ) (m : G → ℝ) (a : ℝ)
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k : K => fun g => f (g * k.val)))))
    (hm : (Set.range (fun k : K => fun g => m (g * k.val))).Finite) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k : K =>
      fun g => if m (g * k.val) = a then f (g * k.val) else 0))) := by
  let W := Submodule.span ℂ (Set.range (fun k : K => fun g => f (g * k.val)))
  let : FiniteDimensional ℂ W := hf
  let B := Set.range (fun k : K => fun g => m (g * k.val))
  let : Finite B := hm.to_subtype
  let spaces : B → Submodule ℂ (G → ℂ) := fun h => W.map (orbitMask h.val a)
  have : ∀ h, FiniteDimensional ℂ (spaces h) := fun _ => inferInstance
  have : FiniteDimensional ℂ ↥(⨆ h, spaces h) := inferInstance
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ h, spaces h)
  apply Submodule.span_le.mpr
  rintro w ⟨k, rfl⟩
  apply Submodule.mem_iSup_of_mem (⟨_, Set.mem_range_self k⟩ : B)
  exact Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨k, rfl⟩, rfl⟩

private theorem kfinite_iff_finite_orbit {G : Type*} [Group G]
    (ρ : Representation ℂ G (G → ℂ)) (K : Subgroup G) (f : G → ℂ) :
    (∃ S : Submodule ℂ (G → ℂ), Module.Finite ℂ S ∧ f ∈ S ∧
      ∀ k : K, ∀ v ∈ S, ρ k.val v ∈ S) ↔
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k : K => ρ k.val f))) := by
  constructor
  · rintro ⟨S, hS, hf, hs⟩
    let : Module.Finite ℂ S := hS
    apply Submodule.finiteDimensional_of_le (S₂ := S)
    apply Submodule.span_le.mpr
    rintro v ⟨k, rfl⟩
    exact hs k f hf
  · intro h
    let W := Submodule.span ℂ (Set.range (fun k : K => ρ k.val f))
    refine ⟨W, h, ?_, ?_⟩
    · have h1 : ρ (1 : K).val f = f := by rw [Subgroup.coe_one, map_one]; rfl
      rw [← h1]
      exact Submodule.subset_span ⟨1, rfl⟩
    · intro k v hv
      apply Submodule.span_induction (p := fun v _ => ρ k.val v ∈ W) ?_ ?_ ?_ ?_ hv
      · rintro v ⟨l, rfl⟩
        have he : ρ k.val (ρ l.val f) = ρ (k * l).val f := by
          rw [Subgroup.coe_mul, map_mul]; rfl
        rw [he]
        exact Submodule.subset_span ⟨k * l, rfl⟩
      · simpa using W.zero_mem
      · intro x y hx hy hxe hye
        simpa only [map_add] using W.add_mem hxe hye
      · intro c x hx hxe
        simpa only [map_smul] using W.smul_mem c hxe

open DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility (finitePart_normal)
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming compact_normalized_finite_core → compact_normalized_finite_core
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.RawFiniteCompact renaming smooth_translate → smooth_translate

private theorem raw_finite_translate_kfinite
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Functions F ζ hζ) (hf : Smooth F ζ hζ f) (hfin : KFinite F ζ hζ K f)
    (a : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    KFinite F ζ hζ K (rightAction F ζ hζ a.val f) := by
  let : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let := finitePart_normal F ζ hζ
  obtain ⟨J, hJ⟩ := hf.2.2
  obtain ⟨U, hUJ, hU⟩ := compact_normalized_finite_core F ζ hζ
    (KPLiteralChamber.literalIwasawa F ζ hζ K hK) J
  apply (kfinite_iff_finite_orbit (rightAction F ζ hζ) K _).mpr
  apply finite_translate_orbit (rightAction F ζ hζ)
    (KPGlobalTorusFunctionData.finitePart F ζ hζ) K hK.1 U.toOpenSubgroup
  · intro k j
    exact hU k ⟨j.val.val, Subgroup.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
  · intro j
    ext g
    exact hJ g j.val.val (hUJ (Subgroup.mem_map.mpr ⟨j.val, j.property, rfl⟩))
  · exact (kfinite_iff_finite_orbit (rightAction F ζ hζ) K f).mp hfin

 def localFiniteTranslate
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  refine ⟨_, Subgroup.mem_map.mpr ⟨KPAdelicCoverRestrictedProduct.localToRestricted
    F ζ hζ (Sum.inr q) a, ?_, rfl⟩⟩
  apply Subgroup.mem_iInf.mpr
  intro w
  simp [KPAdelicCoverRestrictedProduct.localToRestricted,
    RestrictedProduct.coe_mulSingle_apply]

private theorem localFiniteTranslate_val
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    (localFiniteTranslate F ζ hζ q a).val =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a) := rfl

open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming diagonalUnit → diagonalUnit

private theorem chart_continuousOn :
    ContinuousOn (KPGlobalResidualConstruction.archChart F ζ hζ)
      (KPGlobalResidualConstruction.archDomain F) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (fun x : KPGlobalResidualConstruction.archDomain F =>
      KPGlobalResidualConstruction.archChart F ζ hζ x.val) =
      (fun x => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x.val w)))) := by
    funext x
    exact KPLiteralChamber.right_insertion F ζ hζ x.val
  change Continuous (fun x : KPGlobalResidualConstruction.archDomain F =>
    KPGlobalResidualConstruction.archChart F ζ hζ x.val)
  rw [he]
  apply (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
  apply continuous_pi
  intro w
  apply QuotientGroup.continuous_mk.comp
  let x : KPGlobalResidualConstruction.archDomain F → Fin 3 → ℂ := fun p => p.val w
  have hx (i : Fin 3) : Continuous (fun p => x p i) := by
    exact (continuous_apply i).comp ((continuous_apply w).comp continuous_subtype_val)
  have hN : Continuous (fun p => KubotaRankTwo.n ℂ (x p 0)) := by
    rw [Units.continuous_iff]
    constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.n, Matrix.inv_def, Matrix.det_fin_two] <;> fun_prop
  have hL : Continuous (fun p => KPStandardLocalRootLifts.lowerN ℂ (x p 2)) := by
    rw [Units.continuous_iff]
    constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [KPStandardLocalRootLifts.lowerN, Matrix.inv_def, Matrix.det_fin_two] <;> fun_prop
  let u : KPGlobalResidualConstruction.archDomain F → ℂˣ := fun p => Units.mk0 (x p 1) (p.property w)
  have hu : Continuous u := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact hx 1
  have hui : Continuous (fun p => ((u p : ℂ)⁻¹)) :=
    (Units.continuous_val.comp hu).inv₀ (fun p => (u p).ne_zero)
  have hD : Continuous (fun p => KubotaRankTwo.d ℂ (u p) 1) := by
    rw [Units.continuous_iff]
    constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.d, Matrix.inv_def, Matrix.det_fin_two] <;> fun_prop
  convert (hN.mul hD).mul hL using 1
  funext p
  unfold KPLiteralChamber.rightMatrix
  congr 2
  simp [diagonalUnit, x, u, p.property w]

private theorem smooth_clopen_mask
    (h : Functions F ζ hζ) (hh : Smooth F ζ hζ h)
    (m : G F ζ hζ → ℝ) (hm : IsLocallyConstant m) (c : ℝ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hJ : ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J), m (g * j.val) = m g) :
    Smooth F ζ hζ (fun g => if m g = c then h g else 0) := by
  let : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have he (g : G F ζ hζ) :
      (fun x => if m x = c then h x else 0) =ᶠ[nhds g]
        (if m g = c then h else fun _ => 0) := by
    filter_upwards [hm.eventually_eq g] with x hx
    simp only [hx]
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro g
    apply ContinuousAt.congr_of_eventuallyEq _ (he g)
    split_ifs
    · exact hh.1.continuousAt
    · exact continuousAt_const
  · intro g x hx
    let b : KPGlobalResidualConstruction.ArchCoordinates F → G F ζ hζ :=
      fun x => g * KPGlobalResidualConstruction.archChart F ζ hζ x
    have hb : ContinuousOn b (KPGlobalResidualConstruction.archDomain F) :=
      continuousOn_const.mul (chart_continuousOn F ζ hζ)
    have H := hb.continuousWithinAt hx (he (b x))
    have Heq : (fun y => if m (b y) = c then h (b y) else 0) =ᶠ[nhdsWithin x
        (KPGlobalResidualConstruction.archDomain F)]
        (if m (b x) = c then fun y => h (b y) else fun _ => 0) := by
      filter_upwards [H] with y hy
      change (if m (b y) = c then h (b y) else 0) =
        (if m (b x) = c then h else fun _ => 0) (b y) at hy
      by_cases hx' : m (b x) = c <;> simpa [hx'] using hy
    apply ContDiffWithinAt.congr_of_eventuallyEq _ Heq (by split_ifs <;> rfl)
    split_ifs
    · exact hh.2.1 g x hx
    · exact contDiffWithinAt_const
  · obtain ⟨U, hU⟩ := hh.2.2
    let V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
      ⟨J.toOpenSubgroup ⊓ U.toOpenSubgroup,
        J.isCompact.inter_right U.toOpenSubgroup.isClosed⟩
    have hVJ : KPGlobalTorusFunctionData.globalLevel F ζ hζ V ≤
        KPGlobalTorusFunctionData.globalLevel F ζ hζ J := Subgroup.map_mono inf_le_left
    have hVU : KPGlobalTorusFunctionData.globalLevel F ζ hζ V ≤
        KPGlobalTorusFunctionData.globalLevel F ζ hζ U := Subgroup.map_mono inf_le_right
    refine ⟨V, ?_⟩
    intro g j hj
    change (if m (g * j) = c then h (g * j) else 0) =
      (if m g = c then h g else 0)
    rw [hJ g ⟨j, hVJ hj⟩, hU g j (hVU hj)]

private theorem smooth_const_mul (c : ℂ) (h : Functions F ζ hζ)
    (hh : Smooth F ζ hζ h) : Smooth F ζ hζ (fun g => c * h g) := by
  refine ⟨continuous_const.mul hh.1, ?_, ?_⟩
  · intro g
    exact contDiffOn_const.mul (hh.2.1 g)
  · obtain ⟨J, hJ⟩ := hh.2.2
    exact ⟨J, fun g j hj => congrArg (fun x => c * x) (hJ g j hj)⟩

 abbrev logInc
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (a : KPGlobalTorusFunctionData.finitePart F ζ hζ) (g : G F ζ hζ) :=
  KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.logIncrement
    (D := D) g a.val

private theorem logInc_right_level
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (a : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
        logInc F ζ hζ D a (g * j.val) = logInc F ζ hζ D a g := by
  let : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨U, hU⟩ := KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps.exists_iwasawaNorm_right_level D
  let e := (MulAut.conj a⁻¹).toMonoidHom
  let C := U.toOpenSubgroup.comap e (IsTopologicalGroup.continuous_conj a⁻¹)
  let J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨U.toOpenSubgroup ⊓ C, U.isCompact.inter_right C.isClosed⟩
  refine ⟨J, ?_⟩
  intro g j
  obtain ⟨b, hb, he⟩ := j.property
  change b.val = j.val at he
  have hbU : b.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    Subgroup.mem_map.mpr ⟨b, hb.1, rfl⟩
  have hc : (a⁻¹ * b * a).val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U := by
    refine Subgroup.mem_map.mpr ⟨a⁻¹ * b * a, ?_, rfl⟩
    have hbc := hb.2
    change a⁻¹ * b * (a⁻¹)⁻¹ ∈ U.toOpenSubgroup at hbc
    exact (show a⁻¹ * b * a ∈ U.toOpenSubgroup from by simpa only [inv_inv] using hbc)
  have h₁ := hU g ⟨b.val, hbU⟩
  have h₂ := hU (g * a.val) ⟨(a⁻¹ * b * a).val, hc⟩
  have heq : (g * a.val) * (a⁻¹ * b * a).val = (g * j.val) * a.val := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, he]
    group
  rw [heq] at h₂
  unfold logInc KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.logIncrement
  rw [← he, h₁]
  have h₂' : KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D ((g * j.val) * a.val) =
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (g * a.val) := h₂
  rw [he, h₂']

 def correctedValue
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (c : ℝ) (z : ℂ) (g : G F ζ hζ) : ℂ :=
  Complex.exp (-(z * (c : ℂ))) *
    (if logInc F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK) a g = c
      then f.val z (g * a.val) else 0)

private theorem correctedValue_smooth
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (c : ℝ) (z : ℂ) : Smooth F ζ hζ (correctedValue F ζ hζ K hK f a c z) := by
  let D := KPLiteralChamber.literalIwasawa F ζ hζ K hK
  obtain ⟨J, hJ⟩ := logInc_right_level F ζ hζ D a
  apply smooth_const_mul
  apply smooth_clopen_mask F ζ hζ _ _ _ _ c J hJ
  · exact smooth_translate F ζ hζ a (f.val z) (f.property.1 z).1
  · exact KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.logIncrement_finite_global_locallyConstant a

 theorem correctedValue_induced
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (c : ℝ) (z : ℂ) : Induced F ζ hζ z (correctedValue F ζ hζ K hK f a c z) := by
  refine ⟨correctedValue_smooth F ζ hζ K hK f a c z, ?_⟩
  intro r x g
  unfold correctedValue logInc
  rw [KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.logIncrement_borel_mul]
  by_cases hg : KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.logIncrement
      (D := KPLiteralChamber.literalIwasawa F ζ hζ K hK) g a.val = c
  · simp only [hg, ↓reduceIte]
    rw [mul_assoc, (f.property.1 z).2 r x (g * a.val)]
    ring
  · simp [hg]

private theorem correctedValue_multiplier
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (c : ℝ) (z : ℂ) (g : G F ζ hζ) :
    correctedValue F ζ hζ K hK f a c z g =
      Complex.exp (z * (Real.log (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm
        F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK) g : NNReal) : ℝ)) : ℂ)) *
      correctedValue F ζ hζ K hK f a c 0 g := by
  unfold correctedValue
  by_cases hg : logInc F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK) a g = c
  · simp only [hg, ↓reduceIte, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    rw [KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f z (g * a.val)]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    unfold logInc KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.logIncrement at hg
    have h := congrArg (fun x : ℝ => (x : ℂ)) hg
    simp only [Complex.ofReal_sub] at h
    linear_combination z * h
  · simp [hg]

 theorem correctedValue_flat
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (c : ℝ) (z : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K) :
    correctedValue F ζ hζ K hK f a c z (t.val * k.val) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) z *
      correctedValue F ζ hζ K hK f a c 0 (t.val * k.val) := by
  rw [correctedValue_multiplier]
  have hnorm := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ
    (KPLiteralChamber.literalIwasawa F ζ hζ K hK) t 0 k
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 := by
    unfold KPGlobalTorusFunctionData.N
    have ht : KPGlobalTorusFunctionData.rootTuple F ζ hζ 0 = 1 := by
      apply Subtype.ext
      funext v
      change KPStandardLocalRootLifts.N F ζ hζ v (KPAdelicCoverRestrictedProduct.adeleEval F v 0) = 1
      simp [KPAdelicCoverRestrictedProduct.adeleEval]
    rw [ht, map_one, map_one]
  simp only [hN, mul_one] at hnorm
  rw [hnorm]
  rfl

 theorem correctedValue_kfinite
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (c : ℝ) : KFinite F ζ hζ K (correctedValue F ζ hζ K hK f a c 0) := by
  have hf := raw_finite_translate_kfinite F ζ hζ K hK (f.val 0) (f.property.1 0).1 f.property.2.2 a
  have hzero : correctedValue F ζ hζ K hK f a c 0 =
      (fun g => if logInc F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK) a g = c
        then f.val 0 (g * a.val) else 0) := by
    funext g
    simp only [correctedValue, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  rw [hzero]
  apply (kfinite_iff_finite_orbit (rightAction F ζ hζ) K _).mpr
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k : K => fun g =>
    if logInc F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK) a (g * k.val) = c
      then f.val 0 ((g * k.val) * a.val) else 0)))
  apply masked_orbit_finite K (fun g => f.val 0 (g * a.val))
    (logInc F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK) a) c
  · exact (kfinite_iff_finite_orbit (rightAction F ζ hζ) K (fun g => f.val 0 (g * a.val))).mp hf
  · exact KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.logIncrement_compact_right_orbit_finite
      (D := KPLiteralChamber.literalIwasawa F ζ hζ K hK) a

 def correctedFlat
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (a : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (c : ℝ) : Flat F ζ hζ K :=
  ⟨correctedValue F ζ hζ K hK f a c,
    fun z => correctedValue_induced F ζ hζ K hK f a c z,
    fun z t k => correctedValue_flat F ζ hζ K hK f a c z t k,
    correctedValue_kfinite F ζ hζ K hK f a c⟩

theorem finite_translate_exponential_expansion
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → Flat F ζ hζ K),
      ∀ z g, f.val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) =
        ∑ i, Complex.exp (z * (c i : ℂ)) * (v i).val z g := by
  let a' := localFiniteTranslate F ζ hζ q a
  let D := KPLiteralChamber.literalIwasawa F ζ hζ K hK
  have hfinite : (Set.range (logInc F ζ hζ D a')).Finite :=
    KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.logIncrement_finite_range a'
  let B := Set.range (logInc F ζ hζ D a')
  let : Finite B := hfinite.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  let c : Fin n → ℝ := fun i => (e.symm i).val
  have hc : Function.Injective c := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  refine ⟨n, c, (fun i => correctedFlat F ζ hζ K hK f a' (c i)), ?_⟩
  intro z g
  let b : B := ⟨logInc F ζ hζ D a' g, Set.mem_range_self g⟩
  let i : Fin n := e b
  have hi : logInc F ζ hζ D a' g = c i := by
    dsimp [c, i]
    rw [e.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · change f.val z (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) =
      Complex.exp (z * (c i : ℂ)) * correctedValue F ζ hζ K hK f a' (c i) z g
    rw [← localFiniteTranslate_val F ζ hζ q a]
    unfold correctedValue
    rw [show logInc F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK) a' g = c i from hi]
    simp only [↓reduceIte]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · intro j _ hji
    have hj : logInc F ζ hζ D a' g ≠ c j := by
      intro hj
      exact hji (hc (hi.symm.trans hj)).symm
    change Complex.exp (z * (c j : ℂ)) * correctedValue F ζ hζ K hK f a' (c j) z g = 0
    simp only [correctedValue, show logInc F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK) a' g ≠ c j from hj,
      ↓reduceIte, mul_zero]
  · simp

end DedekindZetaZeroFree.KPLiteralTensorEquivariance.FiniteClearedCovariance

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.FlatFiniteSum
section






noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

 theorem smooth_add (f g : Functions F ζ hζ)
    (hf : Smooth F ζ hζ f) (hg : Smooth F ζ hζ g) : Smooth F ζ hζ (f + g) := by
  obtain ⟨U,hU⟩ := hf.2.2
  obtain ⟨V,hV⟩ := hg.2.2
  let W : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup, U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
  refine ⟨hf.1.add hg.1, fun a => (hf.2.1 a).add (hg.2.1 a), W, ?_⟩
  intro a u hu
  have hwu : u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    Subgroup.map_mono inf_le_left hu
  have hwv : u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ V :=
    Subgroup.map_mono inf_le_right hu
  simp only [Pi.add_apply, hU a u hwu, hV a u hwv]

 theorem smooth_smul (c : ℂ) (f : Functions F ζ hζ)
    (hf : Smooth F ζ hζ f) : Smooth F ζ hζ (c • f) := by
  refine ⟨continuous_const.smul hf.1, fun g => contDiffOn_const.smul (hf.2.1 g), ?_⟩
  obtain ⟨U,hU⟩ := hf.2.2
  exact ⟨U, fun g u hu => congrArg (fun z => c • z) (hU g u hu)⟩

 theorem kfinite_add (K : Subgroup (G F ζ hζ)) (f g : Functions F ζ hζ)
    (hf : KFinite F ζ hζ K f) (hg : KFinite F ζ hζ K g) : KFinite F ζ hζ K (f + g) := by
  obtain ⟨U,hU,hf,hUs⟩ := hf
  obtain ⟨V,hV,hg,hVs⟩ := hg
  letI := hU
  letI := hV
  refine ⟨U ⊔ V, inferInstance, Submodule.add_mem_sup hf hg, ?_⟩
  intro k w hw
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
  exact Submodule.add_mem_sup (hUs k u hu) (hVs k v hv)

def add {K : Subgroup (G F ζ hζ)} (f g : Flat F ζ hζ K) : Flat F ζ hζ K :=
  ⟨fun s => f.val s + g.val s, (by
    intro s
    refine ⟨smooth_add F ζ hζ _ _ (f.property.1 s).1 (g.property.1 s).1, ?_⟩
    intro r x a
    simp only [Pi.add_apply, (f.property.1 s).2, (g.property.1 s).2, mul_add]),
    (by
    intro s t k
    change f.val s _ + g.val s _ = _ * (f.val 0 _ + g.val 0 _)
    rw [f.property.2.1 s t k, g.property.2.1 s t k, mul_add]),
    kfinite_add F ζ hζ K _ _ f.property.2.2 g.property.2.2⟩

def smul {K : Subgroup (G F ζ hζ)} (c : ℂ) (f : Flat F ζ hζ K) : Flat F ζ hζ K :=
  ⟨fun s => c • f.val s, (by
    intro s
    refine ⟨smooth_smul F ζ hζ c _ (f.property.1 s).1, ?_⟩
    intro r x a
    simp only [Pi.smul_apply, smul_eq_mul, (f.property.1 s).2]
    ring), (by
    intro s t k
    change c * f.val s _ = _ * (c * f.val 0 _)
    rw [f.property.2.1 s t k]
    ring), (by
    obtain ⟨U,hU,hf,hs⟩ := f.property.2.2
    exact ⟨U,hU,U.smul_mem c hf,hs⟩)⟩

 theorem level_exists : Nonempty (KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) := by
  rw [KPGlobalTorusFunctionData.FiniteLevel,
    KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure F ζ hζ]
  obtain ⟨J, _⟩ := ActualFiniteFactor.productLevels_cofinal F ζ hζ Set.univ Filter.univ_mem
  exact ⟨⟨(ActualFiniteFactor.productLevel F ζ hζ J).subgroup,
    (ActualFiniteFactor.productLevel F ζ hζ J).compact⟩⟩

def zero (K : Subgroup (G F ζ hζ)) : Flat F ζ hζ K :=
  ⟨fun _ => 0, (by
    intro s
    refine ⟨⟨continuous_const, fun _ => contDiffOn_const, ?_⟩, ?_⟩
    · exact ⟨Classical.choice (level_exists F ζ hζ), by intros; rfl⟩
    · intros; simp), (by intros; simp), (by
    refine ⟨⊥, inferInstance, Submodule.zero_mem _, ?_⟩
    intro k v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero])⟩

def sum {K : Subgroup (G F ζ hζ)} {I : Type} (s : Finset I)
    (c : I → ℂ) (f : I → Flat F ζ hζ K) : Flat F ζ hζ K :=
  s.toList.foldr (fun i a => add F ζ hζ (smul F ζ hζ (c i) (f i)) a) (zero F ζ hζ K)

@[simp] theorem sum_val {K : Subgroup (G F ζ hζ)} {I : Type} (s : Finset I)
    (c : I → ℂ) (f : I → Flat F ζ hζ K) (z : ℂ) (g : G F ζ hζ) :
    (sum F ζ hζ s c f).val z g = ∑ i ∈ s, c i * (f i).val z g := by
  unfold sum
  have hl (l : List I) :
      (l.foldr (fun i a => add F ζ hζ (smul F ζ hζ (c i) (f i)) a)
        (zero F ζ hζ K)).val z g = (l.map (fun i => c i * (f i).val z g)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simpa only [List.foldr_cons, List.map_cons, List.sum_cons, add, smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrArg (fun a => c i * (f i).val z g + a) ih
  rw [hl]
  exact Finset.sum_map_toList _ _

theorem translate_lift (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    ∃ (v : Flat F ζ hζ K) (n : ℕ) (b : Fin n → ℝ) (w : Fin n → Flat F ζ hζ K),
      (∀ z g, f.val z (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) =
          ∑ i, Complex.exp (z * (b i : ℂ)) * (w i).val z g) ∧
      (∀ z g, v.val z g = ∑ i, (w i).val z g) ∧
      ∀ g, v.val 0 g = f.val 0 (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) := by
  obtain ⟨n,b,w,he⟩ := KPLiteralTensorEquivariance.FiniteClearedCovariance.finite_translate_exponential_expansion
    F ζ hζ K hK f q a
  refine ⟨sum F ζ hζ Finset.univ (fun _ => 1) w,n,b,w,he,?_,?_⟩
  · intro z g
    simp only [sum_val, one_mul]
  · intro g
    simpa only [sum_val, one_mul, zero_mul, Complex.exp_zero] using (he 0 g).symm

end DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.FlatResidue
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open KPLiteralRaw
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

structure FlatScalarResidue {K : Subgroup (G F ζ hζ)} (f : Flat F ζ hζ K) where
  E : ℂ → Functions F ζ hζ
  meromorphic : ∀ g, MeromorphicOn (fun z => E z g) KPContinuation.spectralDomain
  chamber : ∀ z, (1 / 3 : ℝ) < z.re → ∀ g, E z g = eisenstein F ζ hζ K f z g
  radius : ℝ
  radius_pos : 0 < radius
  numerator : ℂ → Functions F ζ hζ
  analytic : ∀ g, AnalyticOnNhd ℂ (fun z => numerator z g) (Metric.ball 0 radius)
  clears : ∀ g, (fun z => numerator z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => z * E z g)

variable {F ζ hζ}

theorem FlatScalarResidue.value_unique {K : Subgroup (G F ζ hζ)}
    {f : Flat F ζ hζ K} (A B : FlatScalarResidue F ζ hζ f) (g : G F ζ hζ) :
    A.numerator 0 g = B.numerator 0 g := by
  have he : (fun z => A.E z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => B.E z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (A.meromorphic g) (B.meromorphic g)
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_
      (by norm_num [KPContinuation.spectralDomain])
    intro z hz
    change A.E z g = B.E z g
    rw [A.chamber z hz g, B.chamber z hz g]
  have hn : (fun z => A.numerator z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => B.numerator z g) := by
    filter_upwards [A.clears g, B.clears g, he] with z ha hb he
    rw [ha, hb, he]
  have hAc := (A.analytic g 0 (Metric.mem_ball_self A.radius_pos)).continuousAt
  have hBc := (B.analytic g 0 (Metric.mem_ball_self B.radius_pos)).continuousAt
  exact ((hAc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hBc).mp hn).eq_of_nhds

variable (F ζ hζ)

variable {F ζ hζ}

theorem flat_finite_chamber {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    {I : Type*} (s : Finset I) (v : I → Flat F ζ hζ K) (b : I → ℂ → ℂ)
    (a : G F ζ hζ)
    (hexp : ∀ z g, f.val z (g * a) = ∑ i ∈ s, b i z * (v i).val z g)
    (z : ℂ) (hz : (1 / 3 : ℝ) < z.re) (g : G F ζ hζ) :
    eisenstein F ζ hζ K f z (g * a) = ∑ i ∈ s, b i z * eisenstein F ζ hζ K (v i) z g := by
  unfold eisenstein
  simp only [← mul_assoc, hexp]
  rw [Summable.tsum_finsetSum (fun i _ =>
    (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK (v i) z hz g).mul_left (b i z))]
  exact Finset.sum_congr rfl (fun i _ => tsum_mul_left)

theorem flat_finite_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) {f : Flat F ζ hζ K}
    (A : FlatScalarResidue F ζ hζ f) {I : Type*} (s : Finset I)
    (v : I → Flat F ζ hζ K) (B : ∀ i, FlatScalarResidue F ζ hζ (v i))
    (b : I → ℂ → ℂ) (hb : ∀ i ∈ s, AnalyticOnNhd ℂ (b i) KPContinuation.spectralDomain)
    (a : G F ζ hζ)
    (hexp : ∀ z g, f.val z (g * a) = ∑ i ∈ s, b i z * (v i).val z g)
    (g : G F ζ hζ) :
    A.numerator 0 (g * a) = ∑ i ∈ s, b i 0 * (B i).numerator 0 g := by
  have hzero : (0 : ℂ) ∈ KPContinuation.spectralDomain := by norm_num [KPContinuation.spectralDomain]
  have he : (fun z => A.E z (g * a)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ∑ i ∈ s, b i z * (B i).E z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (A.meromorphic _) (MeromorphicOn.fun_sum (fun i hi =>
        (hb i hi).meromorphicOn.mul ((B i).meromorphic g)))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_ hzero
    intro z hz
    change A.E z (g * a) = _
    rw [A.chamber z hz, flat_finite_chamber hK f s v b a hexp z hz]
    exact Finset.sum_congr rfl (fun i _ => congrArg (b i z * ·) ((B i).chamber z hz g).symm)
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i ∈ s,
      (B i).numerator z g = z * (B i).E z g :=
    (Filter.eventually_all_finite s.finite_toSet).mpr (fun i hi => (B i).clears g)
  have hn : (fun z => A.numerator z (g * a)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ∑ i ∈ s, b i z * (B i).numerator z g) := by
    filter_upwards [A.clears _, he, hall] with z ha he hz
    rw [ha, he, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [hz i hi]; ring)
  have hcont : ContinuousAt (fun z => ∑ i ∈ s, b i z * (B i).numerator z g) 0 := by
    apply tendsto_finsetSum
    intro i hi
    exact (hb i hi 0 hzero).continuousAt.mul
      ((B i).analytic g 0 (Metric.mem_ball_self (B i).radius_pos)).continuousAt
  have hAc := (A.analytic (g * a) 0 (Metric.mem_ball_self A.radius_pos)).continuousAt
  exact ((hAc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).mp hn).eq_of_nhds

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

section

noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

structure FlatScalarResidue {K : Subgroup (G F ζ hζ)} (f : Flat F ζ hζ K) where
  E : ℂ → Functions F ζ hζ
  meromorphic : ∀ g, MeromorphicOn (fun z => E z g) KPContinuation.spectralDomain
  chamber : ∀ z, (1 / 3 : ℝ) < z.re → ∀ g, E z g = eisenstein F ζ hζ K f z g
  radius : ℝ
  radius_pos : 0 < radius
  numerator : ℂ → Functions F ζ hζ
  analytic : ∀ g, AnalyticOnNhd ℂ (fun z => numerator z g) (Metric.ball 0 radius)
  clears : ∀ g, (fun z => numerator z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => z * E z g)

variable {F ζ hζ}

variable (F ζ hζ)
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.FiniteWordNumerator renaming finite_word_numerator → finite_word_numerator

theorem flatScalarResidue_exists (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    Nonempty (FlatScalarResidue F ζ hζ f) := by
  obtain ⟨Q,S,T,r,hQ,hQ0,hS,hch,hr,hb,hne,hTa,hTe⟩ :=
    finite_word_numerator F ζ hζ C R P H K hK f
  obtain ⟨E,hE,hEc⟩ := EisensteinSmoothGerms.ScalarSource.literal_scalar_continuation F ζ hζ C R P H K hK f
  have he (g) : (fun z => S z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => Q z * E z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (hS g) (hQ.meromorphicOn.mul (hE g).meromorphicOn)
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_
      (by norm_num [KPContinuation.spectralDomain])
    intro z hz
    change S z g = Q z * E z g
    rw [hch z hz g, hEc z hz g]
  refine ⟨{
    E := E
    meromorphic := fun g => (hE g).meromorphicOn
    chamber := hEc
    radius := r
    radius_pos := hr
    numerator := fun z g => T z g / Q z
    analytic := fun g => (hTa g).div (hQ.mono hb) hne
    clears := ?_ }⟩
  intro g
  filter_upwards [he g, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
    self_mem_nhdsWithin] with z hz hzr hzne
  rw [hTe z hzr hzne g, hz]
  calc
    z * (Q z * E z g) / Q z = (z * E z g) * Q z / Q z := by ring
    _ = _ := mul_div_cancel_right₀ _ (hne z hzr)

variable {F ζ hζ}

theorem flat_finite_chamber {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    {I : Type*} (s : Finset I) (v : I → Flat F ζ hζ K) (b : I → ℂ → ℂ)
    (a : G F ζ hζ)
    (hexp : ∀ z g, f.val z (g * a) = ∑ i ∈ s, b i z * (v i).val z g)
    (z : ℂ) (hz : (1 / 3 : ℝ) < z.re) (g : G F ζ hζ) :
    eisenstein F ζ hζ K f z (g * a) = ∑ i ∈ s, b i z * eisenstein F ζ hζ K (v i) z g := by
  unfold eisenstein
  simp only [← mul_assoc, hexp]
  rw [Summable.tsum_finsetSum (fun i _ =>
    (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK (v i) z hz g).mul_left (b i z))]
  exact Finset.sum_congr rfl (fun i _ => tsum_mul_left)

theorem flat_finite_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) {f : Flat F ζ hζ K}
    (A : FlatScalarResidue F ζ hζ f) {I : Type*} (s : Finset I)
    (v : I → Flat F ζ hζ K) (B : ∀ i, FlatScalarResidue F ζ hζ (v i))
    (b : I → ℂ → ℂ) (hb : ∀ i ∈ s, AnalyticOnNhd ℂ (b i) KPContinuation.spectralDomain)
    (a : G F ζ hζ)
    (hexp : ∀ z g, f.val z (g * a) = ∑ i ∈ s, b i z * (v i).val z g)
    (g : G F ζ hζ) :
    A.numerator 0 (g * a) = ∑ i ∈ s, b i 0 * (B i).numerator 0 g := by
  have hzero : (0 : ℂ) ∈ KPContinuation.spectralDomain := by norm_num [KPContinuation.spectralDomain]
  have he : (fun z => A.E z (g * a)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ∑ i ∈ s, b i z * (B i).E z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (A.meromorphic _) (MeromorphicOn.fun_sum (fun i hi =>
        (hb i hi).meromorphicOn.mul ((B i).meromorphic g)))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_ hzero
    intro z hz
    change A.E z (g * a) = _
    rw [A.chamber z hz, flat_finite_chamber hK f s v b a hexp z hz]
    exact Finset.sum_congr rfl (fun i _ => congrArg (b i z * ·) ((B i).chamber z hz g).symm)
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i ∈ s,
      (B i).numerator z g = z * (B i).E z g :=
    (Filter.eventually_all_finite s.finite_toSet).mpr (fun i hi => (B i).clears g)
  have hn : (fun z => A.numerator z (g * a)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ∑ i ∈ s, b i z * (B i).numerator z g) := by
    filter_upwards [A.clears _, he, hall] with z ha he hz
    rw [ha, he, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [hz i hi]; ring)
  have hcont : ContinuousAt (fun z => ∑ i ∈ s, b i z * (B i).numerator z g) 0 := by
    apply tendsto_finsetSum
    intro i hi
    exact (hb i hi 0 hzero).continuousAt.mul
      ((B i).analytic g 0 (Metric.mem_ball_self (B i).radius_pos)).continuousAt
  have hAc := (A.analytic (g * a) 0 (Metric.mem_ball_self A.radius_pos)).continuousAt
  exact ((hAc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).mp hn).eq_of_nhds

theorem FlatScalarResidue.value_unique {K : Subgroup (G F ζ hζ)}
    {f : Flat F ζ hζ K} (A B : FlatScalarResidue F ζ hζ f) (g : G F ζ hζ) :
    A.numerator 0 g = B.numerator 0 g := by
  have he : (fun z => A.E z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => B.E z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (A.meromorphic g) (B.meromorphic g)
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_
      (by norm_num [KPContinuation.spectralDomain])
    intro z hz
    change A.E z g = B.E z g
    rw [A.chamber z hz g, B.chamber z hz g]
  have hn : (fun z => A.numerator z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => B.numerator z g) := by
    filter_upwards [A.clears g, B.clears g, he] with z ha hb he
    rw [ha, hb, he]
  have hAc := (A.analytic g 0 (Metric.mem_ball_self A.radius_pos)).continuousAt
  have hBc := (B.analytic g 0 (Metric.mem_ball_self B.radius_pos)).continuousAt
  exact ((hAc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hBc).mp hn).eq_of_nhds

end DedekindZetaZeroFree.RootDerivatives

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.SpanAutomorphy
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem finite_level_exists :
    Nonempty (KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) := by
  rw [KPGlobalTorusFunctionData.FiniteLevel,
    KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure F ζ hζ]
  obtain ⟨J, _⟩ := ActualFiniteFactor.productLevels_cofinal F ζ hζ Set.univ Filter.univ_mem
  exact ⟨⟨(ActualFiniteFactor.productLevel F ζ hζ J).subgroup,
    (ActualFiniteFactor.productLevel F ζ hζ J).compact⟩⟩

 theorem smooth_zero (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    Smooth F ζ hζ (0 : Functions F ζ hζ) := by
  refine ⟨continuous_const, ?_, U, ?_⟩
  · intro g
    exact contDiffOn_const
  · intro g u hu
    rfl

 theorem smooth_add (v w : Functions F ζ hζ)
    (hv : Smooth F ζ hζ v) (hw : Smooth F ζ hζ w) :
    Smooth F ζ hζ (v + w) := by
  obtain ⟨hvc, hvd, U, hU⟩ := hv
  obtain ⟨hwc, hwd, V, hV⟩ := hw
  let W : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup,
      U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
  refine ⟨hvc.add hwc, fun g => (hvd g).add (hwd g), W, ?_⟩
  intro g u hu
  obtain ⟨a, ha, rfl⟩ := hu
  have haU : (a : G F ζ hζ) ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    ⟨a, ha.1, rfl⟩
  have haV : (a : G F ζ hζ) ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ V :=
    ⟨a, ha.2, rfl⟩
  exact congrArg₂ (· + ·) (hU g a haU) (hV g a haV)

 theorem smooth_smul (c : ℂ) (v : Functions F ζ hζ)
    (hv : Smooth F ζ hζ v) : Smooth F ζ hζ (c • v) := by
  obtain ⟨hvc, hvd, U, hU⟩ := hv
  refine ⟨continuous_const.mul hvc, ?_, U, ?_⟩
  · intro g
    exact contDiffOn_const.mul (hvd g)
  · intro g u hu
    change c * v (g * u) = c * v g
    rw [hU g u hu]

end DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.FlatProjection
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter MeasureTheory
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open KPLiteralRaw
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem flat_sum_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) {I : Type} (s : Finset I)
    (c : I → ℂ) (f : I → Flat F ζ hζ K)
    (A : FlatScalarResidue F ζ hζ (FlatFiniteSum.sum F ζ hζ s c f))
    (B : ∀ i, FlatScalarResidue F ζ hζ (f i)) (g : G F ζ hζ) :
    A.numerator 0 g = ∑ i ∈ s, c i * (B i).numerator 0 g := by
  simpa only [mul_one] using flat_finite_residue hK A s f B (fun i _ => c i)
    (fun _ _ => analyticOnNhd_const) 1
    (fun z g => by simpa using FlatFiniteSum.sum_val F ζ hζ s c f z g) g

open MomentSources
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def realizationScalarResidue {R : PrincipalMellin.ActualRecipe S η}
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (v : R.A.UnitQuotient) :
    FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 (Q.flat v) where
  E := fun z => T.E v z
  meromorphic := T.meromorphic v
  chamber := T.chamber v
  radius := T.radius
  radius_pos := T.radius_pos
  numerator := T.cleared v
  analytic := T.analytic v
  clears := by
    intro g
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos),
      self_mem_nhdsWithin] with z hz hn
    exact congrFun (T.clears v z hz hn) g

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

section

noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem flatScalarResidue_nonempty (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    Nonempty (FlatScalarResidue F ζ hζ f) := by
  letI : T2Space (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨C, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨Haar, _, _, P, ⟨H⟩⟩ := kp_ms_fixed_haar_disintegration F ζ hζ
    (Measure.haar : Measure (G F ζ hζ)) inferInstance
  exact flatScalarResidue_exists F ζ hζ C Haar P H K hK f

variable {F ζ hζ}

theorem flat_sum_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) {I : Type} (s : Finset I)
    (c : I → ℂ) (f : I → Flat F ζ hζ K)
    (A : FlatScalarResidue F ζ hζ (FiniteWhittakerProjectors.FlatFiniteSum.sum F ζ hζ s c f))
    (B : ∀ i, FlatScalarResidue F ζ hζ (f i)) (g : G F ζ hζ) :
    A.numerator 0 g = ∑ i ∈ s, c i * (B i).numerator 0 g := by
  simpa only [mul_one] using flat_finite_residue hK A s f B (fun i _ => c i)
    (fun _ _ => analyticOnNhd_const) 1
    (fun z g => by simpa using FiniteWhittakerProjectors.FlatFiniteSum.sum_val F ζ hζ s c f z g) g

theorem flat_translate_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) {f : Flat F ζ hζ K}
    (A : FlatScalarResidue F ζ hζ f) (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    ∃ (v : Flat F ζ hζ K) (B : FlatScalarResidue F ζ hζ v),
      (∀ g, v.val 0 g = f.val 0 (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a))) ∧
      ∀ g, B.numerator 0 g = A.numerator 0
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) := by
  obtain ⟨v,n,b,w,hexp,hv,hv0⟩ := FiniteWhittakerProjectors.FlatFiniteSum.translate_lift F ζ hζ K hK f q a
  let B := Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK v)
  let C := fun i => Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK (w i))
  refine ⟨v,B,hv0,?_⟩
  intro g
  have hA := flat_finite_residue hK A Finset.univ w C
    (fun i z => Complex.exp (z * (b i : ℂ)))
    (fun i _ => (analyticOnNhd_id.mul analyticOnNhd_const).cexp)
    _ hexp g
  have hB := flat_finite_residue hK B Finset.univ w C (fun _ _ => 1)
    (fun _ _ => analyticOnNhd_const) 1 (fun z g => by
      simpa only [mul_one, one_mul] using hv z g) g
  simp only [mul_one, zero_mul, Complex.exp_zero, one_mul] at hA hB
  exact hB.trans hA.symm

theorem flat_local_sum_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) {f : Flat F ζ hζ K}
    (A : FlatScalarResidue F ζ hζ f) (q : KPFinitePlace F)
    {I : Type} (s : Finset I) (c : I → ℂ)
    (a : I → KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    ∃ (v : Flat F ζ hζ K) (B : FlatScalarResidue F ζ hζ v),
      (∀ g, v.val 0 g = ∑ i ∈ s, c i * f.val 0
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) (a i)))) ∧
      ∀ g, B.numerator 0 g = ∑ i ∈ s, c i * A.numerator 0
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) (a i))) := by
  have he := fun i => flat_translate_residue hK A q (a i)
  choose v B hv hB using he
  let w := FiniteWhittakerProjectors.FlatFiniteSum.sum F ζ hζ s c v
  let C := Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK w)
  refine ⟨w,C,?_,?_⟩
  · intro g
    simp only [w, FiniteWhittakerProjectors.FlatFiniteSum.sum_val, hv]
  · intro g
    rw [flat_sum_residue hK s c v C B]
    exact Finset.sum_congr rfl (fun i _ => congrArg (c i * ·) (hB i g))

open MomentSources
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def realizationScalarResidue {R : PrincipalMellin.ActualRecipe S η}
    {Q : AdmissibleFlatSources R} (T : Realization R Q) (v : R.A.UnitQuotient) :
    FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 (Q.flat v) where
  E := fun z => T.E v z
  meromorphic := T.meromorphic v
  chamber := T.chamber v
  radius := T.radius
  radius_pos := T.radius_pos
  numerator := T.cleared v
  analytic := T.analytic v
  clears := by
    intro g
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos),
      self_mem_nhdsWithin] with z hz hn
    exact congrFun (T.clears v z hz hn) g

end DedekindZetaZeroFree.RootDerivatives

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.CanonicalFlat
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming kfinite_fullCompact → kfinite_fullCompact
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts renaming cutFlat → cutFlat
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts renaming cut → cut
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy → discrepancy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy_range_finite → discrepancy_range_finite
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy_borel → discrepancy_borel
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_smul → smooth_smul
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem smooth_finset {I : Type*} (s : Finset I) (u : I → Functions F ζ hζ)
    (hu : ∀ i ∈ s, Smooth F ζ hζ (u i)) : Smooth F ζ hζ (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ((FlatFiniteSum.zero F ζ hζ ⊥).property.1 0).1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact smooth_add F ζ hζ _ _ (hu i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

theorem canonical_flat_lift {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ v : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K,
      ∀ z g, v.val z g = Complex.exp (z * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) * f.val 0 g := by
  let v := fun z g => Complex.exp (z * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) * f.val 0 g
  let C := (discrepancy_range_finite F ζ hζ K hK).toFinset
  have hv (z : ℂ) (g : G F ζ hζ) :
      v z g = ∑ a ∈ C, Complex.exp (-z * (a : ℂ)) * (cutFlat F ζ hζ K hK a f).val z g := by
    have hm : discrepancy F ζ hζ K hK g ∈ C := by
      exact Set.Finite.mem_toFinset (discrepancy_range_finite F ζ hζ K hK) |>.mpr (Set.mem_range_self g)
    rw [Finset.sum_eq_single (discrepancy F ζ hζ K hK g)]
    · change _ = _ * (if _ = _ then _ else _)
      rw [if_pos rfl, KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f,
        ← mul_assoc, ← Complex.exp_add]
      unfold v discrepancy KPContFlatSourceRecipe.alpha KPContFlatFullProductIwasawa.alpha
      push_cast
      congr 2
      ring
    · intro a ha hne
      change _ * (if discrepancy F ζ hζ K hK g = a then _ else 0) = 0
      simp [Ne.symm hne]
    · exact fun h => (h hm).elim
  have hs (z : ℂ) : Smooth F ζ hζ (v z) := by
    have he : v z = ∑ a ∈ C, Complex.exp (-z * (a : ℂ)) • (cutFlat F ζ hζ K hK a f).val z := by
      funext g
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hv z g
    rw [he]
    exact smooth_finset F ζ hζ C _ (fun a ha =>
      smooth_smul F ζ hζ _ _ ((cutFlat F ζ hζ K hK a f).property.1 z).1)
  have hv0 : v 0 = f.val 0 := by ext g; simp [v]
  refine ⟨⟨v, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro z
    refine ⟨hs z, ?_⟩
    intro r x g
    change Complex.exp _ * f.val 0 _ = _
    dsimp only [KPContFlatSourceRecipe.alpha]
    rw [KPContFlatFullProductIwasawa.alpha_borel_mul, (f.property.1 0).2]
    dsimp only [v]
    unfold KPGlobalExceptionalParameter.realLogPower
    push_cast
    simp only [add_mul, mul_add, Complex.exp_add, add_zero]
    ring
  · intro z t k
    have hn := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ) t 0 k
    have hN : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPAdeles F) = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    rw [hN, mul_one] at hn
    change Complex.exp _ * f.val 0 _ = _ * (Complex.exp _ * f.val 0 _)
    simp only [zero_mul, Complex.exp_zero, one_mul]
    unfold KPContFlatSourceRecipe.alpha KPContFlatFullProductIwasawa.alpha
    rw [hn]
    rfl
  · rw [hv0]
    exact kfinite_fullCompact F ζ hζ K hK _ (f.property.1 0).1 f.property.2.2

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

section

noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming kfinite_fullCompact → kfinite_fullCompact
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts renaming cutFlat → cutFlat
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts renaming cut → cut
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy → discrepancy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy_range_finite → discrepancy_range_finite
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy_borel → discrepancy_borel
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_smul → smooth_smul
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem smooth_finset {I : Type*} (s : Finset I) (u : I → Functions F ζ hζ)
    (hu : ∀ i ∈ s, Smooth F ζ hζ (u i)) : Smooth F ζ hζ (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ((FiniteWhittakerProjectors.FlatFiniteSum.zero F ζ hζ ⊥).property.1 0).1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact smooth_add F ζ hζ _ _ (hu i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

theorem canonical_flat_lift {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ v : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K,
      ∀ z g, v.val z g = Complex.exp (z * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) * f.val 0 g := by
  let v := fun z g => Complex.exp (z * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) * f.val 0 g
  let C := (discrepancy_range_finite F ζ hζ K hK).toFinset
  have hv (z : ℂ) (g : G F ζ hζ) :
      v z g = ∑ a ∈ C, Complex.exp (-z * (a : ℂ)) * (cutFlat F ζ hζ K hK a f).val z g := by
    have hm : discrepancy F ζ hζ K hK g ∈ C := by
      exact Set.Finite.mem_toFinset (discrepancy_range_finite F ζ hζ K hK) |>.mpr (Set.mem_range_self g)
    rw [Finset.sum_eq_single (discrepancy F ζ hζ K hK g)]
    · change _ = _ * (if _ = _ then _ else _)
      rw [if_pos rfl, KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f,
        ← mul_assoc, ← Complex.exp_add]
      unfold v discrepancy KPContFlatSourceRecipe.alpha KPContFlatFullProductIwasawa.alpha
      push_cast
      congr 2
      ring
    · intro a ha hne
      change _ * (if discrepancy F ζ hζ K hK g = a then _ else 0) = 0
      simp [Ne.symm hne]
    · exact fun h => (h hm).elim
  have hs (z : ℂ) : Smooth F ζ hζ (v z) := by
    have he : v z = ∑ a ∈ C, Complex.exp (-z * (a : ℂ)) • (cutFlat F ζ hζ K hK a f).val z := by
      funext g
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hv z g
    rw [he]
    exact smooth_finset F ζ hζ C _ (fun a ha =>
      smooth_smul F ζ hζ _ _ ((cutFlat F ζ hζ K hK a f).property.1 z).1)
  have hv0 : v 0 = f.val 0 := by ext g; simp [v]
  refine ⟨⟨v, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro z
    refine ⟨hs z, ?_⟩
    intro r x g
    change Complex.exp _ * f.val 0 _ = _
    dsimp only [KPContFlatSourceRecipe.alpha]
    rw [KPContFlatFullProductIwasawa.alpha_borel_mul, (f.property.1 0).2]
    dsimp only [v]
    unfold KPGlobalExceptionalParameter.realLogPower
    push_cast
    simp only [add_mul, mul_add, Complex.exp_add, add_zero]
    ring
  · intro z t k
    have hn := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ) t 0 k
    have hN : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPAdeles F) = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    rw [hN, mul_one] at hn
    change Complex.exp _ * f.val 0 _ = _ * (Complex.exp _ * f.val 0 _)
    simp only [zero_mul, Complex.exp_zero, one_mul]
    unfold KPContFlatSourceRecipe.alpha KPContFlatFullProductIwasawa.alpha
    rw [hn]
    rfl
  · rw [hv0]
    exact kfinite_fullCompact F ζ hζ K hK _ (f.property.1 0).1 f.property.2.2

theorem canonical_flat_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (A : FlatScalarResidue F ζ hζ f) :
    ∃ (v : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K)
      (B : FlatScalarResidue F ζ hζ v),
      (∀ z g, v.val z g = Complex.exp (z * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) * f.val 0 g) ∧
      ∀ g, B.numerator 0 g = A.numerator 0 g := by
  obtain ⟨v,hv⟩ := canonical_flat_lift F ζ hζ hK f
  let B := Classical.choice (flatScalarResidue_nonempty F ζ hζ _
    (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F ζ hζ) v)
  let C := (discrepancy_range_finite F ζ hζ K hK).toFinset
  have hh (a : ℝ) := canonical_flat_lift F ζ hζ hK (cutFlat F ζ hζ K hK a f)
  choose w hw using hh
  let W := fun a => Classical.choice (flatScalarResidue_nonempty F ζ hζ _
    (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F ζ hζ) (w a))
  refine ⟨v,B,hv,?_⟩
  intro g
  have hf (z : ℂ) (g : G F ζ hζ) :
      f.val z g = ∑ a ∈ C, Complex.exp (z * (a : ℂ)) * (w a).val z g := by
    have hm : discrepancy F ζ hζ K hK g ∈ C := by
      exact Set.Finite.mem_toFinset (discrepancy_range_finite F ζ hζ K hK) |>.mpr (Set.mem_range_self g)
    rw [Finset.sum_eq_single (discrepancy F ζ hζ K hK g)]
    · rw [hw]
      change _ = Complex.exp _ * (Complex.exp _ * (if _ = _ then f.val 0 g else 0))
      rw [if_pos rfl, ← mul_assoc, ← Complex.exp_add,
        KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f]
      congr 2
      unfold discrepancy KPContFlatSourceRecipe.alpha
      push_cast
      ring
    · intro a ha hne
      rw [hw]
      change _ * (_ * (if discrepancy F ζ hζ K hK g = a then _ else 0)) = 0
      simp [Ne.symm hne]
    · exact fun h => (h hm).elim
  have hvg (z : ℂ) (g : G F ζ hζ) : v.val z g = ∑ a ∈ C, (w a).val z g := by
    rw [hv]
    have hm : discrepancy F ζ hζ K hK g ∈ C := by
      exact Set.Finite.mem_toFinset (discrepancy_range_finite F ζ hζ K hK) |>.mpr (Set.mem_range_self g)
    simp_rw [hw]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (discrepancy F ζ hζ K hK g)]
    · change f.val 0 g = if discrepancy F ζ hζ K hK g = discrepancy F ζ hζ K hK g then f.val 0 g else 0
      rw [if_pos rfl]
    · intro a ha hne
      change (if discrepancy F ζ hζ K hK g = a then _ else 0) = 0
      simp [Ne.symm hne]
    · exact fun h => (h hm).elim
  have he : (fun z => A.E z g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ∑ a ∈ C, Complex.exp (z * (a : ℂ)) * (W a).E z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (A.meromorphic g) (MeromorphicOn.fun_sum (fun a ha =>
        ((analyticOnNhd_id.mul analyticOnNhd_const).cexp).meromorphicOn.mul ((W a).meromorphic g)))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_
      (by norm_num [KPContinuation.spectralDomain])
    intro z hz
    change A.E z g = _
    rw [A.chamber z hz]
    unfold eisenstein
    simp_rw [hf]
    rw [Summable.tsum_finsetSum (fun a _ =>
      (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ _
        (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F ζ hζ) (w a) z hz g).mul_left _)]
    apply Finset.sum_congr rfl
    intro a ha
    rw [tsum_mul_left]
    change Complex.exp (z * (a : ℂ)) * eisenstein F ζ hζ _ (w a) z g =
      Complex.exp (z * (a : ℂ)) * (W a).E z g
    rw [(W a).chamber z hz]
    rfl
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ a ∈ C,
      (W a).numerator z g = z * (W a).E z g :=
    (Filter.eventually_all_finite C.finite_toSet).mpr (fun a ha => (W a).clears g)
  have hn : (fun z => A.numerator z g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ∑ a ∈ C, Complex.exp (z * (a : ℂ)) * (W a).numerator z g) := by
    filter_upwards [A.clears g, he, hall] with z ha he hz
    rw [ha, he, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a ha => by rw [hz a ha]; ring)
  have hc : ContinuousAt (fun z => ∑ a ∈ C,
      Complex.exp (z * (a : ℂ)) * (W a).numerator z g) 0 := by
    apply tendsto_finsetSum
    intro a ha
    exact ((continuousAt_id.mul continuousAt_const).cexp).mul
      ((W a).analytic g 0 (Metric.mem_ball_self (W a).radius_pos)).continuousAt
  have ha := (A.analytic g 0 (Metric.mem_ball_self A.radius_pos)).continuousAt
  have hA := ((ha.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc).mp hn).eq_of_nhds
  have hB := flat_finite_residue
    (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F ζ hζ) B C w W
    (fun _ _ => 1) (fun _ _ => analyticOnNhd_const) 1
    (fun z g => by simpa using hvg z g) g
  simp only [mul_one, zero_mul, Complex.exp_zero, one_mul] at hA hB
  exact hB.trans hA.symm
end DedekindZetaZeroFree.RootDerivatives

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FlatSectionNondegeneracy
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

 theorem FlatScalarResidue.zero_of_zero_section {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) {f : Flat F ζ hζ K}
    (A : _root_.DedekindZetaZeroFree.RootDerivatives.FlatScalarResidue F ζ hζ f) (hf : f.val 0 = 0) : A.numerator 0 = 0 := by
  have hz (s : ℂ) (g : G F ζ hζ) : f.val s g = 0 := by
    rw [KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK f,
      hf]
    simp
  let B : FlatScalarResidue F ζ hζ f := {
    E := fun _ => 0
    meromorphic := fun _ s _ => MeromorphicAt.const 0 s
    chamber := by
      intro s hs g
      simp [eisenstein, hz]
    radius := 1
    radius_pos := by norm_num
    numerator := fun _ => 0
    analytic := fun _ => analyticOnNhd_const
    clears := fun _ => Filter.Eventually.of_forall (fun _ => by simp) }
  funext g
  exact A.value_unique B g

 theorem FlatScalarResidue.zero_section_ne_zero {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) {f : Flat F ζ hζ K}
    (A : _root_.DedekindZetaZeroFree.RootDerivatives.FlatScalarResidue F ζ hζ f) (hA : A.numerator 0 ≠ 0) : f.val 0 ≠ 0 :=
  fun hf => hA (A.zero_of_zero_section hK hf)

 theorem flat_nontrivial_of_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) {f : Flat F ζ hζ K}
    (A : _root_.DedekindZetaZeroFree.RootDerivatives.FlatScalarResidue F ζ hζ f) (hA : A.numerator 0 ≠ 0) :
    Nontrivial (Flat F ζ hζ K) := by
  refine ⟨⟨f, _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum.zero F ζ hζ K, ?_⟩⟩
  intro h
  apply A.zero_section_ne_zero hK hA
  rw [h]
  rfl

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.ChamberIntegrability
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory NumberField
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.Chamber
open KPLiteralRaw KPLiteralChamber
open KPGlobalResidualKernel.RawStageL2.Outgoing
open _root_.DedekindZetaZeroFree.KPLiteralChamberWeight renaming standard_measurable → standard_measurable
open _root_.DedekindZetaZeroFree.KPLiteralChamberWeight renaming standard_integrable → standard_integrable

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem upper_integrable_probability (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : G F ζ hζ) :
    Integrable (fun q : KPAdditiveQuotient F => eisenstein F ζ hζ K f s
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g))
      (KPWildKernelUpperBound.quotientHaar F) := by
  letI := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  let dq := KPWildKernelUpperBound.quotientHaar F
  let h : KPAdeles F → ℂ := fun x => f.val s
    (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)
  have hp := (BruhatIntegral.integral_period_of_integrable F
    (KPAdditiveHaar.adelicMeasure F) dq
    (KPContinuation.ChamberOutgoingSource.actual_quotientHaar_compatible F) h
    (standard_measurable F ζ hζ K f s g)
    (standard_integrable F ζ hζ K hK f s hs g)).1
  have hsum (q : KPAdditiveQuotient F) :
      KPGlobalEisensteinData.EisensteinSummable
        (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
          ActualBruhat.rational F ζ hζ (Quotient.out c))
        (f.val s) (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) := by
    obtain ⟨b, hb, hbound⟩ := chamber_scalar_compact_majorants F ζ hζ K hK f {s}
      isCompact_singleton (by rintro z rfl; exact hs)
      {KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g} isCompact_singleton
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hb
    intro c
    simpa only [KPLiteralExceptionalResidue.rationalLift_eq_constructed] using hbound c s rfl _ rfl
  have hformula (q : KPAdditiveQuotient F) :
      eisenstein F ζ hζ K f s (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) =
        f.val s g + KPChamberAdditivePeriodization.complexPeriod F h q := by
    have he : eisenstein F ζ hζ K f s
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) =
        KPGlobalEisensteinData.eisenstein
          (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
            ActualBruhat.rational F ζ hζ (Quotient.out c)) (f.val s)
          (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) (hsum q) := by
      unfold eisenstein KPGlobalEisensteinData.eisenstein
      apply tsum_congr
      intro c
      rw [KPLiteralExceptionalResidue.rationalLift_eq_constructed]
    rw [he, KPChamberBruhatTwoCells.eisenstein_two_cells F
      (ActualBruhat.rational F ζ hζ) (f.val s)
      (KPLiteralExceptionalResidue.literal_scalar_rational_borel_invariant F ζ hζ K f s)]
    rw [KPLiteralExceptionalResidue.val_N_invariant]
    congr 1
    apply tsum_congr
    intro t
    have ht := KPChamberBruhatTwoCells.open_cell_translate F (ActualBruhat.rational F ζ hζ)
      (KPGlobalTorusFunctionData.Nhom F ζ hζ) (ActualBruhat.compatible_unipotent F ζ hζ)
      (f.val s) t (Quotient.out q) g
    dsimp only [KPGlobalTorusFunctionData.Nhom, MonoidHom.coe_mk, OneHom.coe_mk] at ht
    simp only [toAdd_ofAdd] at ht
    rw [← mul_assoc, ht]
    have hw := ActualBruhat.section_signed_weyl F ζ hζ s
      (literalSource F ζ hζ K f s)
      (KPGlobalTorusFunctionData.N F ζ hζ
        (algebraMap F (KPAdeles F) t + Quotient.out q) * g)
    simpa only [h, literalSource, KPRationalAdelicSplitting.pglW, mul_assoc] using hw
  exact ((integrable_const (f.val s g)).add hp).congr
    (Filter.Eventually.of_forall fun q => (hformula q).symm)

theorem upper_integrable (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : G F ζ hζ) :
    Integrable (fun q : KPAdditiveQuotient F => eisenstein F ζ hζ K f s
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)) μ := by
  letI := hμ
  letI : CompactSpace (KPAdditiveQuotient F) :=
    (additiveAdeleQuotient_compactHausdorff F).1
  let dq := KPWildKernelUpperBound.quotientHaar F
  rw [Measure.isAddInvariant_eq_smul_of_compactSpace μ dq]
  exact (upper_integrable_probability F ζ hζ K hK f s hs g).smul_measure
    ENNReal.coe_ne_top

end DedekindZetaZeroFree.CompactPeriodAnalyticity.Chamber

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.SelectedCompactGerm
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

def clearedIntegrand (T : Realization R Q) (v : R.A.UnitQuotient) (s : ℂ)
    (g : Group R) : C(KPAdditiveQuotient F, ℂ) :=
  if hs : s ∈ Metric.ball (0 : ℂ) T.radius then
    ⟨fun q => T.cleared v s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g),
      CompactPeriod.cleared_integrand_continuous T v s hs g⟩
  else 0

theorem clearedIntegrand_apply (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (g : Group R)
    (q : KPAdditiveQuotient F) :
    clearedIntegrand T v s g q = T.cleared v s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) := by
  simp only [clearedIntegrand, dif_pos hs, ContinuousMap.coe_mk]

theorem clearedIntegrand_holomorphic (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) :
    DifferentiableOn ℂ (fun s => clearedIntegrand T v s g)
      (Metric.ball (0 : ℂ) T.radius) := by
  have hc : ContinuousOn (fun p : ℂ × KPAdditiveQuotient F =>
      clearedIntegrand T v p.1 g p.2) (Metric.ball (0 : ℂ) T.radius ×ˢ Set.univ) := by
    apply continuousOn_iff_continuous_restrict.mpr
    let a : (Metric.ball (0 : ℂ) T.radius ×ˢ (Set.univ : Set (KPAdditiveQuotient F))) →
        Metric.ball (0 : ℂ) T.radius × KPAdditiveQuotient F :=
      fun p => (⟨p.val.1, p.property.1⟩, p.val.2)
    have ha : Continuous a :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    apply ((CompactPeriod.cleared_quotient_joint_continuous T v g).comp ha).congr
    intro p
    exact (clearedIntegrand_apply T v p.val.1 p.property.1 g p.val.2).symm
  have hd (q : KPAdditiveQuotient F) :
      DifferentiableOn ℂ (fun s => clearedIntegrand T v s g q)
        (Metric.ball (0 : ℂ) T.radius) := by
    exact (T.analytic v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)).differentiableOn.congr
        (fun s hs => clearedIntegrand_apply T v s hs g q)
  exact compact_family_holomorphic _ Metric.isOpen_ball
    (fun s => clearedIntegrand T v s g) hc hd

def localMeromorphicIntegrand (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (g : Group R) : C(KPAdditiveQuotient F, ℂ) :=
  s⁻¹ • clearedIntegrand T v s g

theorem localMeromorphicIntegrand_apply (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (hn : s ≠ 0)
    (g : Group R) (q : KPAdditiveQuotient F) :
    localMeromorphicIntegrand T v s g q = T.E v s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) := by
  change s⁻¹ * clearedIntegrand T v s g q = _
  rw [clearedIntegrand_apply T v s hs, T.clears v s hs hn]
  simp [← mul_assoc, hn]

theorem localMeromorphicIntegrand_meromorphic (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) :
    MeromorphicOn (fun s => localMeromorphicIntegrand T v s g)
      (Metric.ball (0 : ℂ) T.radius) := by
  intro s hs
  exact (analyticAt_id.meromorphicAt.inv).smul
    (((clearedIntegrand_holomorphic T v g).analyticOnNhd
      Metric.isOpen_ball s hs).meromorphicAt)

end DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation

end

end
