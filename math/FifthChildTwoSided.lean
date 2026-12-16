module

public import FifthChildFieldCount

@[expose] public section

/-! Astra 6.2. The two true half-mean tails on a single rooted tape. -/
noncomputable section
namespace FifthChildTwoSided
open Filter Real Finset IntegerInputScales FifthChildFieldCount
open scoped Topology Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

def Den (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) :=
  FifthOwnFieldCount.finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2)
    (FifthChildFieldCount.restrict (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) (fun _ => 1))

private theorem masked {d : ℕ} (S : Set (Fin d→ℤ)) (g : (Fin d→ℤ)→ℝ) :
    FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id S) (PhysicalFiniteSampler.read id g)=
      DyadicSearchLaw.completed (FifthChildFieldCount.restrict S g) := by
  funext xs
  unfold FiniteGaussianRoot.mask PhysicalFiniteSampler.accepts PhysicalFiniteSampler.read DyadicSearchLaw.completed FifthChildFieldCount.restrict
  simp only [id_eq]
  by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
  · by_cases r : PhysicalFiniteSampler.decode d xs∈S
    · rw [if_pos ⟨h,r⟩,if_pos h,Set.indicator_of_mem r]
    · rw [if_neg (fun a => r a.2),if_pos h,Set.indicator_of_notMem r]
  · rw [if_neg (fun a => h a.1),if_neg h]

private theorem rewMean (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) (g : (Fin (n+2)→ℤ)→ℝ) :
    FifthChildRootLaw.conditionalMean N n Q r q f s g=
      FifthOwnFieldCount.finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2)
        (FifthChildFieldCount.restrict (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) g)/Den N n q Q r f s := by
  dsimp only [FifthChildRootLaw.conditionalMean,Den]
  rw [masked,normalizerEq]
  rfl

theorem condMono (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (hp : 0≤Den N n q Q r f s)
    (g k : (Fin (n+2)→ℤ)→ℝ) (ineq : ∀a,g a≤k a) :
    FifthChildRootLaw.conditionalMean N n Q r q f s g≤FifthChildRootLaw.conditionalMean N n Q r q f s k := by
  rw [rewMean,rewMean]
  apply div_le_div_of_nonneg_right _ hp
  apply FifthOwnFieldCount.meanMono sp jp
  intro a
  unfold FifthChildFieldCount.restrict
  by_cases h : a∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    exact ineq a
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]

private theorem condAdd (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (g k : (Fin (n+2)→ℤ)→ℝ) :
    FifthChildRootLaw.conditionalMean N n Q r q f s (fun a => g a+k a)=
      FifthChildRootLaw.conditionalMean N n Q r q f s g+FifthChildRootLaw.conditionalMean N n Q r q f s k := by
  let S := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  rw [rewMean,rewMean,rewMean,←add_div,←FifthOwnFieldCount.meanAdd]
  congr 2
  funext a
  by_cases h : a∈S <;> simp [FifthChildFieldCount.restrict,S,h]

private theorem condScale (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (x : ℝ) (g : (Fin (n+2)→ℤ)→ℝ) :
    FifthChildRootLaw.conditionalMean N n Q r q f s (fun a => x*g a)=
      x*FifthChildRootLaw.conditionalMean N n Q r q f s g := by
  let S := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  rw [rewMean,rewMean,←mul_div_assoc,←FifthOwnFieldCount.meanScale]
  congr 2
  funext a
  by_cases h : a∈S <;> simp [FifthChildFieldCount.restrict,S,h]

/-- The two-sided own-count failure uses the same residual and weighted
exception moments as the first-child lower tail. -/
theorem both (N n q Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) (P : Finset (ℕ×ℕ))
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (D0 : 0≤D N) (hp : 0<Den N n q Q r f s)
    (cap : ∀v∈P,∀a,0≤pointProxy N n q Q r C f v a ∧ pointProxy N n q Q r C f v a≤proxyCap N C*density N q Q r v)
    (typical : ∀v∈P,∀a,¬pointBad N n q Q r f v a → |pointProxy N n q Q r C f v a-density N q Q r v|≤density N q Q r v/64)
    (dp : 0<reference N q Q r P) :
    let D₀ := reference N q Q r P
    let μ := FifthChildRootLaw.conditionalMean N n Q r q f s (count N n q Q r f P)
    let M := FifthChildRootLaw.conditionalMean N n Q r q f s (fun a => (residualSum N n q Q r C f P a)^2)
    let B := (proxyCap N C+1)*FifthChildRootLaw.conditionalMean N n Q r q f s (badWeight N n q Q r f P)
    M≤D₀^2/512 → B≤D₀/64 →
    (7/8)*D₀≤μ ∧ μ≤(9/8)*D₀ ∧
    FifthChildRootLaw.conditionalMean N n Q r q f s
      (fun a => if count N n q Q r f P a<μ/2 ∨ 3*μ/2<count N n q Q r f P a then 1 else 0)≤64*M/D₀^2+8*B/D₀ := by
  intro D₀ μ M B mBound bBound
  obtain ⟨lo,hi,_⟩ := halfMean N n q Q r C f s P sp jp D0 hp cap typical dp mBound bBound
  refine ⟨lo,hi,?_⟩
  let Z := count N n q Q r f P
  let R := residualSum N n q Q r C f P
  let A := fun a => (proxyCap N C+1)*badWeight N n q Q r f P a
  let u := 64/D₀^2
  let v := 8/D₀
  have Dp : 0<D₀ := dp
  have Az (a) : 0≤A a := by
    apply mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (rpow_nonneg D0 _)) zero_le_one)
    apply sum_nonneg
    intro w _hw
    split
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have u0 : 0≤u := div_nonneg (by norm_num) (sq_nonneg _)
  have v0 : 0≤v := div_nonneg (by norm_num) Dp.le
  have guard (a) : (if Z a<μ/2 ∨ 3*μ/2<Z a then (1:ℝ) else 0)≤u*(R a)^2+v*A a := by
    by_cases rHuge : D₀^2/64≤(R a)^2
    · have k := mul_le_mul_of_nonneg_left rHuge u0
      have e : u*(D₀^2/64)=1 := by dsimp only [u];field_simp [Dp.ne']
      rw [e] at k
      have z := mul_nonneg v0 (Az a)
      split <;> linarith only [k,z]
    by_cases b : D₀/8≤A a
    · have k := mul_le_mul_of_nonneg_left b v0
      have e : v*(D₀/8)=1 := by dsimp only [v];field_simp [Dp.ne']
      rw [e] at k
      have z := mul_nonneg u0 (sq_nonneg (R a))
      split <;> linarith only [k,z]
    have absR : |R a|≤D₀/8 := by
      by_contra! h
      have k := pow_le_pow_left₀ (div_nonneg Dp.le (by norm_num : (0:ℝ)≤8)) h.le 2
      rw [sq_abs] at k
      exact rHuge (by nlinarith only [k])
    have aa := deviation N n q Q r C f P cap typical a
    change |proxySum N n q Q r C f P a-D₀|≤D₀/64+A a at aa
    have z := sumDecompose N n q Q r C f P a
    change Z a=proxySum N n q Q r C f P a+R a at z
    have top : Z a≤81*D₀/64 := by linarith only [z,(abs_le.mp aa).2,(abs_le.mp absR).2,(not_le.mp b).le]
    have bottom : 47*D₀/64≤Z a := by linarith only [z,(abs_le.mp aa).1,(abs_le.mp absR).1,(not_le.mp b).le]
    have ok : ¬(Z a<μ/2 ∨ 3*μ/2<Z a) := by
      intro bad
      rcases bad with low|high
      · linarith only [bottom,hi,low,Dp]
      · linarith only [top,lo,high,Dp]
    rw [if_neg ok]
    exact add_nonneg (mul_nonneg u0 (sq_nonneg _)) (mul_nonneg v0 (Az a))
  have paid := condMono N n q Q r f s sp jp hp.le _ _ guard
  rw [condAdd,condScale,condScale,condScale] at paid
  exact paid.trans_eq (by dsimp only [u,v,B,M,R,A];ring)

end FifthChildTwoSided
