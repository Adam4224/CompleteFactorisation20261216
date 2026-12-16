module

public import FifthChildRootLaw
public import FifthOwnFieldCount

@[expose] public section

/-! Astra 6.2. Signed tests on the same completed, root-conditioned tape. -/
noncomputable section
namespace FifthChildSignedLaw
open Filter Real FifthWindowCase FifthIncoming FifthChildRootLaw FifthOwnFieldCount
open scoped Topology BigOperators Classical
set_option maxRecDepth 5000

theorem masked {d : ℕ} (E : Set (Fin d→ℤ)) (u : (Fin d→ℤ)→ℝ) :
    FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id E) (PhysicalFiniteSampler.read id u)=
      DyadicSearchLaw.completed (E.indicator u) := by
  funext t
  unfold FiniteGaussianRoot.mask PhysicalFiniteSampler.accepts PhysicalFiniteSampler.read DyadicSearchLaw.completed
  simp only [id_eq]
  by_cases ht : t=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d t)
  · rw [if_pos ht]
    by_cases h : PhysicalFiniteSampler.decode d t∈E
    · rw [if_pos ⟨ht,h⟩,Set.indicator_of_mem h]
    · rw [if_neg (fun hh => h hh.2),Set.indicator_of_notMem h]
  · rw [if_neg ht,if_neg (fun h => ht h.1)]

theorem finiteSubtract (N n Q r q : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (u v : (Fin (n+2)→ℤ)→ℝ) :
    conditionalMean N n Q r q f s (fun c => u c-v c)=
      conditionalMean N n Q r q f s u-conditionalMean N n Q r q f s v := by
  let σ := ShortScorePhysicalWidth.sigma N
  let E := event (Q:=Q) (r:=r) f s
  let den := DyadicCoefficientDraw.tape σ N.size (n+2)
    (FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id E) (fun _ => 1))
  have repr (g) : conditionalMean N n Q r q f s g=finiteMean σ N.size (n+2) (E.indicator g)/den := by
    change DyadicCoefficientDraw.tape σ N.size (n+2) (FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id E) (PhysicalFiniteSampler.read id g))/den=_
    rw [masked];rfl
  have eq : E.indicator (fun c => u c-v c)=(fun c => E.indicator u c+(-1)*E.indicator v c) := by
    funext c
    by_cases h : c∈E <;> simp [Set.indicator,h,sub_eq_add_neg]
  rw [repr,repr,repr,eq,meanAdd,meanScale]
  ring

theorem signed : ∀ᶠ N : ℕ in atTop,∀ (n Q r q : ℕ) [Fact q.Prime],
    n+2=mainDegree N → 2<q → q≤childY N →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),admissible q Q r s →
    ∀u : (Fin (n+2)→ℤ)→ℝ,(∀c,|u c|≤1) →
    |conditionalMean N n Q r q f s u-FibreWeights.conditioned
      (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N:ℝ)) id (event (Q:=Q) (r:=r) f s) u|
       ≤2*exp (-((N.size:ℝ)^9)) := by
  filter_upwards [FifthChildRootLaw.conditional,FifthOwnSeparated.coefficientPrices] with N law sizes
  intro n Q r q fact deg q2 top f s hs u ok
  let E := event (Q:=Q) (r:=r) f s
  let σ := ShortScorePhysicalWidth.sigma N
  let a := CoefficientLaw.raw (k:=n+2) (σ:ℝ)
  let p := fun c => max (u c) 0
  let m := fun c => max (-u c) 0
  have hp (c) : 0≤p c ∧ p c≤1 := ⟨le_max_right _ _,max_le (abs_le.mp (ok c)).2 zero_le_one⟩
  have hm (c) : 0≤m c ∧ m c≤1 := ⟨le_max_right _ _,max_le (by linarith only [(abs_le.mp (ok c)).1]) zero_le_one⟩
  have dec (c) : u c=p c-m c := by
    rcases le_total (u c) 0 with h|h
    · simp [p,m,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    · simp [p,m,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  have sr : (1:ℝ)≤σ := by exact_mod_cast sizes.2.2.1
  have sumTest (g) (hg : ∀c,0≤g c ∧ g c≤1) :
      Summable (fun c => a c*E.indicator g c) :=
    CoefficientLaw.boundedMul (CoefficientLaw.summable sr) (fun _ => (exp_pos _).le) _ (fun c => by
      by_cases h : c∈E
      · rw [Set.indicator_of_mem h,abs_of_nonneg (hg c).1];exact (hg c).2
      · simp [Set.indicator_of_notMem h])
  have mask (c) : a c*E.indicator u c=a c*E.indicator p c-a c*E.indicator m c := by
    by_cases h : c∈E
    · simp only [Set.indicator_of_mem h]; rw [dec c,mul_sub]
    · simp [Set.indicator_of_notMem h]
  have raw : FibreWeights.conditioned a id E u=FibreWeights.conditioned a id E p-FibreWeights.conditioned a id E m := by
    unfold FibreWeights.conditioned
    simp_rw [id_eq,mask,(sumTest p hp).tsum_sub (sumTest m hm),sub_div]
  have fin := finiteSubtract N n Q r q f s p m
  rw [←show u=(fun c => p c-m c) from funext dec] at fin
  have a1 := (law n Q r q deg q2 top f s hs).2 p hp
  have a2 := (law n Q r q deg q2 top f s hs).2 m hm
  change |conditionalMean N n Q r q f s u-FibreWeights.conditioned a id E u|≤_
  change |conditionalMean N n Q r q f s p-FibreWeights.conditioned a id E p|≤_ at a1
  change |conditionalMean N n Q r q f s m-FibreWeights.conditioned a id E m|≤_ at a2
  rw [raw,fin,abs_le]
  rw [abs_le] at a1 a2
  constructor <;> linarith only [a1.1,a1.2,a2.1,a2.2]
end FifthChildSignedLaw
#print axioms FifthChildSignedLaw.signed
