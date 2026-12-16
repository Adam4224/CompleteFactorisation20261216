module

public import PhysicalCoefficientGrid
public import GaussianCellAssembly
public import PhysicalRootEvent

@[expose] public section

/-! Astra 6.2. The normalized physical phase mixture for the original
Gaussian coefficient tape, including its root and signed tests. -/
noncomputable section
namespace PhysicalCoefficientLaw
open FibreWeights CoefficientPhaseLattice CoefficientRectangles BinaryCoefficientLaw PhysicalCoefficientGrid
open scoped Classical BigOperators

variable (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)

theorem supportedMask : (allowed g n r).indicator (plane g n)=(Set.range (point g n r)).indicator (plane g n) := by
  funext j
  by_cases h : j∈Set.range (target (n:=n) g)
  · have test : j∈allowed g n r ↔ j∈Set.range (point g n r) := by
      rw [←CoefficientRectangles.support];exact ⟨fun x => ⟨h,x⟩,fun x => x.2⟩
    by_cases m : j∈allowed g n r
    · simp only [Set.indicator_of_mem m,Set.indicator_of_mem (test.mp m)]
    · simp only [Set.indicator_of_notMem m,Set.indicator_of_notMem (mt test.mpr m)]
  · have b : plane g n j=0 := by rw [plane,if_neg h]
    have no : j∉Set.range (point g n r) := fun x => h (((Set.ext_iff.mp (CoefficientRectangles.support g n r) _).mpr x).1)
    by_cases m : j∈allowed g n r <;> simp [Set.indicator,m,no,b]

include r a in
theorem scalePos : 0<scale g n := by
  let p : Tags g n r := (⟨0,Int.natAbs_pos.mpr (kNonzero g n r)⟩,0,0)
  have hit := ((Set.ext_iff.mp (CoefficientRectangles.support g n r) _).mpr (Set.mem_range_self p)).1
  obtain ⟨c,hc⟩ := hit
  have pos := (modelFacts g n).2.2 c
  rw [hc,planeMass g n r a] at pos
  exact pos_of_mul_pos_left pos (Real.exp_pos _).le

theorem facts : Summable (weight g n r a) ∧ 0<∑'p,weight g n r a p := by
  have Ap := scalePos g n r a
  have sb := (modelFacts g n).1.comp_injective (pointInj g n r)
  have sw : Summable (weight g n r a) := by
    have eq : (fun p => (plane g n (point g n r p))/(scale g n))=weight g n r a := by
      funext p;rw [planeMass g n r a,mul_div_cancel_left₀ _ Ap.ne']
    rw [←eq];exact sb.div_const _
  let p : Tags g n r := (⟨0,Int.natAbs_pos.mpr (kNonzero g n r)⟩,0,0)
  exact ⟨sw,positive sw (fun _ => (Real.exp_pos _).le) (j:=p) (Real.exp_pos _)⟩

theorem meanEq (f : ℚ×ℚ→ℝ) :
    mean ((allowed g n r).indicator (plane g n)) f=mean (weight g n r a) (fun p => f (point g n r p)) := by
  rw [supportedMask,FibreReindex.rangeMean _ (pointInj g n r)]
  simp_rw [planeMass g n r a]
  exact FibreReindex.scaleMean (scalePos g n r a).ne' _ _

theorem normalized (f : ℚ×ℚ→ℝ) (small : ∀j,|f j|≤1) :
    |conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n r) f|≤
      |mean (weight g n r a) (fun p => f (point g n r p))|+
      ((1+err g)^n/(1-err g)^n-1)*mean (weight g n r a) (fun p => |f (point g n r p)|) := by
  have hit : target g r.base∈allowed g n r := by
    refine ⟨0,?_⟩;rw [physicalTarget];simp [leftAt]
  have h := gaussian g n (allowed g n r) ⟨r.base,hit⟩ f small
  rwa [meanEq g n r a f,meanEq g n r a (fun j => |f j|)] at h

theorem assembled {ι : Type*} (I : Finset ι) (c : ι→Finset (Tags g n r))
    (dis : (I:Set ι).PairwiseDisjoint c) (f : ℚ×ℚ→ℝ) (bounded : ∀j,|f j|≤1) {ε δ : ℝ} (ez : 0≤ε)
    (localB : ∀j∈I,|∑p∈c j,weight g n r a p*f (point g n r p)|≤ε*∑p∈c j,weight g n r a p)
    (out : (∑'p : {p // p∉I.biUnion c},weight g n r a p.val)≤δ*∑'p,weight g n r a p) :
    |conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n r) f|≤
      ε+δ+((1+err g)^n/(1-err g)^n-1) := by
  have sf := facts g n r a
  have h := normalized g n r a f bounded
  have small (p : Tags g n r) : |f (point g n r p)|≤1 := bounded _
  have wn (p : Tags g n r) : 0≤weight g n r a p := (Real.exp_pos _).le
  have meanB := GaussianCellAssembly.collect (δ:=δ) I c dis _ _ sf.1 wn sf.2 small ez localB out
  have absB := GaussianCellAssembly.boundedMean _ _ sf.1 wn sf.2 small
  have errz : 0≤err g := GaussianFibres.thetaErrorNonneg (div_pos (zero_lt_one.trans_le g.σlarge)
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sq_pos_of_pos g.wp)))
  have lo : 0<1-err g := sub_pos.mpr g.fine
  have fine : 0≤(1+err g)^n/(1-err g)^n-1 := sub_nonneg.mpr ((one_le_div (pow_pos lo n)).mpr
    (pow_le_pow_left₀ lo.le (by linarith only [errz]) _))
  exact h.trans (add_le_add meanB (mul_le_of_le_one_right fine absB))

end PhysicalCoefficientLaw
#print axioms PhysicalCoefficientLaw.normalized
#print axioms PhysicalCoefficientLaw.assembled
