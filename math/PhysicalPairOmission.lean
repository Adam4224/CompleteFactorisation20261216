module

public import PhysicalGaussianTails

@[expose] public section

/-! Astra 6.2. Omitted Gaussian mass on the entire conditioned coefficient
plane, summing the four one-dimensional estimates with actual grid weights. -/
noncomputable section
namespace PhysicalPairOmission
open PhysicalGaussianTails PhysicalCoefficientGrid PhysicalCoefficientLaw CoefficientPhaseLattice CoefficientRectangles
open BinaryCoefficientLaw EvaluationPlane GaussianMarginals GaussianFibres GaussianSlice
open scoped Classical BigOperators

variable (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)

theorem angles : 0<sinAngle g n ∧ (corr g n)^2+(sinAngle g n)^2=1 := by
  have b0 : (g.b:ℝ)≠0 := Int.cast_ne_zero.mpr g.hb
  have B0 : (g.B:ℝ)≠0 := Int.cast_ne_zero.mpr g.hB
  have diff : (g.a:ℝ)/g.b≠(g.A:ℝ)/g.B := by
    intro eq
    have h := (div_eq_div_iff b0 B0).mp eq
    exact g.distinct (sub_eq_zero.mpr (by exact_mod_cast h))
  exact ⟨div_pos (norm_pos_iff.mpr (transverse n diff)) (norm_pos_iff.mpr (rowNonzero n _)),
    sineIdentity _ _ (rowNonzero n _) (rowNonzero n _)⟩

def zeroTag : Fin r.k.natAbs := ⟨0,Int.natAbs_pos.mpr (kNonzero g n r)⟩
def outside (R L₁ L₂ : ℝ) : Set (Tags g n r) :=
  {p | p.2∈bad (X g n r a p.1) (Y g n r a p.1) R L₁ L₂}

theorem omitted (R L₁ L₂ : ℝ) (rz : 0≤R) (lp : 0≤L₁) (lp' : 0≤L₂) :
    let x := X g n r a (zeroTag g n r)
    let y := Y g n r a (zeroTag g n r)
    let τ := sinAngle g n
    thetaError (1*x.width/x.step)≤1/2 → thetaError (τ*y.width/y.step)≤1/2 →
    thetaError (τ*x.width/x.step)≤1/2 → thetaError (1*y.width/y.step)≤1/2 →
    odds (weight g n r a) (outside g n r a R L₁ L₂)≤
      64*tail R+8*(x.step+2*L₁)/x.width+8*(y.step+2*L₂)/y.width := by
  intro x y τ ax ay bx by₀
  have sf := facts g n r a
  have angle := angles g n
  have rowPos (t : Fin r.k.natAbs) : 0<∑'i : ℤ×ℤ,weight g n r a (t,i) := by
    have s := sf.1.comp_injective (fun p q h => congrArg Prod.snd h : Function.Injective (fun p : ℤ×ℤ => (t,p)))
    exact FibreWeights.positive s (fun _ => (Real.exp_pos _).le) (j:=(0,0)) (Real.exp_pos _)
  apply mixture _ sf.1 sf.2 rowPos
  intro t
  exact onGrid (X g n r a t) (Y g n r a t) angle.1 angle.2 rz lp lp' ax ay bx by₀

theorem complement {α : Type*} [DecidableEq α] (w : α→ℝ) (wz : ∀p,0≤w p) (ws : Summable w)
    (wp : 0<∑'p,w p) (S : Finset α) (A : Set α) (covers : ∀p,p∉S → p∈A) {δ : ℝ} (prob : odds w A≤δ) :
    (∑'p : {p // p∉S},w p.val)≤δ*∑'p,w p := by
  have bd : ∀p,({p | p∉S}:Set α).indicator w p≤A.indicator w p := by
    intro p;by_cases miss : p∉S
    · simp [Set.indicator,miss,covers p miss]
    · by_cases a : p∈A <;> simp [Set.indicator,miss,a,wz p]
  have mass := (ws.indicator {p | p∉S}).tsum_le_tsum bd (ws.indicator A)
  have cap := (div_le_iff₀ wp).mp prob
  rw [_root_.tsum_subtype A w] at cap
  exact (_root_.tsum_subtype {p | p∉S} w).le.trans (mass.trans cap)

end PhysicalPairOmission
#print axioms PhysicalPairOmission.omitted
