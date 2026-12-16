module

public import SmoothFromStrip

@[expose] public section

/-! Astra 6.2. Deduction of the weak shifted prime estimate from
the local partial-fraction expansion and the multiplicity-weighted zero window.
The zero condition concerns every member of the actual local expansion. -/
noncomputable section
namespace LocalZeroStrip
open Complex (I)
open Finset Set CharacterPhases EulerCutoff MangoldtStrip MangoldtPerron
open scoped Classical BigOperators

theorem finiteLogDerivative {s z : ℂ} {D R B : ℝ} (dp : 0<D) (sep : 1/2+D≤s.re)
    (J : Finset ℂ) (mult : ℂ→ℕ) (line : ∀ρ∈J,ρ.re=1/2)
    (number : ∑ρ∈J,(mult ρ:ℝ)≤R)
    (localBound : ‖z+∑ρ∈J,(mult ρ:ℂ)/(s-ρ)‖≤B) : ‖z‖≤B+R/D := by
  let U := ∑ρ∈J,(mult ρ:ℂ)/(s-ρ)
  have bound (ρ : ℂ) (hr : ρ∈J) : ‖(mult ρ:ℂ)/(s-ρ)‖≤(mult ρ:ℝ)/D := by
    have gap := (le_abs_self (s-ρ).re).trans (Complex.abs_re_le_norm (s-ρ))
    rw [Complex.sub_re,line ρ hr] at gap
    have dist : D≤‖s-ρ‖ := by linarith only [sep,gap]
    rw [norm_div,←Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) dp dist
  have cap := (norm_sum_le _ _).trans (sum_le_sum bound)
  change ‖U‖≤_ at cap
  rw [←sum_div] at cap
  have triangle := norm_sub_le (z+U) U
  rw [add_sub_cancel_right] at triangle
  exact triangle.trans (add_le_add localBound (cap.trans (div_le_div_of_nonneg_right number dp.le)))

/-- The source supplies the continuation and its local zero multiset.
The critical-line membership and the two quantitative estimates are explicit. -/
def Data (B Z : ℝ) : Prop := ∀m : ℕ,0<m → ∀χ : Character m,χ≠1 → DirichletCharacter.IsPrimitive χ →
  ∃G : ℂ→ℂ,(∀s:ℂ,s.re∈Icc left 2 → DifferentiableAt ℂ G s) ∧
    (∀s:ℂ,s.re=2 → G s=logDer χ s) ∧
    (∀s:ℂ,s.re∈Icc left 2 → ∃J:Finset ℂ,∃mult:ℂ→ℕ,
      (∀ρ∈J,ρ.re=1/2) ∧ (∑ρ∈J,(mult ρ:ℝ))≤Z*Real.log ((m:ℝ)*(2+|s.im|)) ∧
      ‖G s+∑ρ∈J,(mult ρ:ℂ)/(s-ρ)‖≤B*Real.log ((m:ℝ)*(2+|s.im|))+2)

theorem source {B Z : ℝ} (data : Data B Z) : Source (B+Z/d+4) := by
  intro m mp χ non pr
  obtain ⟨G,hol,eq,localData⟩ := data m mp χ non pr
  refine ⟨G,hol,eq,?_⟩
  intro s hs
  obtain ⟨J,mult,hline,num,expansion⟩ := localData s hs
  let l := Real.log ((m:ℝ)*(2+|s.im|))
  have ln : 1/2≤l := by
    have p := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at p
    have m₁ : 1≤(m:ℝ) := by exact_mod_cast mp
    have low := le_mul_of_one_le_left (show 0≤2+|s.im| by positivity) m₁
    have g := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤(m:ℝ)*(2+|s.im|) by linarith only [low,_root_.abs_nonneg s.im])
    dsimp only [l];linarith only [p,g]
  have bound := finiteLogDerivative (z:=G s) dpos hs.1 J mult hline num expansion
  change ‖G s‖≤B*l+2+Z*l/d at bound
  change ‖G s‖≤(B+Z/d+4)*l
  linarith only [bound,ln,show Z*l/d=(Z/d)*l by ring]

theorem sharp {B Z : ℝ} (bz : 0≤B) (zz : 0≤Z) (data : Data B Z) :
    ∃C : ℝ,0≤C ∧ ∀y : ℕ,SmoothPhaseBounds.PrefixBound y (1/2+SmoothPrefixTransfer.loss) SmoothPrefixTransfer.loss C := by
  exact SmoothFromStrip.sharp (by have := dpos;positivity) (source data)

end LocalZeroStrip
#print axioms LocalZeroStrip.finiteLogDerivative
#print axioms LocalZeroStrip.sharp
