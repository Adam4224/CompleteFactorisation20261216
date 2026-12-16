module

public import FairStoppedSuffix
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

/-! Identify the finite comparison-word mean with integration on
the probability space of infinite streams of independent fair bits. -/
noncomputable section
namespace BitZFair
open MeasureTheory ProbabilityTheory FairStoppedSuffix.Reader

abbrev Bits := ℕ → Bool

def coin : Measure Bool := bernoulliMeasure false true ⟨1/2, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def law : Measure Bits := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem coin_mass (b : Bool) : coin.real {b} = 1/2 := by
  cases b <;> norm_num [coin, bernoulliMeasure_real_apply _ (measurableSet_singleton _)]

def cut (n : ℕ) (w : Bits) : Fin n → Bool := fun i => w i.val

def part {n : ℕ} (x : Fin n → Bool) : Set Bits := {w | cut n w = x}

theorem measurable_part {n : ℕ} (x : Fin n → Bool) : MeasurableSet (part x) := by
  have h : Measurable (cut n) := Measurable.of_eval fun i => measurable_pi_apply i.val
  exact h (measurableSet_singleton x)

theorem mass {n : ℕ} (x : Fin n → Bool) : law.real (part x) = (1/2)^n := by
  let y : Bits := fun i => if h : i<n then x ⟨i,h⟩ else false
  have eq : part x = Set.pi (Finset.range n : Set ℕ) (fun i => {y i}) := by
    ext w
    constructor
    · intro h i hi
      have lt := Finset.mem_range.mp hi
      have val := congrFun (show cut n w = x from h) ⟨i,lt⟩
      simpa only [Set.mem_singleton_iff,y,dite_eq_left lt,cut] using val
    · intro h
      funext i
      have val := h i.val (Finset.mem_range.mpr i.isLt)
      simpa only [Set.mem_singleton_iff,y,dite_eq_left i.isLt,cut] using val
  rw [eq,measureReal_def,law,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  simp [←measureReal_def,coin_mass]

theorem sum_uniform (n : ℕ) (f : List Bool → ℝ) :
    (1/2:ℝ)^n * (∑ x : Fin n → Bool, f (List.ofFn x)) = uniform n f := by
  induction n generalizing f with
  | zero => simp [uniform]
  | succ n ih =>
    rw [uniform, ← ih, ← ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    ring

def readPrefix (n : ℕ) (w : Bits) : List Bool := List.ofFn (cut n w)

/-- Every comparison-word experiment has an integrable cost on streams
and the integral is exactly the recursively defined fair binary mean. -/
theorem mean (n : ℕ) (f : List Bool → ℝ) :
    Integrable (fun w => f (readPrefix n w)) law ∧
    (∫ w, f (readPrefix n w) ∂law) = uniform n f := by
  classical
  let g (x : Fin n → Bool) := (part x).indicator (fun _ => f (List.ofFn x))
  have hg (x : Fin n → Bool) : Integrable (g x) law :=
    (integrable_const _).indicator (measurable_part x)
  have eq : (fun w => f (readPrefix n w)) = (fun w => ∑ x, g x w) := by
    funext w
    rw [Finset.sum_eq_single (cut n w)]
    · simp [g, part,readPrefix]
    · intro x _ hx
      simp [g, part,Ne.symm hx]
    · simp
  have step (x : Fin n → Bool) :
      (∫ w, g x w ∂law) = (1/2:ℝ)^n * f (List.ofFn x) := by
    unfold g
    rw [integral_indicator_const _ (measurable_part x),mass,smul_eq_mul]
  rw [eq]
  refine ⟨integrable_finsetSum _ (fun x _ => hg x),?_⟩
  rw [integral_finsetSum _ (fun x _ => hg x)]
  simp only [step,← Finset.mul_sum,sum_uniform]

end BitZFair
#print axioms BitZFair.mass
#print axioms BitZFair.mean
