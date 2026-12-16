module

public import VectorCoefficientLaw

@[expose] public section

/-! Astra 6.2. Conditioned finite fair-bit-weight draws and the
normalized original infinite coefficient law on exactly the same
evaluation and root test. Any failed coordinate is excluded. -/
noncomputable section
namespace PhysicalFiniteSampler
open Real Finset FiniteGaussianRoot VectorCoefficientLaw FiniteGaussianCost
open CoefficientLaw GaussianFibres SamplerTransfer RootLikelihood
open scoped Classical BigOperators

def decode (d : ℕ) (xs : List (Option ℤ)) (i : Fin d) : ℤ := (xs[i.val]?.join).getD 0

theorem inverse {d : ℕ} (c : Fin d→ℤ) : decode d (listed c)=c := by
  funext i
  simp [decode,listed,List.getElem?_ofFn,i.isLt]

def accepts {d : ℕ} {Y : Type*} (t : (Fin d→ℤ)→Y) (R : Set Y) (xs : List (Option ℤ)) :=
  xs=listed (decode d xs) ∧ t (decode d xs)∈R

def read {d : ℕ} {Y : Type*} (t : (Fin d→ℤ)→Y) (f : Y→ℝ) (xs : List (Option ℤ)) := f (t (decode d xs))

theorem integral {d : ℕ} {s : ℝ} (sp : 1≤s) {Y : Type*} (t : (Fin d→ℤ)→Y) (R : Set Y)
    (f : Y→ℝ) (hf : ∀y,0≤f y ∧ f y≤1) :
    vector (ideal s) d (mask (accepts t R) (read t f))=
      (∑'c,raw s c*R.indicator f (t c))/(total s)^d := by
  have range (xs : List (Option ℤ)) : 0≤mask (accepts t R) (read t f) xs ∧ mask (accepts t R) (read t f) xs≤1 := by
    unfold mask read;split
    · exact hf _
    · norm_num
  rw [VectorCoefficientLaw.physical sp d _ range,FibreWeights.mean,normalization sp d]
  congr 1
  apply tsum_congr
  intro c
  simp only [mask,accepts,read,inverse,true_and]
  by_cases h : t c∈R <;> simp [h,Set.indicator]

theorem transfer (j σ d : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d≤j)
    (w : ℤ→ℝ) (M : ℝ) (M0 : (points σ j).card≤M) (M1 : M≤6*(radius σ j:ℝ))
    (nz : ∀a∈points σ j,0≤w a)
    (rounds : ∀a∈points σ j,0≤gaussian σ a-w a ∧ gaussian σ a-w a≤precision j)
    (I : ℝ) (ip : 0<I) (imax : I≤exp ((j:ℝ)^2)) {Y : Type*} (t : (Fin d→ℤ)→Y)
    (R : Set Y) (f : Y→ℝ) (test : ∀y,0≤f y ∧ f y≤1)
    (mass : 1/(2*I)≤(∑'c,raw (σ:ℝ) c*R.indicator (fun _ => (1:ℝ)) (t c))/(total σ)^d) :
    let Q := vector (draw (points σ j) w M (j^24)) d
    let support := accepts t R
    let den := Q (mask support (fun _ => 1))
    0<den ∧ |Q (mask support (read t f))/den-FibreWeights.conditioned (raw σ) t R f|≤exp (-((j:ℝ)^9)) := by
  intro Q support den
  have sr : (1:ℝ)≤σ := by exact_mod_cast sp
  have m := integral sr t R (fun _ => 1) (fun _ => by norm_num)
  change vector (ideal σ) d (mask support (fun _ => 1))=(∑'c,raw (σ:ℝ) c*R.indicator (fun _ => (1:ℝ)) (t c))/(total σ)^d at m
  have a := integral sr t R f test
  have joint := FiniteGaussianRoot.conditional j σ d jl sp dj w M M0 M1 nz rounds I ip imax support (read t f)
    (fun xs => test (t (decode d xs))) (m.symm ▸ mass)
  refine ⟨joint.1,?_⟩
  have eq : vector (ideal σ) d (mask support (read t f))/vector (ideal σ) d (mask support (fun _ => 1))=
    FibreWeights.conditioned (raw σ) t R f := by
    rw [a,m]
    unfold FibreWeights.conditioned
    exact div_div_div_cancel_right₀
      (pow_ne_zero _ (by linarith only [(BoundedGaussian.coarseTotal sr).1,sr] : total (σ:ℝ)≠0)) _ _
  rw [←eq]
  exact joint.2

end PhysicalFiniteSampler
#print axioms PhysicalFiniteSampler.transfer
