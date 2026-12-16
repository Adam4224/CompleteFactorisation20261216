module

public import DyadicCoefficientDraw
public import CompatibleFiniteRoots

@[expose] public section

/-! Astra 6.2. Signed observables of the original bounded search, with failed
coefficient draws included in the expectation. -/
noncomputable section
namespace DyadicSearchLaw
open Finset Real SamplerTransfer BoundedGaussian DyadicCoefficientDraw
open scoped BigOperators Classical

private theorem trialSub (r x y u v : ℝ) (k : ℕ) :
    trial r (x-y) (u-v) k = trial r x u k-trial r y v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [trial,ih]; ring

private theorem drawSub (S : Finset ℤ) (w : ℤ→ℝ) (M : ℝ) (k : ℕ)
    (f g : Option ℤ→ℝ) :
    draw S w M k (fun z => f z-g z)=draw S w M k f-draw S w M k g := by
  unfold draw
  simp only [mul_sub,Finset.sum_sub_distrib,sub_div,trialSub]

private theorem vectorSub (P : (Option ℤ→ℝ)→ℝ)
    (sub : ∀f g : Option ℤ→ℝ, P (fun z => f z-g z)=P f-P g)
    (d : ℕ) (f g : List (Option ℤ)→ℝ) :
    vector P d (fun xs => f xs-g xs)=vector P d f-vector P d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    simp only [vector]
    change P (fun z => vector P d (fun xs => f (z::xs)-g (z::xs))) = _
    simp_rw [ih (fun xs => f (_::xs)) (fun xs => g (_::xs))]
    exact sub _ _

private theorem positive (j σ d : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d≤j)
    (f : List (Option ℤ)→ℝ) (hf : ∀xs,0≤f xs ∧ f xs≤1) :
    |tape σ j d f-FibreWeights.mean (CoefficientLaw.raw (k:=d) σ)
      (fun c => f (VectorCoefficientLaw.listed c))|≤exp (-(j:ℝ)^10) := by
  have p := original j σ d jl sp dj f hf
  have sr : (1:ℝ)≤σ := by exact_mod_cast sp
  rwa [VectorCoefficientLaw.physical sr d f hf] at p

theorem signed (j σ d : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d≤j)
    (f : List (Option ℤ)→ℝ) (hf : ∀xs,|f xs|≤1) :
    |tape σ j d f-FibreWeights.mean (CoefficientLaw.raw (k:=d) σ)
      (fun c => f (VectorCoefficientLaw.listed c))|≤2*exp (-(j:ℝ)^10) := by
  let u := fun xs => max (f xs) 0
  let v := fun xs => max (-f xs) 0
  have hu (xs) : 0≤u xs ∧ u xs≤1 := ⟨le_max_right _ _,max_le (abs_le.mp (hf xs)).2 zero_le_one⟩
  have hv (xs) : 0≤v xs ∧ v xs≤1 :=
    ⟨le_max_right _ _,max_le (by linarith only [(abs_le.mp (hf xs)).1]) zero_le_one⟩
  have h (xs) : f xs=u xs-v xs := by dsimp [u,v]; cases le_total (f xs) 0 with
    | inl h => rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    | inr h => rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  let a := CoefficientLaw.raw (k:=d) (σ:ℝ)
  let read := @VectorCoefficientLaw.listed d
  have sr : (1:ℝ)≤σ := by exact_mod_cast sp
  have sumTest (g : List (Option ℤ)→ℝ) (hg : ∀xs,0≤g xs ∧ g xs≤1) :
      Summable (fun c => a c*g (read c)) :=
    CoefficientLaw.boundedMul (CoefficientLaw.summable sr) (fun _ => (exp_pos _).le) _
      (fun c => by rw [abs_of_nonneg (hg (read c)).1]; exact (hg (read c)).2)
  have lin : FibreWeights.mean a (fun c => f (read c)) =
      FibreWeights.mean a (fun c => u (read c))-FibreWeights.mean a (fun c => v (read c)) := by
    unfold FibreWeights.mean
    simp_rw [h,mul_sub]
    rw [(sumTest u hu).tsum_sub (sumTest v hv),sub_div]
  have fin : tape σ j d f=tape σ j d u-tape σ j d v := by
    rw [show f=(fun xs => u xs-v xs) from funext h]
    apply vectorSub
    exact drawSub _ _ _ _
  change |tape σ j d f-FibreWeights.mean a (fun c => f (read c))|≤_
  rw [lin,fin]
  have up := positive j σ d jl sp dj u hu
  have vp := positive j σ d jl sp dj v hv
  change |tape σ j d u-FibreWeights.mean a (fun c => u (read c))|≤_ at up
  change |tape σ j d v-FibreWeights.mean a (fun c => v (read c))|≤_ at vp
  rw [abs_le] at up vp ⊢
  constructor <;> linarith only [up.1,up.2,vp.1,vp.2]

/-- A failure is a zero contribution to the unconditioned sum. -/
def completed {d : ℕ} (f : (Fin d→ℤ)→ℝ) (xs : List (Option ℤ)) : ℝ :=
  if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
    then f (PhysicalFiniteSampler.decode d xs) else 0

theorem originalSigned (j σ d : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d≤j)
    (f : (Fin d→ℤ)→ℝ) (hf : ∀c,|f c|≤1) :
    |tape σ j d (completed f)-FibreWeights.mean (CoefficientLaw.raw σ) f|≤
      2*exp (-(j:ℝ)^10) := by
  have h := signed j σ d jl sp dj (completed f) (fun xs => by
    unfold completed; split
    · exact hf _
    · norm_num)
  simpa only [completed,PhysicalFiniteSampler.inverse,if_true] using h

theorem rootLaw {ι : Type*} [Fintype ι] {d : ℕ}
    (g : CompatibleFiniteRoots.System ι d) (j σ : ℕ)
    (jl : 64≤j) (sp : 0<σ) (dj : d≤j)
    (flat : 2≤(σ:ℝ)/g.modulus)
    (width : log (1024*((d:ℝ)+1))≤Real.pi*((σ:ℝ)/g.modulus)^2)
    (imax : (g.index:ℝ)≤exp ((j:ℝ)^2)) (f : (Fin d→ℤ)→ℝ) (hf : ∀c,0≤f c ∧ f c≤1) :
    let Q := tape σ j d
    let support := PhysicalFiniteSampler.accepts id g.event
    let den := Q (FiniteGaussianRoot.mask support (fun _ => 1))
    0<den ∧ |Q (FiniteGaussianRoot.mask support (PhysicalFiniteSampler.read id f))/den
      -FibreWeights.conditioned (CoefficientLaw.raw σ) id g.event f|≤exp (-((j:ℝ)^9)) := by
  obtain ⟨a,b⟩ := proposal_bounds sp (by omega : 0<j)
  exact g.conditional j σ jl sp dj _ _ (by exact_mod_cast a) (by exact_mod_cast b)
    (fun i hi => (weights sp hi).1) (fun i hi => (weights sp hi).2) flat width imax f hf
end DyadicSearchLaw
#print axioms DyadicSearchLaw.originalSigned
#print axioms DyadicSearchLaw.rootLaw
