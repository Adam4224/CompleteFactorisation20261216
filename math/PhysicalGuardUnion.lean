module

public import PhysicalGuardCoordinate

@[expose] public section

/-! Astra 6.2. All leading and derivative guard primes may be charged
together before transferring from the ideal law to finite tapes. -/
noncomputable section
namespace PhysicalGuardUnion
open Finset Real PhysicalGuardFamily PhysicalGuardConditional PhysicalGuardCoordinate ResidueVectorMass
open GaussianFibres BoundedGaussian PhysicalFiniteSampler FiniteGaussianRoot
open FiniteGaussianCost VectorCoefficientLaw SamplerTransfer CompatibleFiniteRoots
open CoefficientLaw (raw)
open RootLikelihood (total)
open scoped Classical BigOperators

structure Tests (s : Type*) (d : ℕ) where
  prime : s→ℕ
  pos : ∀i,0<prime i
  coordinate : s→Equiv.Perm (Fin (d+1))
  cut : (i : s)→(Fin d→ZMod (prime i))→ZMod (prime i)

variable {s : Type*} [Fintype s] {d : ℕ} (T : Tests s d)
def term (i : s) (x : Fin (d+1)→ℤ) := fails (T.cut i) (act (T.coordinate i) ℤ x)
def any (x : Fin (d+1)→ℤ) : ℝ := if ∃i,term T i x=1 then 1 else 0

theorem bounds (x : Fin (d+1)→ℤ) : 0≤any T x ∧ any T x≤1 := by unfold any;split <;> norm_num

theorem dominated (x : Fin (d+1)→ℤ) : any T x≤∑i,term T i x := by
  have nz (i : s) : 0≤term T i x := (between _ _).1
  unfold any;split
  · rename_i witness;obtain ⟨i,hi⟩:=witness;rw [←hi]
    exact single_le_sum (fun j _=>nz j) (mem_univ i)
  · exact sum_nonneg (fun j _=>nz j)

private theorem subadd {a : Type*} (w : a→ℝ) (sw : Summable w) (nz : ∀x,0≤w x)
    (R : Set a) (f : a→ℝ) (h : s→a→ℝ) (bounded : ∀x,0≤f x ∧ f x≤1)
    (bh : ∀i x,0≤h i x ∧ h i x≤1) (dom : ∀x,f x≤∑i,h i x) :
    FibreWeights.conditioned w id R f ≤ ∑i,FibreWeights.conditioned w id R (h i) := by
  let entry (g : a→ℝ) (x : a) := w x*R.indicator g x
  have ss (g : a→ℝ) (hg : ∀x,0≤g x ∧ g x≤1) : Summable (entry g) := by
    apply CoefficientLaw.boundedMul sw nz _;intro x
    by_cases hx : x∈R <;> simp [Set.indicator,hx,abs_of_nonneg (hg x).1,(hg x).2]
  have le (x : a) : entry f x≤∑i,entry (h i) x := by
    by_cases hx : x∈R
    · simp only [entry,Set.indicator_of_mem hx,←mul_sum]
      exact mul_le_mul_of_nonneg_left (dom x) (nz x)
    · simp [entry,Set.indicator,hx]
  have swap (S : Finset s) :
      ∑'x,∑i∈S,entry (h i) x=∑i∈S,∑'x,entry (h i) x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S fresh ih =>
      simp only [sum_insert fresh]
      rw [(ss _ (bh i)).tsum_add (summable_sum (s:=S) (fun j _=>ss _ (bh j))),ih]
  have sumBound := (ss _ bounded).tsum_le_tsum le (summable_sum (s:=univ) (fun i _=>ss _ (bh i)))
  rw [swap] at sumBound
  unfold FibreWeights.conditioned
  rw [←sum_div]
  apply div_le_div_of_nonneg_right sumBound
  exact tsum_nonneg (fun x=>mul_nonneg (nz x) (by by_cases h : x∈R <;> simp [Set.indicator,h]))

theorem bounded {ι : Type*} [Fintype ι] (g : System ι (d+1)) (cop : ∀i,g.modulus.Coprime (T.prime i))
    (j σ : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d+1≤j)
    (w : ℤ→ℝ) (M : ℝ) (M0 : (points σ j).card≤M) (M1 : M≤6*(radius σ j:ℝ))
    (nz : ∀a∈points σ j,0≤w a)
    (rounds : ∀a∈points σ j,0≤gaussian σ a-w a ∧ gaussian σ a-w a≤precision j)
    (flat : 2≤(σ:ℝ)/g.modulus) (width : log (1024*(((d+1:ℕ):ℝ)+1))≤Real.pi*((σ:ℝ)/g.modulus)^2)
    (imax : (g.index:ℝ)≤exp ((j:ℝ)^2)) :
    let Q := vector (draw (points σ j) w M (j^24)) (d+1)
    let support := accepts id g.event
    let den := Q (mask support (fun _=>1))
    0<den ∧ Q (mask support (read id (any T)))/den ≤
      (∑i,6*(1/(T.prime i:ℝ)+(g.modulus:ℝ)/σ))+exp (-((j:ℝ)^9)) := by
  intro Q support den
  have mz : 0<(g.modulus:ℝ) := Nat.cast_pos.mpr g.modPos
  have ms : (g.modulus:ℝ)≤σ := by linarith only [(le_div_iff₀ mz).mp flat,mz]
  have sr : 1≤(σ:ℝ) := by exact_mod_cast sp
  have pos : 0<mass (σ:ℝ) g.solutions :=
    (one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr g.idxPos))).trans_le (g.mass sr flat width).1
  have each (i : s) : FibreWeights.conditioned (raw (σ:ℝ)) id g.event (term T i)≤
      6*(1/(T.prime i:ℝ)+(g.modulus:ℝ)/σ) := by
    letI : NeZero (T.prime i) := ⟨(T.pos i).ne'⟩
    exact PhysicalGuardCoordinate.ideal (T.coordinate i) (cop i) (T.cut i) g.modPos (T.pos i) ms g.solutions pos
  have whole := (subadd (raw (σ:ℝ)) (CoefficientLaw.summable sr) (fun _=>(exp_pos _).le) g.event (any T)
    (term T) (bounds T) (fun i x=>between (T.cut i) _) (dominated T)).trans (sum_le_sum (fun i _=>each i))
  have b := g.conditional j σ jl sp dj w M M0 M1 nz rounds flat width imax (any T) (bounds T)
  have delta:=(abs_le.mp b.2).2
  change Q (mask support (read id (any T)))/den-FibreWeights.conditioned (raw (σ:ℝ)) id g.event (any T)≤_ at delta
  exact ⟨b.1,by linarith only [delta,whole]⟩
end PhysicalGuardUnion
