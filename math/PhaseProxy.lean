module

public import UniformPattern

@[expose] public section

/-! Astra 6.2. Transfer of the nonnegative clipped scalar proxy into a
specified shared-determinant phase of the physical interval. -/
namespace PhaseProxy
open Finset PatternArithmetic PatternFrequency ProgressionSieve DeterminantExceptions UniformPattern
open scoped Classical BigOperators

def scores (Q U : ℕ) := Q.divisors.filter (·≤U)

noncomputable def model (m a Q U : ℕ) (v : ℕ → ℝ) :=
  ∑ s∈scores Q U,v s*phaseDensity m a Q s

theorem sameModel (m a b Q U : ℕ) (v : ℕ → ℝ) (h : a.gcd m=b.gcd m) :
    model m a Q U v=model m b Q U v :=
  sum_congr rfl fun s _ => by rw [invariant m a b Q s h]

theorem histogram (x len m a Q U : ℕ) (qp : 0<Q) (v : ℕ → ℝ) (support : ∀s,U<s → v s=0) :
    (∑ n∈progression x len m a,v (n.gcd Q)) =
      ∑ s∈scores Q U,v s*((withContent x len m a Q s).card:ℝ) := by
  let o := progression x len m a
  have maps (n) (_hn : n∈o) : n.gcd Q∈Q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,qp.ne'⟩
  rw [← sum_fiberwise_of_maps_to maps (fun n => v (n.gcd Q))]
  calc
    _ = ∑ s∈Q.divisors,v s*((withContent x len m a Q s).card:ℝ) := by
      apply sum_congr rfl
      intro s _
      change (∑ n∈withContent x len m a Q s,v (n.gcd Q))=_
      calc
        _ = ∑ _n∈withContent x len m a Q s,v s := sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro s hq notin
      have bigger : U<s := by
        by_contra! le
        exact notin (mem_filter.mpr ⟨hq,le⟩)
      rw [support s bigger,zero_mul]

theorem modelNonnegative (m a Q U : ℕ) (v : ℕ → ℝ) (pos : ∀s,0≤v s) :
    0≤model m a Q U v := by
  apply sum_nonneg
  intro s _
  apply mul_nonneg (pos s)
  dsimp only [phaseDensity]
  split
  · exact mul_nonneg (by positivity) (densityPositive _ (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).le
  · exact le_rfl

theorem raw (x len m a z h U k : ℕ) (mp : 0<m) (lp : 0<len)
    (v : ℕ → ℝ) (pos : ∀s,0≤v s) (support : ∀s,U<s → v s=0)
    {τ L : ℝ} (tp : 0<τ) (ts : τ≤1/2) (sc : τ*Real.log (2*(z:ℝ))≤L) :
    let Q := modulus z h
    let nominal := (len:ℝ)/m*model m a Q U v
    |(∑ n∈progression x len m a,v (n.gcd Q))-nominal|≤nominal*UniformPattern.error z k m U len τ L := by
  intro Q nominal
  let E := UniformPattern.error z k m U len τ L
  let C (s) := ((withContent x len m a Q s).card:ℝ)
  let μ (s) := (len:ℝ)/m*phaseDensity m a Q s
  have nom : nominal=∑ s∈scores Q U,v s*μ s := by
    dsimp only [nominal,model,μ]; rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [histogram x len m a Q U (modulusPos z h) v support,nom,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s hs
  obtain ⟨hd,small⟩ := mem_filter.mp hs
  have h := UniformPattern.full x len m a z h s U k mp lp (Nat.mem_divisors.mp hd).1 small tp ts sc
  change |v s*C s-v s*μ s|≤v s*μ s*E
  rw [← mul_sub,abs_mul,abs_of_nonneg (pos s),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pos s)

/-- Normalising a phase by its actual number of integers. The input 'one'
is the endpoint discrepancy supplied by counting a full period. -/
theorem centered {total nominal size M η δ : ℝ} (np : 0<nominal) (mz : 0≤M)
    (ep : 0≤η) (dp : 0≤δ) (ds : δ≤1/2)
    (count : |total-nominal*M|≤nominal*M*η) (one : |size-nominal|≤nominal*δ) :
    |total-size*M|≤size*(2*(η+δ)*M) ∧ 0<size := by
  have lower := (abs_le.mp one).1
  have half : nominal/2≤size := by nlinarith only [lower,mul_le_mul_of_nonneg_left ds np.le]
  have triangle := abs_sub_le total (nominal*M) (size*M)
  rw [← sub_mul,abs_mul,abs_of_nonneg mz,abs_sub_comm nominal size] at triangle
  have err := mul_le_mul_of_nonneg_right one mz
  have step : |total-size*M|≤nominal*((η+δ)*M) := by nlinarith only [count,err,triangle]
  have mul := mul_le_mul_of_nonneg_right (show nominal≤2*size by linarith) (mul_nonneg (add_nonneg ep dp) mz)
  exact ⟨step.trans (by nlinarith only [mul]),by linarith⟩

theorem perPhase (x len m a z h U k : ℕ) (mp : 0<m) (wide : 2*m≤len)
    (v : ℕ → ℝ) (pos : ∀s,0≤v s) (support : ∀s,U<s → v s=0)
    {τ L : ℝ} (tp : 0<τ) (ts : τ≤1/2) (sc : τ*Real.log (2*(z:ℝ))≤L) :
    let Q := modulus z h
    let o := progression x len m a
    let M := model m a Q U v
    let ε := 2*(UniformPattern.error z k m U len τ L+(m:ℝ)/len)
    |∑ n∈o, (v (n.gcd Q)-M)|≤(o.card:ℝ)*(ε*M) ∧ 0<(o.card:ℝ) := by
  intro Q o M ε
  let nom := (len:ℝ)/m
  let η := UniformPattern.error z k m U len τ L
  have lp : 0<len := by omega
  have rp : 0<(len:ℝ) := by exact_mod_cast lp
  have cp : 0<(m:ℝ) := by exact_mod_cast mp
  have eta : 0≤η := by
    have h0 := UniformPattern.costs z ∅ (empty_subset _) tp ts sc
    have lg : 0≤Real.log (cap τ L) := by simpa only [sum_empty] using h0.2.1
    have cap0 : 0≤cap τ L := by dsimp only [cap]; positivity
    dsimp only [η,UniformPattern.error]
    positivity
  have delta : (m:ℝ)/len≤1/2 := (div_le_iff₀ rp).mpr (by
    have w : (2:ℝ)*m≤len := by exact_mod_cast wide
    linarith)
  have one := phaseError x len m a mp
  have cd : nom*((m:ℝ)/len)=1 := by dsimp only [nom]; field_simp [rp.ne',cp.ne']
  have h := centered (size:=(o.card:ℝ)) (div_pos rp cp) (modelNonnegative m a Q U v pos) eta (div_nonneg cp.le rp.le) delta
    (raw x len m a z h U k mp lp v pos support tp ts sc) (by rw [show (len:ℝ)/m*((m:ℝ)/len)=1 from cd];exact one)
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul] using h

end PhaseProxy
#print axioms PhaseProxy.histogram
#print axioms PhaseProxy.raw
#print axioms PhaseProxy.perPhase
