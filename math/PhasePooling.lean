module

public import PhaseProxy

@[expose] public section

/-! Astra 6.2. Pool physical phase averages before a second coordinate
is conditioned. The comparison is relative to the actual content mean. -/
namespace PhasePooling
open Finset ProgressionSieve PatternArithmetic PatternFrequency DeterminantExceptions PhaseProxy
open scoped BigOperators Classical

def pool (x len m t : ℕ) := (Ico x (x+len)).filter (fun n => n.gcd m=t)
def phases (m t : ℕ) := (range m).filter (fun r => r.gcd m=t)

theorem within (x len m r t : ℕ) (hr : r∈phases m t) :
    (pool x len m t).filter (fun n => n%m=r)=progression x len m r := by
  obtain ⟨range,content⟩ := mem_filter.mp hr
  have rm : r%m=r := Nat.mod_eq_of_lt (mem_range.mp range)
  ext n
  simp only [pool,progression,mem_filter,and_assoc]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨_,h⟩
    change n%m=r%m
    rw [h,rm]
  · intro e
    exact ⟨e.gcd_eq.trans content,Eq.trans (show n%m=r%m from e) rm⟩

theorem byPhase (x len m t : ℕ) (mp : 0<m) (g : ℕ → ℝ) :
    ∑ r∈phases m t, ∑ n∈progression x len m r,g n = ∑ n∈pool x len m t,g n := by
  have maps (n) (hn : n∈pool x len m t) : n%m∈phases m t :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ mp),(Nat.mod_modEq n m).gcd_eq.trans (mem_filter.mp hn).2⟩
  have eq := sum_fiberwise_of_maps_to maps g
  apply Eq.trans _ eq
  exact sum_congr rfl fun r hr => by rw [within x len m r t hr]

noncomputable def average (o : Finset ℕ) (f : ℕ → ℝ) := (∑ n∈o,f n)/(o.card:ℝ)

theorem normalize (o : Finset ℕ) (f : ℕ → ℝ) (M R : ℝ) (op : 0<(o.card:ℝ))
    (bound : |∑ n∈o,(f n-M)|≤(o.card:ℝ)*R) : |average o f-M|≤R := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at bound
  rw [average,show (∑ n∈o,f n)/(o.card:ℝ)-M=((∑ n∈o,f n)-o.card*M)/o.card by field_simp [op.ne'],
    abs_div,abs_of_pos op,div_le_iff₀ op]
  simpa only [mul_comm (o.card:ℝ) R] using bound

theorem relative {A P M ε : ℝ} (ez : 0≤ε) (small : ε<1)
    (pa : |A-M|≤ε*M) (pp : |P-M|≤ε*M) : |A-P|≤(2*ε/(1-ε))*P := by
  have diff := abs_sub_le A M P
  rw [abs_sub_comm M P] at diff
  have bound : |A-P|≤2*ε*M := by linarith
  have low := (abs_le.mp pp).1
  rw [div_mul_eq_mul_div,le_div_iff₀ (show 0<1-ε by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_right bound (show 0≤1-ε by linarith),mul_le_mul_of_nonneg_left low ez]

/-- Relative single-phase transfer for every nonnegative retained proxy,
uniform in the unit digits. The right-hand mean uses all observed phases
of that gcd content in the original physical interval. -/
theorem proxyTransfer (x len m a z h U k : ℕ) (mp : 0<m) (wide : 2*m≤len)
    (v : ℕ → ℝ) (pos : ∀s,0≤v s) (support : ∀s,U<s → v s=0)
    {τ L : ℝ} (tp : 0<τ) (ts : τ≤1/2) (sc : τ*Real.log (2*(z:ℝ))≤L) :
    let Q := modulus z h
    let f := fun n : ℕ => v (n.gcd Q)
    let ε := 2*(UniformPattern.error z k m U len τ L+(m:ℝ)/len)
    let P := average (pool x len m (a.gcd m)) f
    ε<1 → |average (progression x len m a) f - P|≤(2*ε/(1-ε))*P := by
  intro Q f ε P small
  let M := model m a Q U v
  let t := a.gcd m
  let o := pool x len m t
  let R := ε*M
  have one := perPhase x len m a z h U k mp wide v pos support tp ts sc
  have pp := normalize (progression x len m a) f M R one.2 one.1
  have sector (r) (hr : r∈phases m t) :
      |∑ n∈progression x len m r,(f n-M)| ≤ ((progression x len m r).card:ℝ)*R := by
    have bound := (perPhase x len m r z h U k mp wide v pos support tp ts sc).1
    have eq := sameModel m r a Q U v (mem_filter.mp hr).2
    change |∑ n∈progression x len m r,(f n-model m r Q U v)| ≤
      ((progression x len m r).card:ℝ)*(ε*model m r Q U v) at bound
    rwa [eq] at bound
  have sum := byPhase x len m t mp (fun n => f n-M)
  have card : ∑ r∈phases m t, ((progression x len m r).card:ℝ) = (o.card:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using byPhase x len m t mp (fun _ => 1)
  have mass : |∑ n∈o,(f n-M)|≤(o.card:ℝ)*R := by
    rw [← sum,← card,sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum sector)
  have subset : progression x len m a⊆o := fun n hn =>
    mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.gcd_eq⟩
  have op : 0<(o.card:ℝ) := one.2.trans_le (by exact_mod_cast card_le_card subset)
  have pooled : |P-M|≤R := normalize o f M R op mass
  have ez : 0≤ε := by
    have b := UniformPattern.costs z ∅ (empty_subset _) tp ts sc
    have lg : 0≤Real.log (UniformPattern.cap τ L) := by simpa only [sum_empty] using b.2.1
    have cp : 0≤UniformPattern.cap τ L := by dsimp only [UniformPattern.cap]; positivity
    dsimp only [ε,UniformPattern.error]
    positivity
  exact relative ez small pp pooled

end PhasePooling
#print axioms PhasePooling.byPhase
#print axioms PhasePooling.proxyTransfer
