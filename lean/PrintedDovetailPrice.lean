module

public import PrintedDovetailExecution

@[expose] public section

/-! Astra 6.2. Sum the actual costs of the uniform machine rounds.
All sufficiently late slots of just one fixed program suffice. -/
noncomputable section
namespace PrintedDovetailPrice
open FairStoppedSuffix FairStoppedSuffix.Reader PrintedDovetailRound PrintedDovetailExecution
open PersistentTrialDivision
open scoped BigOperators

def budget (bits s m : ℕ) := 2^m*(1+bits+m)^s
def tail (s i : ℕ) : ℝ := (1/2:ℝ)^i*(1+(i:ℝ))^s

theorem converges (s : ℕ) : Summable (tail s) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one s (r:=(1/2:ℝ)) (by norm_num)
  have sh := (summable_nat_add_iff 1).mpr h
  convert sh.mul_left 2 using 1
  funext i
  simp only [tail,Nat.cast_add,Nat.cast_one,pow_succ]
  rw [add_comm (i:ℝ) 1]
  ring

theorem term (n s m i : ℕ) :
    (1/4:ℝ)^i*(budget n s (m+i):ℝ) ≤ (budget n s m:ℝ)*tail s i := by
  simp only [budget,tail,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_add]
  have room : 1+(n:ℝ)+(m+i)≤(1+n+m)*(1+i) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (Nat.cast_nonneg i : (0:ℝ)≤ i),
      mul_nonneg (Nat.cast_nonneg m : (0:ℝ)≤m) (Nat.cast_nonneg i : (0:ℝ)≤ i)]
  have powRoom := pow_le_pow_left₀ (by positivity) room s
  rw [mul_pow] at powRoom
  have hh := mul_le_mul_of_nonneg_left powRoom (show 0≤(1/4:ℝ)^i*(2^m*2^i) by positivity)
  have eq : (1/4:ℝ)^i*2^i=(1/2:ℝ)^i := by rw [←mul_pow]; norm_num
  calc
    _ = ((1/4:ℝ)^i*(2^m*2^i))*(1+n+(m+i:ℝ))^s := by ring
    _ ≤ _ := hh
    _ = _ := by linear_combination (2:ℝ)^m*(1+n+m)^s*(1+i)^s*eq

theorem late {N : ℕ} (slots : Slots N) (n s k m j : ℕ) (pos : 0<j) (le : j≤m)
    (published : ∀v,m≤v → (slots v j).mean miss≤1/4) (state : Progress) :
    (run slots (budget n s) k m state).mean cost ≤ (budget n s m:ℝ)*(∑' i,tail s i) := by
  have h := at_most slots (budget n s) k m state (bound:=(1/4:ℝ)) (by norm_num)
    (fun v hv st=>(round_miss N v (slots v) st pos (le.trans hv)).trans (published v hv))
  apply h.trans
  apply (Finset.sum_le_sum (fun i _=>term n s m i)).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun i _=>by unfold tail;positivity) (converges s)) (Nat.cast_nonneg _)

theorem split_at {N : ℕ} (slots : Slots N) (b : ℕ→ℕ) (a k m : ℕ) (state : Progress) {B : ℝ}
    (after : ∀st,(run slots b k (m+a) st).mean cost≤B) :
    (run slots b (a+k) m state).mean cost ≤ (∑i∈Finset.range a,(b (m+i):ℝ))+B := by
  induction a generalizing m state with
  | zero => simpa only [Nat.zero_add,Nat.add_zero,Finset.range_zero,Finset.sum_empty,zero_add] using after state
  | succ a ih =>
    rw [Nat.succ_add,expense,Finset.sum_range_succ']
    have re : m+1+a=m+(a+1) := by omega
    have up := ih (m+1) (next N m state) (by simpa only [re] using after)
    have low : 0≤(run slots b (a+k) (m+1) (next N m state)).mean cost := by
      rw [←mean_const (run slots b (a+k) (m+1) (next N m state)) 0]
      exact mean_mono _ (fun z=>Nat.cast_nonneg z.2)
    have x:=mul_le_mul_of_nonneg_right (bounds (round N m (slots m) state)).2 low
    rw [one_mul] at x
    have eq : (fun i:ℕ=>(b (m+(i+1)):ℝ))=(fun i=>(b (m+1+i):ℝ)) := by
      funext i; exact congrArg (fun t=>(b t:ℝ)) (by omega)
    rw [eq]
    simp only [Nat.add_zero]
    linarith only [up,x]

theorem power_sum (m : ℕ) : (∑i∈Finset.range m,(2:ℝ)^i)+1=2^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,pow_succ]; linarith only [ih]

theorem early (n s m : ℕ) :
    (∑i∈Finset.range m,(budget n s (1+i):ℝ))≤(budget n s (1+m):ℝ) := by
  have parts (i : ℕ) (hi : i∈Finset.range m) :
      (budget n s (1+i):ℝ)≤2^i*(2*(1+n+(1+m):ℝ)^s) := by
    have small : (1+n+(1+i):ℝ)≤1+n+(1+m) := by have h:=(Finset.mem_range.mp hi).le;exact_mod_cast (by omega : 1+n+(1+i)≤1+n+(1+m))
    have pow := pow_le_pow_left₀ (by positivity) small s
    simp only [budget,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,pow_add,pow_one]
    nlinarith only [mul_le_mul_of_nonneg_left pow (show 0≤(2:ℝ)^i by positivity)]
  apply (Finset.sum_le_sum parts).trans
  rw [←Finset.sum_mul]
  have bd : (∑i∈Finset.range m,(2:ℝ)^i)≤2^m := by linarith only [power_sum m]
  have price := mul_le_mul_of_nonneg_right bd (show 0≤2*(1+n+(1+m):ℝ)^s by positivity)
  simp only [budget,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,pow_add,pow_one]
  convert price using 1
  ring

theorem full {N : ℕ} (slots : Slots N) (n s k a j : ℕ) (pos : 0<j) (le : j≤1+a)
    (published : ∀v,1+a≤v → (slots v j).mean miss≤1/4) :
    (run slots (budget n s) (a+k) 1 (.searching 2)).mean cost ≤
      (budget n s (1+a):ℝ)*(1+∑' i,tail s i) := by
  have h:=split_at slots (budget n s) a k 1 (.searching 2) (fun st=>late slots n s k (1+a) j pos le published st)
  have pre:=early n s a
  linarith only [h,pre]

end PrintedDovetailPrice
set_option linter.hashCommand false in
#print axioms PrintedDovetailPrice.full
