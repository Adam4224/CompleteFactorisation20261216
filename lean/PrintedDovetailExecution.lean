module

public import PrintedDovetailRound

@[expose] public section

/-! Astra 6.2. Across rounds the fallback position is carried forward,
while each program slot starts afresh on the next available coins. -/
namespace PrintedDovetailExecution
open FairStoppedSuffix FairStoppedSuffix.Reader PrintedDovetailRound PersistentTrialDivision

variable {N : ℕ}
abbrev Slots (N : ℕ) := ℕ→ℕ→Reader (Option (Factor N))
abbrev Return (N : ℕ) := Option (Factor N) × ℕ
def cost (a : Return N) : ℝ := a.2

def next (N m : ℕ) (s : Progress) := (fallback N (2^m) s).2

def run (slots : Slots N) (budget : ℕ→ℕ) : ℕ→ℕ→Progress→Reader (Return N)
  | 0,_,_ => .done (none,0)
  | k+1,m,s => (round N m (slots m) s).bind fun a=>match a with
    | some d => .done (some d,budget m)
    | none => (run slots budget k (m+1) (next N m s)).bind fun z=>.done (z.1,budget m+z.2)

theorem expense (slots : Slots N) (budget : ℕ→ℕ) (k m : ℕ) (s : Progress) :
    (run slots budget (k+1) m s).mean cost=(budget m:ℝ)+
      (round N m (slots m) s).mean miss*(run slots budget k (m+1) (next N m s)).mean cost := by
  rw [run,mean_bind]
  let r := run slots budget k (m+1) (next N m s)
  have eq (a : Option (Factor N)) :
      (match a with
      | some d=>Reader.done (some d,budget m)
      | none=>r.bind (fun z=>.done (z.1,budget m+z.2))).mean cost=(budget m:ℝ)+miss a*r.mean cost := by
    cases a with
    | some d => simp [mean,cost,miss]
    | none =>
      simp only [mean_bind,mean,cost,Nat.cast_add,miss,Option.isSome_none,Bool.false_eq_true,if_false,one_mul]
      rw [mean_add,mean_const]
      rfl
  simp_rw [←show run slots budget k (m+1) (next N m s)=r from rfl] at eq
  simp_rw [eq]
  rw [mean_add,mean_const,mean_mul]

def lost (a : Return N) := miss a.1

theorem failure (slots : Slots N) (budget : ℕ→ℕ) (k m : ℕ) (s : Progress) :
    (run slots budget (k+1) m s).mean lost =
      (round N m (slots m) s).mean miss*(run slots budget k (m+1) (next N m s)).mean lost := by
  rw [run,mean_bind,←mean_mul]
  congr 1
  funext a
  cases a <;> simp [lost,miss,mean,mean_bind]
  rfl

noncomputable def remaining (slots : Slots N) (budget : ℕ→ℕ) : ℕ→ℕ→Progress→ℝ
  | 0,_,_=>0
  | k+1,m,s=>(budget m:ℝ)+(round N m (slots m) s).mean miss*remaining slots budget k (m+1) (next N m s)

theorem exact_cost (slots : Slots N) (budget : ℕ→ℕ) (k m : ℕ) (s : Progress) :
    (run slots budget k m s).mean cost=remaining slots budget k m s := by
  induction k generalizing m s with
  | zero => simp [run,remaining,mean,cost]
  | succ k ih => rw [expense,ih,remaining]

theorem at_most (slots : Slots N) (budget : ℕ→ℕ) (k m : ℕ) (s : Progress) {bound : ℝ}
    (nonneg : 0≤bound) (bad : ∀t,m≤t → ∀s',(round N t (slots t) s').mean miss≤bound) :
    (run slots budget k m s).mean cost ≤ ∑ i∈Finset.range k,bound^i*(budget (m+i):ℝ) := by
  induction k generalizing m s with
  | zero => simp [run,mean,cost]
  | succ k ih =>
    rw [expense,Finset.sum_range_succ']
    have upper := ih (m+1) (next N m s) (fun t ht=>bad t (by omega))
    have positive : 0≤(run slots budget k (m+1) (next N m s)).mean cost := by
      rw [←mean_const (run slots budget k (m+1) (next N m s)) 0]
      exact mean_mono _ (fun z=>Nat.cast_nonneg z.2)
    have price := mul_le_mul (bad m le_rfl s) upper positive nonneg
    simp only [pow_zero,one_mul,Nat.add_zero]
    rw [Finset.mul_sum] at price
    convert add_le_add_right price (budget m:ℝ) using 1
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
    have ix : m+(i+1)=m+1+i := by omega
    rw [ix,mul_assoc]

end PrintedDovetailExecution
set_option linter.hashCommand false in
#print axioms PrintedDovetailExecution.at_most
