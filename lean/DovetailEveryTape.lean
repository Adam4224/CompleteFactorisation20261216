module

public import PrintedDovetailExecution

@[expose] public section

/-! Astra 6.2. The same priced dovetail succeeds on every sufficiently
long word because its trial-division state persists across rounds. -/
namespace DovetailEveryTape
open FairStoppedSuffix FairStoppedSuffix.Reader PrintedDovetailRound PrintedDovetailExecution PersistentTrialDivision

def total : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,m => 2^m+total k (m+1)

theorem finalPower (k m : ℕ) : 2^(m+k)≤total (k+1) m := by
  induction k generalizing m with
  | zero => simp [total]
  | succ k ih =>
    have h := ih (m+1)
    have eq : m+(k+1)=m+1+k := by omega
    rw [eq,total]
    exact h.trans (Nat.le_add_left _ _)

theorem zero_miss {N : ℕ} (slots : Slots N) (price : ℕ→ℕ) (k m : ℕ) (st : Progress)
    {d : ℕ} (proper : KalaiCompositeHalving.proper N d)
    (found : scan N (total k m) st=.found d) (live : 0<k) :
    (run slots price k m st).mean lost=0 := by
  induction k generalizing m st with
  | zero => omega
  | succ k ih =>
    rw [PrintedDovetailExecution.failure]
    simp only [total,resume] at found
    cases f : scan N (2^m) st with
    | found t =>
      rw [f,hold] at found
      injection found with eq
      subst t
      have out : (fallback N (2^m) st).1=some ⟨d,proper⟩ := by
        have good : 1<d ∧ d<N ∧ d∣N := proper
        simp only [fallback,f,dif_pos good]
      rw [PrintedDovetailRound.round,first_miss,out]
      simp [miss,mean]
    | searching a =>
      rw [f] at found
      cases k with
      | zero => simp [total,scan] at found
      | succ k =>
        have go : next N m st=.searching a := by simp [next,fallback,f]
        rw [go,ih _ _ found (by omega),mul_zero]

theorem no_miss {N : ℕ} (large : 1<N) (composite : ¬N.Prime) (slots : Slots N)
    (price : ℕ→ℕ) : (run slots price (N.size+1) 1 (.searching 2)).mean lost=0 := by
  have upper := finalPower N.size 1
  have h : N<2^N.size := Nat.lt_size_self N
  have room : N≤total (N.size+1) 1+2 := by
    rw [show 1+N.size=N.size+1 from by omega,pow_succ] at upper
    omega
  obtain ⟨d,out,hp⟩ := completes large composite room
  exact zero_miss slots price _ _ _ hp out (by omega)

theorem everywhere {N : ℕ} (r : Reader (Return N)) (all : r.mean lost=0) (bits tail : List Bool)
    (out : Return N) (seen : r.read bits=some (out,tail)) : out.1.isSome=true := by
  have nonneg (t : Reader (Return N)) : 0≤t.mean lost := by
    rw [←mean_const t 0]
    apply mean_mono
    intro x
    simp only [lost,miss]
    split <;> norm_num
  induction r generalizing bits with
  | done z =>
    simp only [Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
    obtain ⟨rfl,rfl⟩:=seen
    cases val : z.1 <;> simp_all [mean,lost,miss]
  | draw l r il ir =>
    simp only [mean] at all
    have hl := nonneg l
    have hr := nonneg r
    cases bits with
    | nil => contradiction
    | cons b bits =>
      cases b with
      | false => exact il (by linarith) _ seen
      | true => exact ir (by linarith) _ seen

theorem all_tapes {N : ℕ} (large : 1<N) (composite : ¬N.Prime) (slots : Slots N)
    (price : ℕ→ℕ) (bits tail : List Bool) (out : Return N)
    (seen : (run slots price (N.size+1) 1 (.searching 2)).read bits=some (out,tail)) :
    out.1.isSome=true := everywhere _ (no_miss large composite slots price) _ _ _ seen

end DovetailEveryTape
set_option linter.hashCommand false in
#print axioms DovetailEveryTape.all_tapes
