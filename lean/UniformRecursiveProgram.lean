module

public import RecursiveDovetailPrice
public import FixedProgramDovetail
public import BitFairLeaves

@[expose] public section

/-! Astra 6.2. A single recursive program uses the same finite
round horizon on every input and every random tape. The threshold
belonging to a particular efficient schedule enters only its proof. -/
namespace UniformRecursiveProgram
open FairStoppedSuffix FairStoppedSuffix.Reader PrintedDovetailRound PrintedDovetailExecution
open PrintedDovetailPrice FixedProgramDovetail RecursiveDovetailPrice VerifiedFactorTree
open FairRestartDeadline

theorem sure {N : ℕ} (r : Reader (Return N)) (zero : r.mean lost=0) :
    Every (fun z=>z.1.isSome=true) r := by
  have pos (t : Reader (Return N)) : 0≤t.mean lost := by
    rw [←mean_const t 0]
    apply mean_mono
    intro x;unfold lost miss;split <;>norm_num
  induction r with
  | done x => cases h : x.1 <;> simp_all [Every,mean,lost,miss]
  | draw l r il ir =>
    simp only [mean] at zero
    exact ⟨il (by linarith only [pos r,pos l,zero]),ir (by linarith only [pos r,pos l,zero])⟩

def splitter (slots : (N : ℕ)→Slots N) (s N : ℕ) : Reader (Return N) :=
  run (slots N) (budget N.size s) (N.size+1) 1 (.searching 2)

theorem guaranteed (slots : (N : ℕ)→Slots N) (s N : ℕ) (lo : 1<N) (comp : ¬N.Prime) :
    Every (fun z=>z.1.isSome=true) (splitter slots s N) :=
  sure _ (DovetailEveryTape.no_miss lo comp _ _)

def Valid (N : ℕ) (a : Answer) : Prop :=
  ∃ t,a.1=some t ∧ t.primes.prod=N ∧ ∀p∈t.primes,p.Prime

theorem all_factors (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (slots : (N : ℕ)→Slots N) (s : ℕ) (gate : ℕ→ℕ) (fuel N : ℕ) (lo : 1<N)
    (room : N.size≤fuel) :
    Every (Valid N) (RecursiveDovetailPrice.execute (splitter slots s) gate fuel N) := by
  have leaf {n : ℕ} (ok : NativeLiteralPrimeTest.test n=true) : Valid n (some (.leaf n),gate n) := by
    refine ⟨_,rfl,by simp [Tree.primes],?_⟩
    simpa [Tree.primes] using (NativeLiteralPrimeTest.correct rh grh n).mp ok
  induction fuel generalizing N with
  | zero => have h:=Nat.size_pos.mpr (by omega : 0<N);omega
  | succ k ih =>
    cases h : NativeLiteralPrimeTest.test N with
    | true => simpa only [RecursiveDovetailPrice.execute,h,if_true,Every] using leaf h
    | false =>
      have comp : ¬N.Prime := fun p=>by simpa [h] using (NativeLiteralPrimeTest.correct rh grh N).mpr p
      simp only [RecursiveDovetailPrice.execute,h,Bool.false_eq_true,if_false]
      apply bind_all _ _ (guaranteed slots s N lo comp)
      intro x hx
      cases ret : x.1 with
      | none => simp [ret] at hx
      | some d =>
        obtain ⟨large,dl,dr⟩:=child_bounds d.property
        unfold children
        apply bind_all _ _ (ih d.val d.property.1 (by omega))
        intro l hl
        apply bind_all _ _ (ih (N/d.val) large (by omega))
        intro r hr
        obtain ⟨a,ea,prodA,pa⟩:=hl
        obtain ⟨b,eb,prodB,pb⟩:=hr
        refine ⟨.node a b,by simp [ea,eb],?_,?_⟩
        · simpa [Tree.primes,List.prod_append,prodA,prodB] using Nat.mul_div_cancel' d.property.2.2
        · intro p hp
          exact (List.mem_append.mp hp).elim (pa p) (pb p)

theorem nonneg {N : ℕ} (r : Reader (Return N)) : 0≤r.mean cost := by
  rw [←mean_const r 0]
  exact mean_mono _ (fun x=>Nat.cast_nonneg x.2)

theorem longer {N : ℕ} (slots : Slots N) (b : ℕ→ℕ) (k t m : ℕ) (st : PersistentTrialDivision.Progress) :
    (run slots b k m st).mean cost≤(run slots b (k+t) m st).mean cost := by
  induction k generalizing m st with
  | zero => simpa only [Nat.zero_add,PrintedDovetailExecution.run,mean,cost,Nat.cast_zero] using nonneg (PrintedDovetailExecution.run slots b t m st)
  | succ k ih =>
    rw [Nat.succ_add,expense,expense]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (m+1) (next N m st)) (bounds _).1) _

theorem split_price {N : ℕ} (programs : ℕ→Epoch (Factor N)) (s j : ℕ) (pos : 0<j)
    (priceCap : ℝ) (base : 1≤priceCap) (works : (programs j).fail<1) (priced : Epoch.price (programs j)≤priceCap) :
    (run (slot programs) (budget N.size s) (N.size+1) 1 (.searching 2)).mean cost ≤
       8*priceCap*2^j*(1+N.size+(j+exponent priceCap):ℝ)^s*(1+∑' i,tail s i) := by
  have h := longer (slot programs) (budget N.size s) (N.size+1) (j+exponent priceCap-1) 1 (.searching 2)
  rw [Nat.add_comm (N.size+1)] at h
  exact h.trans (FixedProgramDovetail.expected programs N.size s j _ pos priceCap base works priced)

end UniformRecursiveProgram
set_option linter.hashCommand false in
#print axioms UniformRecursiveProgram.all_factors
set_option linter.hashCommand false in
#print axioms UniformRecursiveProgram.split_price
