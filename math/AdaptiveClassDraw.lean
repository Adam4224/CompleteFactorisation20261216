module

public import BoundedClassDraw

@[expose] public section

/-! Astra 6.2. Preserve the probability of any stopped event depending
on as many as R completed classes and on intervening fresh fair bits.
The continuation can depend on every previously exposed answer. -/
noncomputable section
namespace AdaptiveClassDraw
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorProduct FairCursorLaw
open scoped BigOperators Classical

inductive Plan (α : Type) : ℕ→Type
  | stop {n} (success : Bool) : Plan α n
  | flip {n} (left right : Plan α n) : Plan α n
  | ask {n} (next : α→Plan α n) : Plan α (n+1)

def score (b : Bool) : ℝ := if b then 1 else 0

def physical (r : Reader (Option α)) : {n : ℕ}→Plan α n→Reader Bool
  | _,.stop b=>.done b
  | _,.flip l u=>.draw (physical r l) (physical r u)
  | _,.ask f=>r.bind fun z=>z.elim (.done false) (fun x=>physical r (f x))

def ideal [Fintype α] : {n : ℕ}→Plan α n→ℝ
  | _,.stop b=>score b
  | _,.flip l u=>(ideal l+ideal u)/2
  | _,.ask f=>(∑x,ideal (f x))/(Fintype.card α:ℝ)

theorem nonneg [Fintype α] {n : ℕ} (p : Plan α n) : 0≤ ideal p := by
  induction p with
  | stop b=>cases b <;> norm_num [ideal,score]
  | flip l u hl hu=>exact div_nonneg (add_nonneg hl hu) (by norm_num)
  | ask f ih=>exact div_nonneg (Finset.sum_nonneg (fun x _=>ih x)) (Nat.cast_nonneg _)

theorem integrate [Fintype α] (r : Reader (Option α)) (val : α→ℝ) :
    r.mean (fun z=>z.elim 0 val)=∑x:α,r.mean (hit x)*val x := by
  simp_rw [←mean_mul]
  rw [←CappedIntervalSupport.sum_mean];congr 1;funext z
  cases z <;> simp [hit]

theorem lower [Fintype α] (r : Reader (Option α)) (l : ℝ) (lo : 0≤l) (hi : l≤1)
    (atom : ∀x : α,l/(Fintype.card α:ℝ)≤r.mean (hit x)) {n : ℕ} (p : Plan α n) :
    l^n*ideal p≤(physical r p).mean score := by
  induction p with
  | @stop n b=>
    change l^n*score b≤score b
    exact mul_le_of_le_one_left (by cases b <;> norm_num [score]) (pow_le_one₀ (n := n) lo hi)
  | flip lft rgt hl hu=>
    change l^_ *((ideal lft+ideal rgt)/2)≤(_+_)/2
    rw [←mul_div_assoc,mul_add]
    exact div_le_div_of_nonneg_right (add_le_add hl hu) (by norm_num)
  | @ask n f ih=>
    let val:=fun x=>(physical r (f x)).mean score
    have eq : (physical r (.ask f)).mean score=∑x:α,r.mean (hit x)*val x := by
      rw [physical,mean_bind,←integrate];congr 1;funext z;cases z <;> rfl
    rw [eq]
    have all:=Finset.sum_le_sum fun (x:α) (_ : x∈Finset.univ)=>mul_le_mul (atom x) (ih x)
      (mul_nonneg (pow_nonneg lo _) (nonneg (f x))) ((div_nonneg lo (Nat.cast_nonneg _)).trans (atom x))
    refine le_trans (le_of_eq ?_) all
    change l^(n+1)*((∑x,ideal (f x))/(Fintype.card α:ℝ))=_
    simp_rw [←mul_assoc,←Finset.mul_sum]
    rw [pow_succ];ring

end AdaptiveClassDraw
set_option linter.hashCommand false in
#print axioms AdaptiveClassDraw.lower
