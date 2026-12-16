module

public import FairCursorProduct
public import BitFairLeaves

@[expose] public section

/-! Astra 6.2. The success mass of an actual factored interval trial is
the sum of its numerical atoms, including all possible carried lists. -/
noncomputable section
namespace CappedIntervalSupport
open FairStoppedSuffix FairStoppedSuffix.Reader UniformRecursiveProgram
open FairFactoredInterval KalaiPhysicalFactored
open scoped BigOperators

def under (M a : ℕ) : Option (List ℕ)→Prop
  | none=>True
  | some xs=>a*xs.prod≤M

def inside (lo M : ℕ) : Option (List ℕ)→Prop
  | none=>True
  | some xs=>xs.prod∈Finset.Icc lo M

theorem all_true (r : Reader α) : Every (fun _=>True) r := by
  induction r with
  | done _=>trivial
  | draw _ _ hl hr=>exact ⟨hl,hr⟩

theorem any_bind (r : Reader α) (f : α→Reader β) (P : β→Prop) (h : ∀x,Every P (f x)) :
    Every P (r.bind f) := bind_all r f (all_true r) (fun x _=>h x)

theorem chain_bound (M b t a m : ℕ) : Every (under M a) (FairKalaiChain.chain M b t a m) := by
  induction t generalizing a m with
  | zero=>trivial
  | succ t ih=>
    rw [FairKalaiChain.chain]
    by_cases h : a≤M
    · rw [if_pos h];apply any_bind;intro z
      cases z with
      | none=>trivial
      | some k=>
        by_cases small : k=0
        · simp only [if_pos small,Every,under,List.prod_nil,mul_one];exact h
        · simp only [if_neg small]
          by_cases pr : (k+1).Prime
          · rw [if_pos pr]
            by_cases keep : a*(k+1)≤M
            · rw [if_pos keep]
              apply bind_all _ _ (ih (a*(k+1)) (k+1));intro y hy
              cases y with
              | none=>trivial
              | some xs=>
                simpa only [Every,Option.map,under,List.prod_cons,mul_assoc] using hy
            · rw [if_neg keep];trivial
          · rw [if_neg pr];exact ih _ _
    · rw [if_neg h];trivial

theorem retained (M b t : ℕ) : Every (under M 1) (FairKalaiRetention.retain M b t) := by
  apply bind_all _ _ (chain_bound M b t 1 M)
  intro z hz;cases z with
  | none=>trivial
  | some xs=>
    change Every _ (FairKalaiRetention.thin M b xs)
    unfold FairKalaiRetention.thin
    apply any_bind;intro z;split
    · exact hz
    · trivial

theorem trial_support (lo M b t : ℕ) : Every (inside lo M) (trial lo M b t) := by
  apply bind_all _ _ (retained M b t)
  intro z hz;cases z with
  | none=>trivial
  | some xs=>
    change inside lo M (restrict lo (some xs))
    by_cases h : lo≤xs.prod
    · simp only [restrict,Option.bind_some,if_pos h,inside,Finset.mem_Icc]
      exact ⟨h,by simpa [under] using hz⟩
    · simp [restrict,h,inside]

theorem sum_mean (r : Reader α) (s : Finset ι) (f : ι→α→ℝ) :
    r.mean (fun z=>∑i ∈ s,f i z)=∑i ∈ s,r.mean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [mean_const]
  | @insert i s hi ih=>simp only [Finset.sum_insert hi,mean_add,ih]

theorem on_leaves (r : Reader α) (P : α→Prop) (h : Every P r) (f g : α→ℝ)
    (eq : ∀z,P z→f z=g z) : r.mean f=r.mean g := by
  induction r with
  | done x=>exact eq x h
  | draw l u il iu=>simp only [mean,il h.1,iu h.2]

theorem partition (lo M b t : ℕ) : (trial lo M b t).mean FairCursorProduct.live =
    ∑k ∈ Finset.Icc lo M,(trial lo M b t).mean (hit k) := by
  rw [←sum_mean]
  apply on_leaves _ _ (trial_support lo M b t)
  intro z hz;cases z with
  | none=>simp [FairCursorProduct.live,hit,returnsProduct]
  | some xs=>
    change xs.prod∈Finset.Icc lo M at hz
    simp [FairCursorProduct.live,hit,returnsProduct]
    rw [Finset.sum_eq_single_of_mem xs.prod hz]
    · exact (if_pos rfl).symm
    · intro i _ hi
      exact if_neg (Ne.symm hi)

end CappedIntervalSupport
set_option linter.hashCommand false in
#print axioms CappedIntervalSupport.partition
