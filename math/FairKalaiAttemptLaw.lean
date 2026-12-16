module

public import FairKalaiChain

@[expose] public section

/-! Astra 6.2. Each successfully completed integer history has the
actual product mass of its fair bit cylinders, including repeated
prime visits. The weight identity holds for every payoff vanishing
on abort, without conditioning on completion. -/
noncomputable section
namespace FairKalaiAttemptLaw
open Finset FairStoppedSuffix FairStoppedSuffix.Reader FairKalaiChain KalaiPhysicalFactored KalaiFactoredBits
open scoped BigOperators Classical Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

def mass (M b t a m : ℕ) (pay : Option (List ℕ)→ℝ) :=
  ∑h : History t m,cappedBitHistoryMass b t m h*pay (execute M t a m h)

theorem exact_mean (M b t a m : ℕ) (pos : 0<m) (pay : Option (List ℕ)→ℝ) (abort : pay none=0) :
    (chain M b t a m).mean pay=mass M b t a m pay := by
  induction t generalizing a m pay with
  | zero =>
    change pay none=∑h : Empty,_
    rw [Fintype.sum_empty,abort]
  | succ t ih =>
    by_cases ha : a≤M
    · let branch := fun k : ℕ=>if k=0 then Reader.done (some ([] : List ℕ)) else
        if (k+1).Prime then
          if a*(k+1)≤M then (chain M b t (a*(k+1)) (k+1)).bind (fun z=>.done (z.map (List.cons (k+1))))
          else .done none
        else chain M b t a (k+1)
      let K : Option ℕ→Reader (Option (List ℕ)) := fun z=>z.elim (.done none) branch
      have step : chain M b (t+1) a m=(FairKalaiIndex.choose m b).bind K := by
        rw [chain,if_pos ha]
        congr 1
        funext c
        cases c <;> rfl
      rw [step,mean_bind,FairKalaiIndex.law m pos b, sumIndices m pos]
      change cappedIndexMass m b*((branch 0).mean pay+∑j : Next m,(branch (j.val-1)).mean pay)+
        KalaiExactCoin.reject m^b*pay none=
        ∑ h : Unit ⊕ (Σ j : Next m,History t j.val),_
      rw [abort,mul_zero,add_zero]
      conv_rhs => rw [Fintype.sum_sum_type,Fintype.sum_unique,←Finset.univ_sigma_univ,Finset.sum_sigma]
      have head : (branch 0).mean pay=pay (some []) := by simp [branch,mean]
      rw [head,mul_add,Finset.mul_sum]
      congr 1
      · simp only [cappedBitHistoryMass,execute,if_pos ha]
      · apply Finset.sum_congr rfl
        intro j _
        have hz:=Finset.mem_Icc.mp j.property
        have jp : 0<j.val := by omega
        have j0 : j.val-1≠0 := by omega
        have j1 : j.val-1+1=j.val := by omega
        simp only [branch,if_neg j0,j1,cappedBitHistoryMass,execute,if_pos ha,mul_assoc,←Finset.mul_sum]
        by_cases prime : j.val.Prime
        · by_cases room : a*j.val≤M
          · simp only [if_pos prime,if_pos room,mean_bind,mean]
            rw [ih _ j.val jp (fun z=>pay (z.map (List.cons j.val))) abort]
            rfl
          · simp [prime,room,mean,abort]
        · simp only [if_neg prime,ih _ j.val jp pay abort,mass]
    · rw [chain,if_neg ha,mean,abort]
      unfold mass
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro h _
      change Unit ⊕ (Σ j : Next m,History t j.val) at h
      rcases h with _ | ⟨_,_⟩ <;> simp [execute,ha,abort]

theorem original (M b t a m k : ℕ) (pos : 0<m) :
    (chain M b t a m).mean (fun z=>if returnsProduct k z then 1 else 0)=cappedBitAttemptMass b t M a m k := by
  rw [exact_mean _ _ _ _ _ pos _ (by simp [returnsProduct])]
  unfold mass cappedBitAttemptMass
  apply Finset.sum_congr rfl
  intro h _
  by_cases ok : returnsProduct k (execute M t a m h) <;> simp [ok]

theorem limit (M t a m k : ℕ) (pos : 0<m) :
    Filter.Tendsto (fun b=>(chain M b t a m).mean (fun z=>if returnsProduct k z then 1 else 0))
      Filter.atTop (𝓝 (KalaiCappedDraw.attempt t M a m k)) := by
  simpa only [original M _ t a m k pos] using capped_attempt_converges t M a m k pos

end FairKalaiAttemptLaw
set_option linter.hashCommand false in
#print axioms FairKalaiAttemptLaw.original
