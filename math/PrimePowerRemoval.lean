module

public import PrimeAbel
public import RoundedPrimePhases
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Astra 6.2. Removal of proper prime powers in the actual twisted
von Mangoldt sum. The bound is uniform over every real frequency. -/
noncomputable section
namespace PrimePowerRemoval
open Finset Complex RoundedPrimePhases ArithmeticFunction
open scoped BigOperators Classical

def powers (n : ℕ) := (Icc 1 n).filter (fun j => IsPrimePow j ∧ ¬ j.Prime)

theorem card (n : ℕ) : (powers n).card≤n.sqrt*(Nat.log 2 n) := by
  let grid := (Icc 1 n.sqrt)×ˢ(Icc 1 (Nat.log 2 n))
  have subset : powers n⊆grid.image (fun v : ℕ×ℕ => v.1^v.2) := by
    intro j hj
    obtain ⟨hj,hp,comp⟩ := mem_filter.mp hj
    obtain ⟨p,k,pr,kp,pk⟩ := (isPrimePow_nat_iff j).mp hp
    have two : 2≤k := by
      by_contra! no
      have ko : k=1 := by omega
      exact comp (by simpa only [←pk,ko,pow_one] using pr)
    have h := (le_of_eq pk).trans (mem_Icc.mp hj).2
    have sq : p≤n.sqrt := Nat.le_sqrt.mpr (by
      simpa only [←pow_two] using (Nat.pow_le_pow_right pr.pos two).trans h)
    have exp := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left pr.two_le k).trans h)
    exact mem_image.mpr ⟨(p,k),mem_product.mpr ⟨mem_Icc.mpr ⟨pr.pos,sq⟩,mem_Icc.mpr ⟨kp,exp⟩⟩,pk⟩
  apply (card_le_card subset).trans (card_image_le.trans_eq ?_)
  simp [grid,Nat.card_Icc]

def ordinary (ξ : ℝ) (j : ℕ) : ℂ :=
  if j.Prime then (Real.log (j:ℝ):ℂ)*wave (ξ*Real.log j) else 0
def mangoldt (ξ : ℝ) (j : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt j:ℂ)*wave (ξ*Real.log j)
def partialSum (f : ℕ→ℂ) (n : ℕ) := ∑j∈Icc 1 n,f j

theorem step (f : ℕ→ℂ) (n : ℕ) : partialSum f (n+1)-partialSum f n=f (n+1) := by
  unfold partialSum;rw [sum_Icc_succ_top (by omega : 1≤n+1)];ring

theorem weightedError (v : ℕ→ℂ) (bounded : ∀j,‖v j‖≤1) (ξ : ℝ) {n : ℕ} (np : 0<n) :
    ‖partialSum (fun j => v j*mangoldt ξ j) n-partialSum (fun j => v j*ordinary ξ j) n‖≤
    Real.sqrt n*(Nat.log 2 n:ℕ)*Real.log n := by
  have shape : partialSum (fun j => v j*mangoldt ξ j) n-partialSum (fun j => v j*ordinary ξ j) n=∑j∈powers n,v j*mangoldt ξ j := by
    rw [partialSum,partialSum,←sum_sub_distrib,powers,sum_filter]
    apply sum_congr rfl;intro j _
    by_cases p : j.Prime
    · simp [mangoldt,ordinary,p,vonMangoldt_apply_prime p]
    · by_cases pp : IsPrimePow j
      · simp [ordinary,p,pp]
      · simp [ordinary,p,pp,mangoldt,vonMangoldt_eq_zero_iff.mpr pp]
  rw [shape]
  have l : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast np)
  have single (j) (hj : j∈powers n) : ‖v j*mangoldt ξ j‖≤Real.log n := by
    obtain ⟨jp,jn⟩ := mem_Icc.mp (mem_filter.mp hj).1
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (bounded j)).trans
    rw [mangoldt,norm_mul,waveNorm,mul_one,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr jp) (Nat.cast_le.mpr jn))
  have c := (norm_sum_le _ _).trans (sum_le_sum single)
  rw [sum_const,nsmul_eq_mul] at c
  have sq : (n.sqrt:ℝ)≤Real.sqrt (n:ℝ) := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast Nat.sqrt_le' n)
  have number : ((powers n).card:ℝ)≤Real.sqrt n*(Nat.log 2 n:ℕ) :=
    (by exact_mod_cast card n : ((powers n).card:ℝ)≤(n.sqrt:ℝ)*(Nat.log 2 n:ℕ)) |>.trans
      (mul_le_mul_of_nonneg_right sq (Nat.cast_nonneg _))
  exact c.trans (mul_le_mul_of_nonneg_right number l)

theorem error (ξ : ℝ) {n : ℕ} (np : 0<n) :
    ‖partialSum (mangoldt ξ) n-partialSum (ordinary ξ) n‖≤
    Real.sqrt n*(Nat.log 2 n:ℕ)*Real.log n := by
  simpa only [one_mul] using weightedError (fun _ => 1) (fun _ => (norm_one (α := ℂ)).le) ξ np

end PrimePowerRemoval
#print axioms PrimePowerRemoval.weightedError
#print axioms PrimePowerRemoval.card
#print axioms PrimePowerRemoval.error
