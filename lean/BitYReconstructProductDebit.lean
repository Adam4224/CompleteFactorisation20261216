module

public import BitYReconstructSequence

@[expose] public section

/-! A bound on a product of positive counters bounds every factor
and partial product used to write the debit. -/
namespace BitYReconstruct
open BitXCode BitYCost

def productDebit : List T → T
  | [] => natural 1
  | p::ps => times p (productDebit ps)

inductive DebitFactors (ρ : T) : List T → ℕ → ℕ → Prop where
  | nil : DebitFactors ρ [] 1 1
  | cons {a b i j : ℕ} {p : T} {ps : List T}
      (pos : 0<a) (value : Within p ρ (num a) i) (rest : DebitFactors ρ ps b j) :
      DebitFactors ρ (p::ps) (a*b) (i+j)

theorem DebitFactors.positive {ρ : T} {ps : List T} {total cost : ℕ} (h : DebitFactors ρ ps total cost) :
    0<total := by
  induction h with
  | nil => decide
  | cons h _ _ ih => exact Nat.mul_pos h ih

def debitFactorWork (B : ℕ) := B*(64*B+60)+22

theorem DebitFactors.run {ρ : T} {ps : List T} {total cost B : ℕ}
    (h : DebitFactors ρ ps total cost) (fit : total.size≤B) :
    Within (productDebit ps) ρ (num total) (cost+ps.length*debitFactorWork B) := by
  induction h with
  | nil => simpa only [productDebit,natural,List.length_nil,Nat.zero_mul,Nat.add_zero] using
      (Within.literal (ρ:=ρ) (y:=num 1))
  | @cons a b i j p ps pos value rest ih =>
    have ha := (Nat.size_le_size (Nat.le_mul_of_pos_right a rest.positive)).trans fit
    have hb := (Nat.size_le_size (Nat.le_mul_of_pos_left b pos)).trans fit
    have run := times_small value (ih hb) ha hb
    change Within _ _ _ (i+(j+ps.length*debitFactorWork B)+debitFactorWork B) at run
    refine run.mono ?_
    rw [List.length_cons,Nat.succ_mul ps.length]
    omega

end BitYReconstruct
