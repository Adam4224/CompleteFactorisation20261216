module

public import BitYReconstructWordSupport

@[expose] public section

/-! The Horner reduction step pays for the word scan and the width of
its last coefficient in addition to its metered arithmetic. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (width)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

def stepFee (A : ℕ) (p : Word) (a : ℤ) :=
  4*(A+1)*(p.length+1)*(width a+1)

def stepDebit (M P X : T) :=
  times (times (times (natural 4) (suc M)) (suc (measureWord P))) (suc (signedWidth X))

theorem step_fee_length (A : ℕ) (p : Word) (a : ℤ) : p.length+1≤stepFee A p a := by
  have q : 0<4*(A+1) := by positivity
  have h := Nat.le_mul_of_pos_left (p.length+1) q
  exact h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (width a)))

theorem step_fee_width (A : ℕ) (p : Word) (a : ℤ) : width a+1≤stepFee A p a :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem step_debit_counted {M P X ρ : T} {A B i j k : ℕ} {p : Word} {a : ℤ}
    (m : Within M ρ (num A) i) (q : Within P ρ (wordTree p) j) (x : Within X ρ (integer a) k)
    (fit : (stepFee A p a).size≤B) :
    Within (stepDebit M P X) ρ (num (stepFee A p a))
      (i+j+k+p.length*(15*B+18)+68*width a+feeBook B) := by
  let t := 4*(A+1)
  let u := p.length+1
  let v := width a+1
  have u0 : 0<u := by unfold u; omega
  have v0 : 0<v := by unfold v; omega
  have tu : t*u≤stepFee A p a := Nat.le_mul_of_pos_right _ v0
  have tt := (Nat.le_mul_of_pos_right t u0).trans tu
  have uu : u≤stepFee A p a := step_fee_length A p a
  have vv : v≤stepFee A p a := step_fee_width A p a
  have w {n : ℕ} (h : n≤stepFee A p a) : n.size≤B := (Nat.size_le_size h).trans fit
  have ht : A+1≤t := Nat.le_mul_of_pos_left _ (by decide)
  have ht₄ : 4≤t := Nat.le_mul_of_pos_right _ (by omega)
  have left := times_small (Within.literal (y:=num 4))
    (suc_small m (w (show A≤stepFee A p a from (Nat.le_succ _).trans (ht.trans tt))))
    (w (ht₄.trans tt)) (w (ht.trans tt))
  have len := suc_small (word_length q (w ((Nat.le_succ _).trans uu))) (w ((Nat.le_succ _).trans uu))
  have bits := suc_small (width_int x) (w ((Nat.le_succ _).trans vv))
  have res := times_small (times_small left len (w tt) (w uu)) bits (w tu) (w vv)
  exact res.mono (by unfold feeBook; nlinarith)

end BitYReconstruct

#print axioms BitYReconstruct.step_debit_counted
