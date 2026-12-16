module

public import BitYReconstructDebit

@[expose] public section

/-! Compute the field-product setup fee using the binary widths of
the intermediate counters and the absolute value of A's coefficient. -/
namespace BitYReconstruct
open BitXCode BitYCost
open BitPublicOrderClock (width)
set_option maxHeartbeats 1800000

def productsFee (A d m n : ℕ) (a : ℤ) :=
  64*(A+1)*(d+1)*(m+n+1)*(width a+1)

def feeCode (M D R S H : T) :=
  times (times (times (times (natural 64) (suc M)) (suc D)) (suc (plus R S)))
    (suc (signedWidth H))

theorem fee_ge (A d m n : ℕ) (a : ℤ) :
    A+d+m+n+width a+1 ≤ productsFee A d m n a := by
  unfold productsFee
  ring_nf
  omega

theorem fee_counted {A d m n B i j k l p : ℕ} {a : ℤ} {M D R S H ρ : T}
    (hm : Within M ρ (num A) i) (hd : Within D ρ (num d) j)
    (hr : Within R ρ (num m) k) (hs : Within S ρ (num n) l)
    (hh : Within H ρ (integer a) p)
    (fit : (productsFee A d m n a).size ≤ B) :
    Within (feeCode M D R S H) ρ (num (productsFee A d m n a))
      (i+j+k+l+p+68*width a+10*feeBook B) := by
  have w {r : ℕ} (h : r ≤ productsFee A d m n a) : r.size ≤ B :=
    (Nat.size_le_size h).trans fit
  have e := fee_ge A d m n a
  have t : 64*(A+1)*(d+1)*(m+n+1) ≤ productsFee A d m n a :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have u := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans t
  have v := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans u
  have z := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans v
  have left := times_small (Within.literal (y:=num 64)) (suc_small hm (w (by omega)))
    (w z) (w (by omega))
  have d' := times_small left (suc_small hd (w (by omega))) (w v) (w (by omega))
  have sum := plus_small hr hs (w (by omega)) (w (by omega))
  have m' := times_small d' (suc_small sum (w (by omega))) (w u) (w (by omega))
  have out := times_small m' (suc_small (width_int hh) (w (by omega))) (w t) (w (by omega))
  exact out.mono (by unfold feeBook; nlinarith)

end BitYReconstruct
#print axioms BitYReconstruct.fee_counted
