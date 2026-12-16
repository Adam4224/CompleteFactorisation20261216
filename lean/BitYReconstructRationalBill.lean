module

public import BitYReconstructRationalWidths

@[expose] public section

/-! Exact ordering debit from the unsorted list. The input is resident
in a register while its length and maximum key width are computed. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre BitYFeasible
open NativeMixedLedger (Family)
open LiteralPublicRational (Entry sorted combine code)
open BitPublicBackendClock (keyWidths combineRun combine_value rationalRun)
open BitPublicRationalReserve (exponentMass)
open BitPublicModularClock (rationalFold)
set_option maxRecDepth 20000
set_option maxHeartbeats 3600000
variable {A n k C B W i j l m u : ℕ} {family : Family n k}
variable {M N K F P ρ f : T} {xs : List Entry}

namespace Rational

def amount (A : ℕ) (xs : List Entry) :=
  512*(A+1)*(xs.length+1)*(xs.length.size+1)*(keyWidths xs+1)^2

theorem room (A : ℕ) (xs : List Entry) :
    A+1 ≤ amount A xs ∧ xs.length+1 ≤ amount A xs ∧
      xs.length.size+1 ≤ amount A xs ∧ keyWidths xs+1 ≤ amount A xs := by
  let d := xs.length+1
  let z := xs.length.size+1
  let a := keyWidths xs+1
  have dp : 0<d := Nat.succ_pos _
  have zp : 0<z := Nat.succ_pos _
  have ap : 0<a := Nat.succ_pos _
  have top : 512*(A+1)*d*z ≤ amount A xs := Nat.le_mul_of_pos_right _ (pow_pos ap 2)
  have sec := (Nat.le_mul_of_pos_right (512*(A+1)*d) zp).trans top
  have bot := (Nat.le_mul_of_pos_right (512*(A+1)) dp).trans sec
  have pow : a ≤ a^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ ap
  exact ⟨(Nat.le_mul_of_pos_left _ (by decide)).trans bot,
    (Nat.le_mul_of_pos_left d (by positivity : 0<512*(A+1))).trans sec,
    (Nat.le_mul_of_pos_left z (by positivity : 0<512*(A+1)*d)).trans top,
    pow.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩

def components (M P : T) :=
  [natural 512,suc M,suc (measureWord P),suc (sz (measureWord P)),suc (widths P),suc (widths P)]
def bill (M P : T) := productDebit (components M P)
def work (W : ℕ) := 10*debitFactorWork W+1000*W+2000

theorem bill_counted (a : Within M ρ (num A) i) (p : Within P ρ (listTree entryTree xs) j)
    (keys : keyWidths xs ≤ W) (fit : (amount A xs).size ≤ W) :
    Within (bill M P) ρ (num (amount A xs)) (i+4*j+work W*(xs.length+1)) := by
  obtain ⟨wa,wl,ws,wk⟩ := room A xs
  have bound {u : ℕ} (h : u ≤ amount A xs) : u.size ≤ W := (Nat.size_le_size h).trans fit
  have l := length_counted p
  have u := suc_small a (bound (by omega))
  have ll := bound (u:=xs.length) (by omega)
  have v := suc_small l ll
  have w := suc_small (size_apply l) (bound (by omega))
  have h := suc_small (widths_counted p keys) (bound (by omega))
  have z := DebitFactors.cons (by decide : 0<512) (Within.literal (ρ:=ρ) (y:=num 512))
    (.cons (Nat.succ_pos A) u (.cons (Nat.succ_pos xs.length) v
      (.cons (Nat.succ_pos xs.length.size) w (.cons (Nat.succ_pos (keyWidths xs)) h
        (.cons (Nat.succ_pos (keyWidths xs)) h .nil)))))
  have eq : 512*((A+1)*((xs.length+1)*((xs.length.size+1)*((keyWidths xs+1)*
      ((keyWidths xs+1)*1)))))=amount A xs := by unfold amount; ring
  have pay := z.run (B:=W) (by rw [eq]; exact fit)
  rw [eq] at pay
  have bound' : 2*(xs.length*(15*xs.length.size+16))+2*((120*W+100)*xs.length)
      ≤ work W*xs.length := by
    have h := Nat.mul_le_mul_right xs.length (show 2*(15*xs.length.size+16)+2*(120*W+100) ≤ work W by
      unfold work; omega)
    exact le_trans (by apply le_of_eq; ring) h
  refine pay.mono ?_
  simp only [List.length_cons,List.length_nil,Sort.measure]
  rw [Nat.mul_succ (work W)]
  have extra : 6*debitFactorWork W+200*W+500 ≤ work W := by unfold work; omega
  omega

end Rational
end BitYReconstruct
#print axioms BitYReconstruct.Rational.bill_counted
