module

public import BitYReconstructMass
public import BitYReconstructProductDebit

@[expose] public section

/-! The derivative and its exact set-up debit at a public field. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord)
open BitArchiveProductCost (mass)
open BitYArithmetic (intMulCost)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

def derivativeFee (A : ℕ) (low : Word) :=
  32*(A+1)*(low.length+1)^2*((mass low).size+1)*(low.length.size+1)

def derivativeDebits (M L : T) : List T :=
  let d := measureWord L
  [natural 32,suc M,suc d,suc d,suc (sz (massCode L)),suc (sz d)]

def derivativePaid (M L : T) : T := .mk (derivativeCode L) (productDebit (derivativeDebits M L))

theorem derivative_price_bounds (A : ℕ) (low : Word) :
    A+1≤derivativeFee A low ∧ low.length+1≤derivativeFee A low ∧
    (mass low).size+1≤derivativeFee A low ∧ low.length.size+1≤derivativeFee A low := by
  let d := low.length+1
  let U := (mass low).size+1
  let V := low.length.size+1
  have dd : d≤d^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by unfold d; omega)
  have b : 0<32*(A+1)*d^2 := by unfold d; positivity
  have h : 0<U := by unfold U; omega
  have k : 0<V := by unfold V; omega
  change A+1≤32*(A+1)*d^2*U*V ∧ d≤32*(A+1)*d^2*U*V ∧ U≤32*(A+1)*d^2*U*V ∧ V≤32*(A+1)*d^2*U*V
  have p₁ := Nat.le_mul_of_pos_left (A+1) (by decide : 0<32)
  have p₂ := Nat.le_mul_of_pos_right (32*(A+1)) (pow_pos (show 0<d by unfold d; omega) 2)
  have p₃ := Nat.le_mul_of_pos_right (32*(A+1)*d^2) h
  have p₄ := Nat.le_mul_of_pos_right (32*(A+1)*d^2*U) k
  exact ⟨p₁.trans (p₂.trans (p₃.trans p₄)),
    dd.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (p₃.trans p₄)),
    (Nat.le_mul_of_pos_left _ b).trans p₄,Nat.le_mul_of_pos_left _ (Nat.mul_pos b h)⟩

theorem derivative_paid_counted {M L ρ : T} {A B i j : ℕ} {low : Word}
    (m : Within M ρ (num A) i) (lo : Within L ρ (wordTree low) j)
    (fit : (derivativeFee A low).size≤B) :
    Within (derivativePaid M L) ρ (runTree wordTree (derivativeWord low,derivativeFee A low))
      (i+5*j+(feeBook B+1000)*derivativeFee A low) := by
  let d := low.length
  let u := (mass low).size
  let v := d.size
  let fee := derivativeFee A low
  obtain ⟨ba,bd,bu,bv⟩ := derivative_price_bounds A low
  change A+1≤fee at ba
  change d+1≤fee at bd
  change u+1≤fee at bu
  change v+1≤fee at bv
  have cap {x : ℕ} (h : x≤fee) : x.size≤B := (Nat.size_le_size h).trans fit
  have hD : d.size≤B := cap ((Nat.le_succ _).trans bd)
  have hV : v.size≤B := cap ((Nat.le_succ _).trans bv)
  have hU : u.size≤B := cap ((Nat.le_succ _).trans bu)
  have hA : A.size≤B := cap ((Nat.le_succ _).trans ba)
  have numD : Within (measureWord L) ρ (num d) (j+d*(15*B+18)+6) := word_length lo hD
  have dg := suc_small numD hD
  have gg := suc_small m hA
  have szD := suc_small (size_apply numD) hV
  have sum := mass_counted lo (H:=u) le_rfl
  have mag := suc_small (size_apply sum) hU
  have factors := DebitFactors.cons (by decide : 0<32) (Within.literal (ρ:=ρ) (y:=num 32))
    (.cons (Nat.zero_lt_succ A) gg (.cons (Nat.zero_lt_succ d) dg (.cons (Nat.zero_lt_succ d) dg
      (.cons (Nat.zero_lt_succ u) mag (.cons (Nat.zero_lt_succ v) szD .nil)))))
  have eq : 32*((A+1)*((d+1)*((d+1)*((u+1)*((v+1)*1)))))=fee := by
    unfold fee derivativeFee d u v
    ring
  have paid := factors.run (B:=B) (by rw [eq]; exact fit)
  rw [eq] at paid
  have out := derivative_counted lo (U:=u) (V:=v)
    (fun a ha=>Nat.size_le_size (mass_mem low ha)) le_rfl
  have pair := Within.mk out paid
  let z := (d+1)*(u+1)*(v+1)
  have room : 32*z≤fee := by
    have x : 32*(1)*(d+1)^1*(u+1)*(v+1)≤32*(A+1)*(d+1)^2*(u+1)*(v+1) := by
      gcongr <;> omega
    calc
      _ = 32*1*(d+1)^1*(u+1)*(v+1) := by unfold z; ring
      _ ≤ _ := x
  have pos : 0<fee := by omega
  have book := Nat.le_mul_of_pos_right (feeBook B) pos
  have pads : 6*debitFactorWork B+75*B+180≤feeBook B := by
    unfold debitFactorWork feeBook
    nlinarith
  have dterm : d*(derivativeVisit u v)+d*(95*u+70)+38*u+38*v ≤400*z := by
    unfold derivativeVisit intMulCost z
    nlinarith only [Nat.zero_le d,Nat.zero_le u,Nat.zero_le v,
      Nat.zero_le (d*u),Nat.zero_le (d*v),Nat.zero_le (u*v),Nat.zero_le (d*u*v)]
  have dB : 3*(d*(15*B+18))≤(45*B+54)*fee := by
    have h := Nat.mul_le_mul_right (45*B+54) (show d≤fee by omega)
    simpa only [show ∀ d B : ℕ, 3*(d*(15*B+18))=d*(45*B+54) by intros; ring,Nat.mul_comm _ (45*B+54)]
      using h
  have extra : 400*z≤13*fee := by
    have h := Nat.mul_le_mul_left 13 room
    omega
  have money : 13*fee+(45*B+54)*fee+feeBook B≤(feeBook B+1000)*fee := by
    have budget : 13+(45*B+54)+feeBook B/2≤feeBook B+1000 := by
      have slack : 2*(45*B+54) ≤ feeBook B := by unfold feeBook; nlinarith
      omega
    have ge : 2≤fee := by
      have hz : 0<z := by unfold z; positivity
      omega
    have ee := Nat.mul_le_mul_right fee budget
    have lo := Nat.mul_le_mul_left (feeBook B/2) ge
    have one : feeBook B=2*(feeBook B/2) := by unfold feeBook; exact (Nat.mul_div_cancel' (by exact (dvd_mul_of_dvd_left (by decide : 2∣1000) _))).symm
    rw [Nat.add_mul,Nat.add_mul] at ee
    omega
  refine pair.mono ?_
  simp only [List.length_cons,List.length_nil]
  change _ ≤ i+5*j+(feeBook B+1000)*fee
  dsimp only [d,u,v] at dterm dB ⊢
  omega

end BitYReconstruct
