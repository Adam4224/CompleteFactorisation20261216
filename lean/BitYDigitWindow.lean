module

public import BitYDigitProgram
public import BitYCorrectionProgram

@[expose] public section

/-! Connect the signed digit program to the finite family of requests
used by correction. One bound covers every coefficient through d. -/
namespace BitYDigit
open BitXCode BitYCost BitYSparseCode
open BitOrderedBaseSeed (digits)
open SparseBitPolynomial (Word)
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 22000

def capture (q r d : ℕ) (z : ℤ) (ρ : T) :=
  T.pair inside (push (integer z) (.lam inside) (push (num d) (.lam (.lam inside))
    (push (num r) (.lam (.lam (.lam inside))) (push (num q) (.lam (.lam (.lam (.lam inside)))) ρ))))

theorem curry {q r d : ℕ} {z : ℤ} {Q R D Z ρ : T} {a b c h : ℕ}
    (hq : Within Q ρ (num q) a) (hr : Within R ρ (num r) b)
    (hd : Within D ρ (num d) c) (hz : Within Z ρ (integer z) h) :
    Within (.app (.app (.app (.app code Q) R) D) Z) ρ (capture q r d z ρ) (a+b+c+h+9) :=
  (Within.app (.app (.app (.app .lam hq .lam) hr .lam) hd .lam) hz .lam).mono (by omega)

def span (q r d : ℕ) (z : ℤ) := q.size+r.size+d+z.natAbs.size+d+2
def work (q r d : ℕ) (z : ℤ) := (span q r d z)^BitYSeed.exp feasible+50
def bits (q r d : ℕ) (z : ℤ) := (span q r d z)^Classical.choose widths.width

theorem at_index (q r d : ℕ) (z : ℤ) (ρ : T) (i : Fin (d+1)) :
    Call (capture q r d z ρ) (num i.val) (integer (digits q r d z i.val)) (work q r d z) ∧
    (digits q r d z i.val).natAbs.size ≤ bits q r d z := by
  let v : Query := ⟨q,r,d,z,i.val⟩
  have le : size v+2 ≤ span q r d z := by
    have h := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=i.val))
    dsimp [size,v,span]
    omega
  refine ⟨Call.body ((invoke v ρ).mono (Nat.add_le_add_right (Nat.pow_le_pow_left le _) _)),?_⟩
  exact (Classical.choose_spec widths.width v).trans (Nat.pow_le_pow_left le _)

def correctionRequest (q r d : ℕ) (z : ℤ) (B : Word) (ρ : T) : BitYCorrection.Request :=
  ⟨d,r,digits q r d z,B,capture q r d z ρ,work q r d z,bits q r d z,
    fun i => (at_index q r d z ρ i).1,fun i => (at_index q r d z ρ i).2⟩

end
end BitYDigit
set_option linter.hashCommand false in
#print axioms BitYDigit.at_index
