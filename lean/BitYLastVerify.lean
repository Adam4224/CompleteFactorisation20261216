module

public import BitYLastControl
public import BitYPreLogic

@[expose] public section

/-! Charge the divisibility and range checks on the direct private
factor exit, using the actual modulus and candidate widths. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYPre (succ_apply le_apply eq_apply and_apply mod_apply)
open BitYArithmetic (divCost)


noncomputable def verify (p : T) :=
  (((dchooseCode.app ((T.outer.fst.lam.lam.app p).app T.nil.literal)).app
    ((T.arg.mk T.nil.literal).lam.app ((T.outer.fst.lam.lam.app (index 1)).app
      T.nil.literal)).lam).app T.nil.literal.lam)

theorem decision {p ρ : T} {b : Bool} {i : ℕ} (h : Within p ρ (.bit b) i) :
    ∃ u, Within (verify p) ρ u (i+150) := by
  cases b <;>
    (have r := within_eval% (verify p) at ρ using [h]
     exact ⟨_,r.mono (by omega)⟩)

def checkPrice (N d : ℕ) := N.size*(159*N.size+192)+200*N.size+15*d.size+1200

noncomputable def checkCode :=
  (((dchooseCode.app ((T.outer.fst.lam.lam.app ((YPrograms.code.Bool.and.app ((leCode.app
    (succCode.app (num 1).literal)).app (index 0))).app ((YPrograms.code.Bool.and.app ((leCode.app
    (succCode.app (index 0))).app (index 1))).app ((eqCode.app ((modCode.app (index 1)).app (index
    0))).app (num 0).literal)))).app T.nil.literal)).app ((T.arg.mk T.nil.literal).lam.app
    ((T.outer.fst.lam.lam.app (index 1)).app T.nil.literal)).lam).app T.nil.literal.lam).lam.lam

theorem check {p q ρ : T} {N d i j : ℕ} (a : Within p ρ (num N) i) (b : Within q ρ (num d) j) :
    ∃ y, Within (.app (.app checkCode p) q) ρ y (i+j+checkPrice N d) := by
  let e := put [num N,num d] checkCode ρ
  have n := idx 1 (num N) (env:=e) rfl
  have t := idx 0 (num d) (env:=e) rfl
  have l := le_apply (succ_apply (Within.literal (y:=num 1))) t
  have u := le_apply (succ_apply t) n
  have m := eq_apply (mod_apply n t) (Within.literal (y:=num 0))
  obtain ⟨y,c⟩ := decision (and_apply l (and_apply u m))
  have cap : divCost N d ≤ N.size*(159*N.size+192) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _)
  have s₁ : (1:ℕ).size = 1 := by decide
  have s₂ : (1+1:ℕ).size = 2 := by decide
  have s₀ : (0:ℕ).size = 0 := by decide
  exact ⟨y,(Within.app (.app .lam a .lam) b c).mono (by unfold checkPrice; omega)⟩

end
end BitYLast
#print axioms BitYLast.check
