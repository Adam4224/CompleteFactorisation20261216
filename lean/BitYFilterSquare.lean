module

public import BitYFilterInt

@[expose] public section

namespace BitYFilter
open BitXCode BitYCost
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
variable {x y ρ : T} {m n : ℤ} {i j : ℕ}

theorem square (a : Within x ρ (integer m) i) :
    Within ((intPowCode.app x).app (num 2).literal) ρ (integer (m^2))
      (i+15*m.natAbs.size+BitYArithmetic.powCost m.natAbs 2+80) := by
  refine Within.mono (binary_run (body:=intPowBody) (k:=15*m.natAbs.size+BitYArithmetic.powCost m.natAbs 2+60)
    a (Within.literal (y:=num 2)) ?_) (by omega)
  intro cap
  have h : Within T.arg (PairFrame intPowBody cap (integer m) (num 2)) (.pair (integer m) (num 2)) 2 := .arg
  have z := BitYPre.pow_apply (abs_run h.left) h.right
  cases m with
  | ofNat a => exact (h.left.left.no (Within.mk .literal z)).mono (by omega)
  | negSucc b =>
    change Within _ _ (integer (Int.pow (.negSucc b) 2)) _
    rw [Int.pow,ite_eq_left (by decide : 2%2=0)]
    exact (h.left.left.yes (h.right.left.no (Within.mk .literal z))).mono (by omega)

theorem divide (a : Within x ρ (integer m) i) (b : Within y ρ (integer n) j) :
    Within ((intDivCode.app x).app y) ρ (integer (m/n))
      (i+j+BitYArithmetic.intDivCost m.natAbs.size n.natAbs.size) := by
  obtain ⟨_,ha,h⟩ := a
  obtain ⟨_,hb,l⟩ := b
  exact Within.mono (BitYArithmetic.intDiv_counted h l) (by omega)

theorem half_run {p : ℕ} (h : Within x ρ (num p) i) :
    Within x.snd ρ (num (p/2)) (i+1) := by
  obtain ⟨_,ha,h⟩ := h
  exact ⟨_,Nat.succ_le_succ ha,BitYArithmetic.half h⟩

end BitYFilter
#print axioms BitYFilter.square
