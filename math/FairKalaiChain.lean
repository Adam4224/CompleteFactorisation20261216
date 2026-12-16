module

public import FairKalaiIndex

@[expose] public section

/-! Astra 6.2. Run the bounded factored-integer chain on a single
sequential fair reader. A product cap exits immediately on its own
cursor, including when it occurs before a potential terminal draw. -/
namespace FairKalaiChain
open FairStoppedSuffix FairStoppedSuffix.Reader KalaiFactoredBits KalaiPhysicalFactored
open scoped BigOperators
set_option maxHeartbeats 1100000

def chain (M blocks : ℕ) : ℕ→ℕ→ℕ→Reader (Option (List ℕ))
  | 0,_,_=>.done none
  | t+1,a,m=> if a≤M then (FairKalaiIndex.choose m blocks).bind fun c=>
      match c with
      | none=>.done none
      | some k=>if k=0 then .done (some []) else
        let j:=k+1
        if j.Prime then
          if a*j≤M then (chain M blocks t (a*j) j).bind fun z=>.done (z.map (List.cons j))
          else .done none
        else chain M blocks t a j
    else .done none

theorem concrete (M blocks t a m : ℕ) (bits : List Bool)
    (room : t*(blocks*Nat.clog 2 m)≤bits.length) :
    (chain M blocks t a m).read bits=some (executeTape M blocks t a m bits) := by
  induction t generalizing a m bits with
  | zero => rfl
  | succ t ih =>
    by_cases ha : a≤M
    · rw [Nat.succ_mul] at room
      simp only [chain,executeTape,if_pos ha,execute_bind,
        FairKalaiIndex.concrete m blocks bits ((Nat.le_add_left _ _).trans room)]
      cases eq : (readIndex m blocks bits).value with
      | none => rfl
      | some k =>
        by_cases zero : k=0
        · simp [zero,Reader.read]
        have kp:=readIndex_lt m blocks bits eq
        have count:=readIndex_charge m blocks bits
        dsimp only at count
        have small := Nat.mul_le_mul_left t (Nat.mul_le_mul_left blocks
          (Nat.clog_mono_right 2 (by omega : k+1≤m)))
        have left : t*(blocks*Nat.clog 2 (k+1))≤(readIndex m blocks bits).remaining.length := by omega
        by_cases prime : (k+1).Prime
        · by_cases cap : a*(k+1)≤M
          · simp only [if_neg zero,if_pos prime,if_pos cap,execute_bind,ih _ _ _ left,Reader.read]
          · simp only [if_neg zero,if_pos prime,if_neg cap,Reader.read]
        · simpa only [if_neg zero,if_neg prime] using ih a _ _ left
    · simp [chain,executeTape,ha,Reader.read]

private def indices (m : ℕ) (hm : 0<m) : (Unit ⊕ Next m)≃Fin m where
  toFun
    | .inl _=>⟨0,hm⟩
    | .inr j=>⟨j.val-1,by have h:=Finset.mem_Icc.mp j.property;omega⟩
  invFun k:=if h:k.val=0 then .inl () else .inr ⟨k.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  left_inv x:=by
    rcases x with x|j
    · cases x;rfl
    · have z:=Finset.mem_Icc.mp j.property
      simp only [show ¬j.val-1=0 by omega,dif_neg]
      apply congrArg Sum.inr
      apply Subtype.ext
      change j.val-1+1=j.val
      omega
  right_inv k:=by
    by_cases z : k.val=0
    · simp only [dif_pos z];apply Fin.ext;exact z.symm
    · simp only [dif_neg z];apply Fin.ext;exact Nat.add_sub_cancel _ _

theorem sumIndices (m : ℕ) (hm : 0<m) (f : ℕ→ℝ) :
    (∑ k ∈ Finset.range m,f k)=f 0+∑ j : Next m,f (j.val-1) := by
  rw [←Fin.sum_univ_eq_sum_range,←Equiv.sum_comp (indices m hm) (fun k=>f k.val),Fintype.sum_sum_type]
  simp [indices]

end FairKalaiChain
set_option linter.hashCommand false in
#print axioms FairKalaiChain.concrete
