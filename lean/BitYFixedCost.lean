module

public import BitYFixedOps

@[expose] public section

/-! One corrected coefficient. The predecessor branch only indexes a
previous correction when the requested index is positive. -/
namespace BitYBaseCalls
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitOrderedBaseSeed (digits correction)
open BitYSetup.Field (baseForm)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 5800000

noncomputable def delta (N n q r : ℕ) := digits q r (n+2) N
noncomputable def adjust (N n q r : ℕ) := correction (n+2) r (delta N n q r) (BitOrderedBinarySeed.word (n+2))
noncomputable def fee (N n q r : ℕ) :=
  cCharge N n q r+2*eCharge N n q r+1000*(q.size+r.size+BitYDigit.bits q r (n+2) N+n+3)
noncomputable def correctionCore := YPrograms.code.FifthBaseCenter.corrected.right.right.right.right.right
noncomputable def correctionEnv (q r i : ℕ) (u v ρ : T) :=
  put [num q,num r,u,v,num i] YPrograms.code.FifthBaseCenter.corrected ρ

theorem getE (N n q r : ℕ) (η ν : T) (i : ℕ) (le : i ≤ n+2) :
    Call (BitYCorrection.saved (request N n q r η) ν) (num i)
      (integer (adjust N n q r i)) (eCharge N n q r) := by
  have h := BitYCorrection.request (request N n q r η) ν i
  have t : tick i+40 ≤ tick (n+2)+40 := by
    have := Nat.size_le_size le
    unfold tick
    omega
  have eq : (BitYCorrection.out (request N n q r η)).length =
      (BitYCorrection.out (request N n q r .nil)).length := rfl
  rw [eq] at h
  exact h.mono (by
    have := Nat.mul_le_mul_left (BitYCorrection.out (request N n q r .nil)).length t
    unfold eCharge; omega)

theorem corrected (N n q r : ℕ) (γ η ν ρ : T) (i : Fin (n+2+1)) :
    Within correctionCore
      (correctionEnv q r i.val (BitYDigit.capture q r (n+2) N γ)
        (BitYCorrection.saved (request N n q r η) ν) ρ)
      (integer (baseForm N n q r i)) (fee N n q r) := by
  let u := BitYDigit.capture q r (n+2) N γ
  let v := BitYCorrection.saved (request N n q r η) ν
  let z := correctionEnv q r i.val u v ρ
  have a := idx 0 (num i.val) (env:=z) rfl
  have b := idx 1 v (env:=z) rfl
  have c := idx 2 u (env:=z) rfl
  have d := idx 3 (num r) (env:=z) rfl
  have e := idx 4 (num q) (env:=z) rfl
  let g := adjust N n q r
  let lo := if i.val = 0 then (0:ℤ) else g (i.val-1)
  have binary (j : ℕ) : (g j).natAbs.size ≤ 1 := by
    unfold g adjust correction
    rw [Int.natAbs_natCast]
    exact Nat.size_le.mpr (ZMod.val_lt _)
  have l : lo.natAbs.size ≤ 1 := by
    unfold lo
    split
    · decide
    · exact binary _
  have ub := i.isLt
  have le : i.val ≤ n+2 := by omega
  have prevCall := prev (h:=g) a b (getE N n q r η ν _ (by omega))
  have first := binMul e prevCall l
  have second := binMul d ((getE N n q r η ν i.val le).run b a) (binary i.val)
  obtain ⟨val,hval⟩ := BitYDigit.at_index q r (n+2) N γ i
  have comp := subZ (addZ (val.run c a) first) second
  refine Within.mono comp ?_
  have mul1 := BitYBird.int_size_mul (q:ℤ) lo
  have mul2 := BitYBird.int_size_mul (r:ℤ) (g i.val)
  have add := BitYBird.int_size_add (digits q r (n+2) N i.val) ((q:ℤ)*lo)
  rw [Int.natAbs_natCast] at mul1 mul2
  have hi : i.val.size ≤ n+2 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans le
  have := binary i.val
  unfold fee cCharge
  dsimp only [lo,g] at *
  omega

end
end BitYBaseCalls
#print axioms BitYBaseCalls.corrected
