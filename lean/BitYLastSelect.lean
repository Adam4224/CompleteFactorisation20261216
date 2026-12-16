module

public import BitYLastBit
public import BitYLastOrdered

@[expose] public section

/-! The installed selector makes both ranges, appends their tags,
zips with the payload and inspects only the returned bits. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (RPivots)
open NativeMixedLedger (Archive)
open RetainedBitPreparation (orderedRows)
open LiteralSelectedRows (pickRows)
variable {raw k : ℕ} {A : Archive raw k} {x y u ρ z : T}
  {ps : List (ℕ×ZMod 2)}

def selection (a b : ℕ) := orderedFee a b + 1700*(a+b)+250

theorem zip_call {α β : Type} {R : Rel α} {S : Rel β}
    {xs : List α} {ys : List β} {i j : ℕ} {p q : T}
    (a : Within p ρ x i) (hx : RL R xs x) (b : Within q ρ y j) (hy : RL S ys y) :
    ∃ z, Within (((zipCode.app pairCode).app p).app q) ρ z (i+j+80*xs.length+60) ∧
      RL (RP R S) (xs.zip ys) z := by
  let f := T.pair pairCode.right ρ
  let e := put [f,x,y] zipCode ρ
  obtain ⟨_,r,t⟩ := zip_run hx hy ρ e
  have m := idx 1 x (env:=e) rfl
  have n := idx 2 f (env:=e) rfl
  exact ⟨_,(Within.app (.app (.app .lam .lam .lam) a .lam) b
    (.app .lam (m.mk (Within.arg.mk n)) r)).mono (by omega),t⟩

theorem select_body (hx : RRows raw A.privateRows x) (hy : RPivots k A.pivotRows y)
    (hz : RL (RP RN (RZ 2)) ps z) (u ρ : T) :
    ∃ v, Within YPrograms.code.LiteralSelectedRows.pickRows.right.right.right.right
      (put [num raw,num k,.pair x (.pair y u),z] YPrograms.code.LiteralSelectedRows.pickRows ρ)
      v (selection A.privateRows.length A.pivotRows.length) ∧ RL (RIndex A) (pickRows A ps) v := by
  let e := put [num raw,num k,.pair x (.pair y u),z] YPrograms.code.LiteralSelectedRows.pickRows ρ
  obtain ⟨v,c,r⟩ := ordered (A:=A) hx hy u e
  have a := idx 2 (num k) (env:=e) rfl
  have d := idx 3 (num raw) (env:=e) rfl
  have g := idx 1 (.pair x (.pair y u)) (env:=e) rfl
  have mk : Within (((YPrograms.code.RetainedBitPreparation.orderedRows.app (index 2)).app
      (index 3)).app (index 1)) e v (orderedFee A.privateRows.length A.pivotRows.length + 30) :=
    (Within.app (.app (.app .lam a .lam) d .lam) g c).mono (by omega)
  obtain ⟨_,pairs,rep⟩ := zip_call mk r (idx 0 z (env:=e) rfl) hz
  obtain ⟨_,sel,ok⟩ := filter_run (picked (RIndex A) e) rep e
  have len : (orderedRows A).length = A.privateRows.length + A.pivotRows.length := by
    simp [orderedRows]
  exact ⟨_,(Within.app (.app .lam .lam .lam) pairs sel).mono
    (by rw [List.length_zip,len]; unfold selection; omega),ok⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.select_body
