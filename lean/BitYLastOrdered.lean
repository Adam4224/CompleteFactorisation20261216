module

public import BitYLastOrder
public import BitYLastLists

@[expose] public section

/-! The ordered list of all row indices used by the generated
selector. The map and append operations preserve chronological order. -/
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
variable {raw k : ℕ} {A : Archive raw k} {x y u ρ : T}

abbrev RIndex (A : Archive raw k) := RSum (RF A.privateRows.length) (RF A.pivotRows.length)

def orderedFee (a b : ℕ) := sideFee a + sideFee b + 30*a+100

theorem ordered (hx : RRows raw A.privateRows x) (hy : RPivots k A.pivotRows y)
    (u ρ : T) :
    ∃ v, Within YPrograms.code.RetainedBitPreparation.orderedRows.right.right.right
      (put [num k,num raw,.pair x (.pair y u)] YPrograms.code.RetainedBitPreparation.orderedRows ρ)
      v (orderedFee A.privateRows.length A.pivotRows.length) ∧ RL (RIndex A) (orderedRows A) v := by
  let e := put [num k,num raw,.pair x (.pair y u)] YPrograms.code.RetainedBitPreparation.orderedRows ρ
  have a := idx 0 (.pair x (.pair y u)) (env:=e) rfl
  have left := within_eval% (T.app (index 0).fst.lam (index 0)) at e using [a]
  have right := within_eval% (T.app (index 0).snd.fst.lam (index 0)) at e using [a]
  obtain ⟨p,cp,rp⟩ := side (S:=RIndex A) false Sum.inl (fun _ _ h=>⟨_,rfl,h⟩) hx left
  obtain ⟨q,cq,rq⟩ := side (S:=RIndex A) true Sum.inr (fun _ _ h=>⟨_,rfl,h⟩) hy right
  let join := listAppendBody.lam.app (T.outer.fst.mk T.arg)
  let cap := put [p,q] (curry 2 join) e
  obtain ⟨v,c,r⟩ := append_run rp rq cap
  exact ⟨_,(Within.app (.app .lam cp .lam) cq
    (.app .lam (Within.outer.left.mk Within.arg) c)).mono
      (by rw [List.length_map,List.length_finRange]; unfold orderedFee; omega),r⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.ordered
