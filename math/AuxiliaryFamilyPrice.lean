module

public import AuxiliaryExecutedTree

@[expose] public section

/-! Astra 6.2. Passing a family estimate through the unused carry or
other-key coordinates preserves its finite failure price. -/
noncomputable section
namespace AuxiliaryFamilyPrice
open Finset AuxiliaryExecutedFrame AuxiliaryExecutedTree AuxiliaryPrintedProfile
open scoped Classical
set_option maxRecDepth 11000
set_option maxHeartbeats 1800000

theorem pass {N Q r : ℕ} (R : Row) (rows : List Row) (scale : ℕ)
    (P : FamilyTape N Q r rows→Prop) [DecidablePred P]
    (given : scale*((univ : Finset (FamilyTape N Q r rows)).filter P).card≤
      Fintype.card (FamilyTape N Q r rows)) :
    scale*((univ : Finset (FamilyTape N Q r (R::rows))).filter (fun bits=>P bits.1)).card≤
      Fintype.card (FamilyTape N Q r (R::rows)) := by
  let C := FamilyTape N Q r rows
  let A (j : Key N) := FrameTape N R (searchDomain N Q r R (pointMode j)) C
  letI : DecidableEq (Key N) := Classical.decEq _
  exact MainInternalFreshTape.fstPrice (B:=(j : Key N)→A j) scale P given

theorem active {N Q r : ℕ} (R : Row) (rows : List Row) (k : Key N) (scale : ℕ)
    (P : FrameTape N R (searchDomain N Q r R (pointMode k)) (FamilyTape N Q r rows)→Prop)
    [DecidablePred P]
    (given : scale*((univ : Finset (FrameTape N R (searchDomain N Q r R (pointMode k)) (FamilyTape N Q r rows))).filter P).card≤
      Fintype.card (FrameTape N R (searchDomain N Q r R (pointMode k)) (FamilyTape N Q r rows))) :
    scale*((univ : Finset (FamilyTape N Q r (R::rows))).filter (fun bits=>P (bits.2 k))).card≤
      Fintype.card (FamilyTape N Q r (R::rows)) := by
  let C := FamilyTape N Q r rows
  let A (j : Key N) := FrameTape N R (searchDomain N Q r R (pointMode j)) C
  letI : DecidableEq (Key N) := Classical.decEq _
  have pid := MainInternalFreshTape.coordinatePrice (A:=A) k scale P given
  exact MainInternalFreshTape.sndPrice (A:=C) scale (fun bits : (j : Key N)→A j=>P (bits k)) pid

end AuxiliaryFamilyPrice
#print axioms AuxiliaryFamilyPrice.pass
#print axioms AuxiliaryFamilyPrice.active
