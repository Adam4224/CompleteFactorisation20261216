module

public import AuxiliaryExecutedFrame
public import AuxiliaryPrintedFieldSupply

@[expose] public section

/-! Astra 6.2. Run the actual printed auxiliary field and row chain.
Carry moves to the next row without making a rank draw; each actual
child consumes its own padding coordinate of the next-row family. -/
noncomputable section
namespace AuxiliaryExecutedTree
open Finset FifthIncoming FifthPrintedStoppedSource AuxiliaryPrintedProfile AuxiliaryPrintedScales
open AuxiliaryExecutedFrame AuxiliaryPrintedFieldSupply
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome Tape)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

abbrev Key (N : ℕ) := Σ q : AuxiliaryCleanTape.Child first N,ZMod q.val

def pointMode {N : ℕ} (k : Key N) : Mode := .internal k.1.val k.2

def searchDomain (N Q r : ℕ) (R : Row) (m : Mode) :=
  m.domain (height d N) (width R N) Q r

def FamilyTape (N Q r : ℕ) : List Row→Type
  | [] => PUnit
  | R::rs => FamilyTape N Q r rs ×
      ((k : Key N)→FrameTape N R (searchDomain N Q r R (pointMode k)) (FamilyTape N Q r rs))

set_option maxHeartbeats 7000000 in
instance familyFinite (N Q r : ℕ) (rows : List Row) : Fintype (FamilyTape N Q r rows) := by
  induction rows with
  | nil => exact inferInstanceAs (Fintype PUnit)
  | cons R rs ih =>
    letI : Fintype (FamilyTape N Q r rs) := ih
    letI : DecidableEq (Key N) := Classical.decEq _
    change Fintype (FamilyTape N Q r rs ×
      ((k : Key N)→FrameTape N R (searchDomain N Q r R (pointMode k)) (FamilyTape N Q r rs)))
    infer_instance

def runInternal {n : ℕ} (N Q r : ℕ) (F : FieldIncidences.Form n) (fieldBad : ℤ) :
    (rows : List Row)→Key N→FamilyTape N Q r rows→Outcome N Word
  | [],_,_ => .failed
  | R::rs,k,bits =>
    if k.1.val≤parentCap R N then
      if k.1.val≤childCap R N then
        runInternal N Q r F fieldBad rs k bits.1
      else
        let m := pointMode k
        let D := searchDomain N Q r R m
        AuxiliaryExecutedFrame.run (C:=FamilyTape N Q r rs) N R m Q r D F fieldBad
          (fun q s t=> if h:q∈AuxiliaryCleanTape.children first N then
            runInternal N Q r F fieldBad rs ⟨⟨q,h⟩,s⟩ t else .failed)
          (bits.2 k)
    else .failed

def descend {n : ℕ} (N Q r : ℕ) (F : FieldIncidences.Form n) (fieldBad : ℤ)
    (rows : List Row) (q : ℕ) (s : ZMod q) (bits : FamilyTape N Q r rows) : Outcome N Word :=
  if h:q∈AuxiliaryCleanTape.children first N then
    runInternal N Q r F fieldBad rows ⟨⟨q,h⟩,s⟩ bits
  else .failed

theorem pass {N n Q r : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ) (R : Row) (rs : List Row)
    (k : Key N) (bits : FamilyTape N Q r (R::rs))
    (inside : k.1.val≤parentCap R N) (under : k.1.val≤childCap R N) :
    runInternal N Q r F fieldBad (R::rs) k bits=runInternal N Q r F fieldBad rs k bits.1 := by
  simp only [runInternal,if_pos inside,if_pos under]

theorem active {N n Q r : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ) (R : Row) (rs : List Row)
    (k : Key N) (bits : FamilyTape N Q r (R::rs))
    (inside : k.1.val≤parentCap R N) (above : childCap R N<k.1.val) :
    runInternal N Q r F fieldBad (R::rs) k bits =
      AuxiliaryExecutedFrame.run (C:=FamilyTape N Q r rs) N R (pointMode k) Q r (searchDomain N Q r R (pointMode k)) F fieldBad
        (descend N Q r F fieldBad rs) (bits.2 k) := by
  simp only [runInternal,if_pos inside,if_neg (not_le_of_gt above)]
  rfl

abbrev SourceTape (N Q r p : ℕ) :=
  FrameTape N first (searchDomain N Q r first (.source p)) (FamilyTape N Q r rest)

def source {n : ℕ} (N Q r p : ℕ) (F : FieldIncidences.Form n) (fieldBad : ℤ)
    (bits : SourceTape N Q r p) : Outcome N Word :=
  if p.Prime ∧ baseCap N<p ∧ p≤parentCap first N then
    AuxiliaryExecutedFrame.run (C:=FamilyTape N Q r rest) N first (.source p) Q r (searchDomain N Q r first (.source p)) F fieldBad
      (descend N Q r F fieldBad rest) bits
  else .failed

theorem sourceEq {N n Q r p : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ)
    (bits : SourceTape N Q r p) (prime : p.Prime) (lo : baseCap N<p) (hi : p≤parentCap first N) :
    source N Q r p F fieldBad bits =
      AuxiliaryExecutedFrame.run (C:=FamilyTape N Q r rest) N first (.source p) Q r (searchDomain N Q r first (.source p)) F fieldBad
        (descend N Q r F fieldBad rest) bits := by
  have gate : p.Prime ∧ baseCap N<p ∧ p≤parentCap first N := ⟨prime,lo,hi⟩
  simp only [source,if_pos gate]

end AuxiliaryExecutedTree
#print axioms AuxiliaryExecutedTree.pass
#print axioms AuxiliaryExecutedTree.active
#print axioms AuxiliaryExecutedTree.sourceEq
