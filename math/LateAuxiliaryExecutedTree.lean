module

public import LateAuxiliaryExecutedFrame
public import AuxiliaryFamilyPrice

@[expose] public section

/-! Astra 6.2. Execute the actual late auxiliary list on one field,
carrying the exact root through inactive rows and allocating fresh
ordered-child blocks within each active transaction. -/
noncomputable section
namespace LateAuxiliaryExecutedTree
open Finset FifthIncoming FifthPrintedStoppedSource LateAuxiliarySchedule
open LateAuxiliaryExecutedSchedule (rest)
open LateAuxiliaryExecutedFrame (FrameTape)
open AuxiliaryExecutedFrame (Mode)
open AuxiliaryScheduleBounds (intervalPrimes)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 19200
set_option maxHeartbeats 5700000

def children (j : ℕ) (R : Row) (N : ℕ) :=
  intervalPrimes (baseCut j N) (childAt j R N)

abbrev Child (j : ℕ) (R : Row) (N : ℕ) := (children j R N : Type)

theorem childData {j N : ℕ} {R : Row} (q : Child j R N) :
    q.val.Prime ∧ baseCut j N<q.val ∧ q.val≤childAt j R N := by
  obtain ⟨bounds,prime⟩ := mem_filter.mp q.property
  exact ⟨prime,(mem_Ioc.mp bounds).1,(mem_Ioc.mp bounds).2⟩

instance {j N : ℕ} {R : Row} (q : Child j R N) : NeZero q.val := ⟨(childData q).1.ne_zero⟩

theorem child_of_le {j N q : ℕ} {R : Row} (prime : q.Prime) (above : baseCut j N<q)
    (below : q≤childAt j R N) : q∈children j R N :=
  mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,below⟩,prime⟩

abbrev Key (j N : ℕ) := Σ q : Child j (first j) N,ZMod q.val

def pointMode {j N : ℕ} (k : Key j N) : Mode := .internal k.1.val k.2

def searchDomain (j N Q r : ℕ) (R : Row) (m : Mode) :=
  m.domain (fieldHeight j N) (widthAt j R N) Q r

def FamilyTape (j N Q r : ℕ) : List Row→Type
  | [] => PUnit
  | R::rs => FamilyTape j N Q r rs ×
      ((k : Key j N)→FrameTape j N R (searchDomain j N Q r R (pointMode k)) (FamilyTape j N Q r rs))

instance familyFinite (j N Q r : ℕ) : ∀rs,Fintype (FamilyTape j N Q r rs)
  | [] => inferInstanceAs (Fintype PUnit)
  | R::rs =>
    letI : Fintype (FamilyTape j N Q r rs) := familyFinite j N Q r rs
    letI : DecidableEq (Key j N) := Classical.decEq _
    inferInstanceAs (Fintype (FamilyTape j N Q r rs ×
      ((k : Key j N)→FrameTape j N R (searchDomain j N Q r R (pointMode k)) (FamilyTape j N Q r rs))))

def runInternal {n : ℕ} (j N Q r : ℕ) (F : FieldIncidences.Form n) (fieldBad : ℤ) :
    (rows : List Row)→Key j N→FamilyTape j N Q r rows→Outcome N Word
  | [],_,_ => .failed
  | R::rs,k,bits =>
    if k.1.val≤parentAt j R N then
      if k.1.val≤childAt j R N then
        runInternal j N Q r F fieldBad rs k bits.1
      else
        let m := pointMode k
        let D := searchDomain j N Q r R m
        LateAuxiliaryExecutedFrame.run (C:=FamilyTape j N Q r rs) j N R m Q r D F fieldBad
          (fun q s t=> if h:q∈children j (first j) N then
            runInternal j N Q r F fieldBad rs ⟨⟨q,h⟩,s⟩ t else .failed)
          (bits.2 k)
    else .failed

def descend {n : ℕ} (j N Q r : ℕ) (F : FieldIncidences.Form n) (fieldBad : ℤ)
    (rows : List Row) (q : ℕ) (s : ZMod q) (bits : FamilyTape j N Q r rows) : Outcome N Word :=
  if h:q∈children j (first j) N then
    runInternal j N Q r F fieldBad rows ⟨⟨q,h⟩,s⟩ bits
  else .failed

theorem pass {j N n Q r : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ) (R : Row) (rs : List Row)
    (k : Key j N) (bits : FamilyTape j N Q r (R::rs))
    (inside : k.1.val≤parentAt j R N) (under : k.1.val≤childAt j R N) :
    runInternal j N Q r F fieldBad (R::rs) k bits=runInternal j N Q r F fieldBad rs k bits.1 := by
  simp only [runInternal,if_pos inside,if_pos under]

theorem active {j N n Q r : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ) (R : Row) (rs : List Row)
    (k : Key j N) (bits : FamilyTape j N Q r (R::rs))
    (inside : k.1.val≤parentAt j R N) (above : childAt j R N<k.1.val) :
    runInternal j N Q r F fieldBad (R::rs) k bits =
      LateAuxiliaryExecutedFrame.run (C:=FamilyTape j N Q r rs) j N R (pointMode k) Q r (searchDomain j N Q r R (pointMode k)) F fieldBad
        (descend j N Q r F fieldBad rs) (bits.2 k) := by
  simp only [runInternal,if_pos inside,if_neg (not_le_of_gt above)]
  rfl

abbrev SourceTape (j N Q r p : ℕ) :=
  FrameTape j N (first j) (searchDomain j N Q r (first j) (.source p)) (FamilyTape j N Q r (rest j))

def source {n : ℕ} (j N Q r p : ℕ) (F : FieldIncidences.Form n) (fieldBad : ℤ)
    (bits : SourceTape j N Q r p) : Outcome N Word :=
  if p.Prime ∧ baseCut j N<p ∧ p≤parentAt j (first j) N then
    LateAuxiliaryExecutedFrame.run (C:=FamilyTape j N Q r (rest j)) j N (first j) (.source p) Q r (searchDomain j N Q r (first j) (.source p)) F fieldBad
      (descend j N Q r F fieldBad (rest j)) bits
  else .failed

theorem sourceEq {j N n Q r p : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ)
    (bits : SourceTape j N Q r p) (prime : p.Prime) (lo : baseCut j N<p) (hi : p≤parentAt j (first j) N) :
    source j N Q r p F fieldBad bits =
      LateAuxiliaryExecutedFrame.run (C:=FamilyTape j N Q r (rest j)) j N (first j) (.source p) Q r (searchDomain j N Q r (first j) (.source p)) F fieldBad
        (descend j N Q r F fieldBad (rest j)) bits := by
  simp only [source,if_pos (And.intro prime (And.intro lo hi))]

end LateAuxiliaryExecutedTree
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutedTree.pass
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutedTree.active
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutedTree.sourceEq
