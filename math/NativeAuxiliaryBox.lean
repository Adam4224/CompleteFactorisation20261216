module

public import NativeReturnedBox
public import AuxiliaryReturnedFactors

@[expose] public section

/-! Astra 6.2. Bound the coordinates of each executed auxiliary atom by a
width from its own fixed row schedule. -/
noncomputable section
namespace NativeAuxiliaryBox

open NativeReturnedBox AuxiliaryExecutedFrame AuxiliaryExecutedTree AuxiliaryReturnedTrace
open AuxiliaryReturnedFactors AuxiliaryPrintedProfile AuxiliaryPrintedScales AuxiliaryPrintedFieldSupply
open MainInternalRequestLoop MainInternalChildLoop
open scoped Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 13000

def assumedWidth (N : ℕ) : List Row → ℕ
  | [] => 0
  | r::rs => max (width r N) (assumedWidth N rs)

def sourceWidth (N : ℕ) := assumedWidth N (first::rest)

private theorem head {N Q r : ℕ} {R : Row} {m : Mode} {v : FieldIncidences.Point}
    (h : v ∈ searchDomain N Q r R m) : Box (width R N) v := by
  cases m <;> exact raw_box h

theorem descendants {N n Q r : ℕ} (form : FieldIncidences.Form n) (bad : ℤ) :
    ∀ (rows : List Row) (k : Key N) (t : FamilyTape N Q r rows) (W : Word),
      runInternal N Q r form bad rows k t = .row W → Within (assumedWidth N rows) W := by
  intro rows
  induction rows with
  | nil =>
    intro k t W ret
    simp only [runInternal] at ret <;> cases ret
  | cons R rows ih =>
    intro k t W ret
    by_cases cap : k.1.val ≤ parentCap R N
    · by_cases carry : k.1.val ≤ childCap R N
      · rw [pass form bad R rows k t cap carry] at ret
        exact within_mono (le_max_right (width R N) _) (ih k t.1 W ret)
      · rw [active form bad R rows k t cap (Nat.lt_of_not_ge carry)] at ret
        let m := pointMode k
        let go := descend N Q r form bad rows
        obtain ⟨v,rat,alg,ws,inside,_,_,_,shape,children⟩ :=
          frame R m Q r (searchDomain N Q r R m) form bad go (t.2 k) W ret
        have b := head inside
        have all : Within (assumedWidth N rows) ws.flatten := by
          intro a ha
          refine everyJoined _ children (fun z => Box (assumedWidth N rows) z.point) ?_ a ha
          intro q _ w tr
          obtain ⟨tape,done⟩ := tr
          dsimp only [go, descend] at done
          split at done
          · exact ih _ tape w done
          · cases done
        intro a ha
        rw [shape, restoredCons] at ha
        rcases List.mem_cons.mp ha with eq|back
        · subst a
          change Box (max (width R N) (assumedWidth N rows)) v
          exact ⟨b.1.trans (le_max_left _ _), b.2.trans (le_max_left _ _)⟩
        · exact within_mono (le_max_right (width R N) _) all a back
    · simp only [runInternal, if_neg cap] at ret <;> cases ret

theorem source {N n Q r p : ℕ} (form : FieldIncidences.Form n) (bad : ℤ)
    (t : SourceTape N Q r p) (W : Word) (ret : AuxiliaryExecutedTree.source N Q r p form bad t = .row W) :
    Within (sourceWidth N) W := by
  by_cases gate : p.Prime ∧ baseCap N<p ∧ p≤parentCap first N
  · rw [sourceEq form bad t gate.1 gate.2.1 gate.2.2] at ret
    let m := Mode.source p
    let go := descend N Q r form bad rest
    obtain ⟨v,rat,alg,ws,inside,_,_,_,shape,children⟩ :=
      frame first m Q r (searchDomain N Q r first m) form bad go t W ret
    have b := head inside
    have all : Within (assumedWidth N rest) ws.flatten := by
      intro a ha
      refine everyJoined _ children (fun z => Box (assumedWidth N rest) z.point) ?_ a ha
      intro q _ w tr
      obtain ⟨tape,done⟩ := tr
      dsimp only [go, descend] at done
      split at done
      · exact descendants form bad rest _ tape w done
      · cases done
    intro a ha
    rw [shape, restoredCons] at ha
    rcases List.mem_cons.mp ha with eq|back
    · subst a
      change Box (max (width first N) (assumedWidth N rest)) v
      exact ⟨b.1.trans (le_max_left _ _), b.2.trans (le_max_left _ _)⟩
    · exact within_mono (le_max_right (width first N) _) all a back
  · simp only [AuxiliaryExecutedTree.source, if_neg gate] at ret <;> cases ret

end NativeAuxiliaryBox
