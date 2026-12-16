module

public import BitTapeGenusWord
public import BitTapeOffer
public import BitTapeDFSLoop
public import BitTapeObserveReader

@[expose] public section

/-! Header-preserving prefix encoding and chronological replay. -/
noncomputable section
namespace BitTape.ScanReader
open BitXCode (T)
open BitYCost (Within)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open TreeIO (tape frame)

def reverseCode : T :=
  .branch (.fst .arg) (.snd .arg)
    (.app .self (.mk (.snd (.fst .arg)) (.mk (.fst (.fst .arg)) (.snd .arg))))

theorem reverse (a b : List Bool) (ρ : T) :
    Within reverseCode (frame reverseCode (.pair (.bits a) (.bits b)) ρ)
      (.bits (a.reverse++b)) ((a.length+1)*24) := by
  induction a generalizing b with
  | nil => exact (Within.arg.left.no Within.arg.right).mono (by simp)
  | cons d a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (Within.arg.left.yes (Within.self.app
      (Within.arg.left.right.mk (Within.arg.left.left.mk Within.arg.right)) (ih (d::b)))).mono
      (by omega)

def link : Link Port Port where
  toSlot
    | .x => some .x
    | .second => some .second
    | _ => none
  fromSlot
    | .x => some .x
    | .second => some .second
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl


def state (w : List Bool) (x : T) (b : Bool) := setup (tape x) (bits w.reverse) [] (bin b.toNat)

end BitTape.ScanReader
#print axioms BitTape.ScanReader.reverse
