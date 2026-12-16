module

public import BitTapePrivateSourceHeader
public import BitTapeGenusWord

@[expose] public section

/-! Bounds for the isolated source packet, the accumulated child word
and a pending continuation stack. The word list is stored once per frame. -/
namespace BitTape.Private.Source
open BitXCode (T num)
open TreeIO (width)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open BitYPrivate (listTree)

variable {N : ℕ}

theorem bits_lower (w : List Bool) : w.length+1≤width (.bits w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have b : 1≤width (.bit a) := by cases a <;> decide
    change (a::w).length+1≤width (.pair (.bit a) (.bits w))
    rw [TreeIO.pair_width,List.length_cons]
    omega

theorem num_lower (a : ℕ) : a.size+1≤width (num a) := by
  simpa only [num,BitXHeap.encode_length] using bits_lower (BitXHeap.encode a.size a)

theorem tree_lower (t : T) : 1≤width t := by
  cases t
  · rfl
  · rw [TreeIO.pair_width]; omega

theorem width_left (t : T) : width t.left≤width t := by
  cases t
  · exact le_rfl
  · simp only [T.left,TreeIO.pair_width]; omega

theorem width_right (t : T) : width t.right≤width t := by
  cases t
  · exact le_rfl
  · simp only [T.right,TreeIO.pair_width]; omega

theorem word_append (x y : Word) : width (Log.wordTree (x++y))+1=width (Log.wordTree x)+width (Log.wordTree y) := by
  induction x with
  | nil => simp [Log.wordTree,listTree,TreeIO.nil_width]; omega
  | cons a x ih =>
    change width (.pair (Log.atomTree a) (Log.wordTree (x++y)))+1 =
      width (.pair (Log.atomTree a) (Log.wordTree x))+width (Log.wordTree y)
    simp only [TreeIO.pair_width]
    omega

theorem word_lower (w : Word) : w.length+1≤width (Log.wordTree w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (a::w).length+1≤width (.pair (Log.atomTree a) (Log.wordTree w))
    rw [TreeIO.pair_width,List.length_cons]
    omega

theorem take_width (q : ℕ) (qs : List ℕ) : width (labelList qs)≤width (labelList (q::qs)) :=
  width_right (labelList (q::qs))

theorem plan_atom {a : Atom} {qs : List ℕ} {W : ℕ} (hp : width (Trial.tree (.run a qs))≤W) :
    width (Log.atomTree a)≤W := ((width_left (Trial.tree (.run a qs)).right).trans (width_right _)).trans hp

theorem plan_labels {a : Atom} {qs : List ℕ} {W : ℕ} (hp : width (Trial.tree (.run a qs))≤W) :
    width (labelList qs)≤W := ((width_right (Trial.tree (.run a qs)).right).trans (width_right _)).trans hp

theorem point_width {a : Atom} {W : ℕ} (ha : width (Log.atomTree a)≤W) : a.point.1.size+a.point.2.size≤W := by
  have h := ((width_left (Log.atomTree a).right).trans (width_right _)).trans ha
  change width (.pair (num a.point.1) (num a.point.2))≤W at h
  rw [TreeIO.pair_width] at h
  have x := num_lower a.point.1
  have y := num_lower a.point.2
  omega

theorem state_width {req : T} {raw alg cand room : ℕ} {W : ℕ} (h : width (spec req raw alg cand room)≤W) :
    raw.size≤W ∧ alg.size≤W ∧ cand.size≤W ∧ room.size≤W := by
  simp only [spec,TreeIO.pair_width] at h
  have a := num_lower raw
  have b := num_lower alg
  have c := num_lower cand
  have d := num_lower room
  omega

def continuationWidth (W room : ℕ) := 8*W+room*(W+1)+20

theorem waiting_width {d : T} {a : Atom} {qs : List ℕ} {m W room : ℕ} {acc : Word}
    (hd : width d≤W) (ha : width (Log.atomTree a)≤W) (hq : width (labelList qs)≤W)
    (hm : m.size≤W) (hw : width (Log.wordTree acc)≤room*(W+1)+1) :
    width (waiting d a qs m acc)+1≤continuationWidth W room := by
  have y := BitTape.Genus.width_num m
  -- The encoded fuel is charged by its bit length, and the remaining labels share a single tree.
  simp only [waiting,TreeIO.pair_width,continuationWidth]
  have h : width (num m)≤4*W+1 := by omega
  omega

end BitTape.Private.Source
