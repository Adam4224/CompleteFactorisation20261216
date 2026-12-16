module

public import BitTapeDFSPending
public import BitTapeDFSBranch

@[expose] public section

/-! A single loop calls the same node splitter on each pending input.
Only calls of that splitter can consume bits. -/
namespace BitTape.DFS
open BitTape.Compact (bin)
open BitXHeap (Word)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def wire : Link Port Stack where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | .inr _ => none
  forward := by intro i j h;cases h;rfl
  backward := by rintro (i|i) j h <;> cases h; rfl

def lap (B : Node) := ((action .pop).draw.seq (wire.drawSub B)).seq (action .branch).draw
def loop (B : Node) := (lap B).again (.inr .pending)

def outer : Link Stack Bool where
  toSlot
    | .inr .original => some false
    | .inr .output => some true
    | _ => none
  fromSlot
    | false => some (.inr .original)
    | true => some (.inr .output)
  forward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def body (B : Node) := ((action .first).draw.seq (loop B)).seq (action .drain).draw
def program (B : Node) := outer.drawSub (body B)

abbrev Travel (B : Node) := (lap B).Travel (.inr .pending)
def fee (n : ℕ) := 12*(n.size+1)

variable {B : Node} {n a b k : ℕ} {bs : Word} (s p r : L)

theorem nonempty (n : ℕ) : idle s (record n++p) r (.inr .pending) ≠ [] := by
  change record n++p ≠ []
  simp [record]

theorem one_leaf (h : B.Exec (source n) (result n none) bs k) :
    Travel B (idle s (record n++p) r) (idle s p ((serial [n]).reverse++r)) bs (k+fee n) := by
  have c := wire.drawRun h (m:=call s p r n) (s:=call s p r n)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intros;rfl)
  have x := (((popRecord s p r n).draw.seq c).seq (leaf s p r n).draw).travel (nonempty s p r n)
  rw [List.append_nil,List.nil_append] at x
  exact x.mono (by unfold fee;omega)

theorem one_split (h : B.Exec (source n) (result n (some (a,b))) bs k)
    (ha : 1<a) (hb : 1<b) (e : a*b=n) :
    Travel B (idle s (record n++p) r) (idle s (record a++(record b++p)) r) bs (k+fee n) := by
  have c := wire.drawRun h (m:=call s p r n) (s:=st s (bin n) (bin a) (bin b) p r [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (i|i) t; exact False.elim (by cases t); cases i <;> rfl)
  have x := (((popRecord s p r n).draw.seq c).seq
    (split_exec s p r n a b ha).draw).travel (nonempty s p r n)
  rw [List.append_nil,List.nil_append] at x
  have aa := Nat.size_le_size (show a≤n by rw [←e]; exact Nat.le_mul_of_pos_right _ (by omega))
  have bb := Nat.size_le_size (show b≤n by rw [←e]; exact Nat.le_mul_of_pos_left _ (by omega))
  exact x.mono (by unfold fee;omega)

def overhead (n : ℕ) (y : L) := 2*n.size+y.length+7

theorem complete {y : L}
    (h : Travel B (idle (bin n) (record n) []) (idle (bin n) [] y.reverse) bs k) :
    (program B).Exec (start n) (finish n y) bs (k+overhead n y) := by
  have g := (((first n).draw.seq (h.exit rfl)).seq (finish_exec (bin n) y).draw)
  rw [List.append_nil,List.nil_append] at g
  have a : (body B).Exec (idle (bin n) [] []) (st (bin n) [] [] [] [] [] y)
      bs (k+overhead n y) := g.mono (by unfold overhead;omega)
  apply outer.drawRun a
  · rintro (i|i) <;> cases i <;> rfl
  · rintro (i|i) <;> cases i <;> rfl
  · intro i e; cases i <;> cases e

end BitTape.DFS
#print axioms BitTape.DFS.complete
