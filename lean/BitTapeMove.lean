module

public import BitTapeLink
public import BitTapeErase
public import BitTapePad

@[expose] public section

namespace BitTape.Block
variable {I : Type} [DecidableEq I] {m s : Store I Cell} {a : List Cell}

def clearLink (i : I) : Link Bool I where
  toSlot b := if b then none else some i
  fromSlot j := if j=i then some false else none
  forward := by rintro (_|_) j h <;> simp at h; subst j; simp
  backward := by intro j b h; split at h <;> cases h; simp_all

def clear (i : I) := (clearLink i).call Erase.rule .left .done Erase.stopped

theorem clear_exec (i : I) (x : m i = a) (z : s i = [])
    (other : ∀ j,j ≠ i → m j = s j) :
    (clear i).Exec m s (a.length+2) := by
  apply (clearLink i).invoke Erase.stopped (Erase.run a [])
  · rintro (_|_) <;> simp [Link.get,clearLink,Erase.store,x]
  · rintro (_|_) <;> simp [Link.get,clearLink,Erase.store,z]
  · intro j h
    exact other j (by intro e; simp [e,clearLink] at h)

def copyLink (i j : I) (ne : i ≠ j) : Link Pad.Stack I where
  toSlot
    | .src => some j
    | .skeleton => some i
    | _ => none
  fromSlot t := if t=i then some .skeleton else if t=j then some .src else none
  forward := by intro a t h; cases a <;> cases h <;> simp [Ne.symm ne]
  backward := by intro t a h; split_ifs at h <;> cases h <;> simp_all

def copy (i j : I) (ne : i ≠ j) := (copyLink i j ne).call Pad.rule .start .done Pad.stopped

theorem copy_exec (i j : I) (ne : i ≠ j) (x : m i = a) (empty : m j = [])
    (out : s j = a) (other : ∀ t,t ≠ j → m t = s t) :
    (copy i j ne).Exec m s (3*a.length+4) := by
  have h := Pad.runs [] a
  simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.nil_append] at h
  apply (copyLink i j ne).invoke Pad.stopped h
  · intro t; cases t <;> simp [Link.get,copyLink,Pad.store,x,empty]
  · intro t; cases t <;> simp [Link.get,copyLink,Pad.store,out,←other i ne,x]
  · intro t h
    exact other t (by intro e; simp [e,copyLink,Ne.symm ne] at h)

def move (i j : I) (ne : i ≠ j) := (copy i j ne).seq (clear i)

theorem move_exec (i j : I) (ne : i ≠ j) (x : m i = a) (empty : m j = [])
    (z : s i = []) (out : s j = a) (other : ∀ t,t ≠ i → t ≠ j → m t = s t) :
    (move i j ne).Exec m s (4*a.length+7) := by
  let v := fun t => if t=j then a else m t
  have c := copy_exec (s:=v) i j ne x empty (by simp [v]) (by intro t h; simp [v,h])
  have e := clear_exec (m:=v) i (a:=a) (by simp [v,ne,x]) z (by
    intro t h
    by_cases g : t=j
    · simp [v,g,out]
    · simp [v,g,other t h g])
  exact (c.seq e).mono (by omega)

end BitTape.Block
#print axioms BitTape.Block.move_exec
