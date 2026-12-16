module

public import BitTapeReduceCompare
public import BitTapeMergeWidth

@[expose] public section

/-! One insertion into a right-folded stream. No input order
assumption is needed for the adjacent-key computation. -/
namespace BitTape.Reduce
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

def plus (a b : Row) : Row := (a.1, List.zipWith Bool.xor a.2 b.2)

def insert (a : Row) : List Row → List Row
  | [] => [a]
  | b::bs => if a.1=b.1 then plus a b :: bs else a :: b :: bs

def squash (xs : List Row) := xs.foldr insert []

def header (w i : ℕ) : L := .mark :: (bits (high i w) ++ [.sep])

@[simp] theorem header_size (w i : ℕ) : (header w i).length = w+2 := by
  simp [header,bits,high,low]

theorem row_form (w : ℕ) (a : Row) (xs : L) :
    row w a ++ xs = header w a.1 ++ (bits a.2 ++ .last :: xs) := by
  simp [row,recBody,header]

theorem start_pair (a b : Row) (w : ℕ) (x y : L)
    (ha : a.1 < 2^w) (hb : b.1 < 2^w) :
    Run .fold (bank (row w b ++ x) (row w a ++ y) [] [])
      (if a.1=b.1 then .add else .more)
      (bank (bits b.2 ++ .last :: x) (bits a.2 ++ .last :: y)
        (header w a.1).reverse (header w b.1).reverse) (1+(w+1)) := by
  let u := high b.1 w
  let v := high a.1 w
  let tail := fun (p : Row) (r : L) => bits p.2 ++ .last :: r
  have read : Run .fold (bank (row w b ++ x) (row w a ++ y) [] []) (.cmp true)
      (bank (bits u ++ .sep :: tail b x) (bits v ++ .sep :: tail a y) [.mark] [.mark]) 1 := by
    simp only [row_form,header,List.cons_append,List.append_assoc]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  have len : u.length = v.length := by simp [u,v,high,low]
  have bound : u.length = w := by simp [u,high,low]
  have cond : after (true && (u == v)) = if a.1=b.1 then .add else .more := by
    have iff : u = v ↔ a.1 = b.1 :=
      ⟨fun e => (Merge.high_inj hb ha e).symm, fun e => congrArg (fun i => high i w) e.symm⟩
    simp [after,iff]
  have go := read.trans (compare u v len true (tail b x) (tail a y) [.mark] [.mark])
  rw [cond,bound] at go
  simpa only [header,List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,List.cons_append,
    List.append_assoc,tail,u,v] using go

theorem nonempty (a b : Row) (w : ℕ) (x y : L)
    (ha : a.1 < 2^w) (hb : b.1 < 2^w) (len : a.2.length=b.2.length) :
    Run .fold (bank (row w b ++ x) (row w a ++ y) [] []) .fold
      (bank (if a.1=b.1 then row w (plus a b) ++ x
             else row w a ++ (row w b ++ x)) y [] []) (4*((row w a).length+1)) := by
  have h := start_pair a b w x y ha hb
  by_cases eq : a.1=b.1
  · rw [ite_eq_left eq] at h ⊢
    have r := h.trans (same b.2 a.2 len.symm x y _ _)
    rw [List.reverse_reverse,List.append_assoc] at r
    simp only [row_form,plus] at r ⊢
    apply r.mono
    simp only [List.length_reverse,header_size,row_size,len]
    omega
  · rw [ite_eq_right eq] at h ⊢
    have r := h.trans (unequal (bits a.2) (bits b.2 ++ .last :: x) y _ _ (by simp [bits]))
    rw [List.reverse_reverse,List.reverse_reverse,List.append_assoc] at r
    simp only [row_form] at r ⊢
    apply r.mono
    simp only [List.length_reverse,header_size,row_size,bits,List.length_map]
    omega

end BitTape.Reduce
#print axioms BitTape.Reduce.nonempty
