module

public import BitTapeReduceEmit

@[expose] public section

/-! Comparisons and XOR use only a fixed flag. Each iteration
removes exactly one key bit or one coefficient from each stream. -/
namespace BitTape.Reduce
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

def after (f : Bool) : PC := if f then .add else .more

theorem compare (a b : List Bool) (len : a.length=b.length) (flag : Bool) (x y t s : L) :
    Run (.cmp flag) (bank (bits a ++ .sep :: x) (bits b ++ .sep :: y) t s)
      (after (flag && (a == b)))
      (bank x y (.sep :: ((bits b).reverse ++ t)) (.sep :: ((bits a).reverse ++ s)))
      (a.length+1) := by
  induction a generalizing b flag t s with
  | nil =>
    cases b with
    | nil =>
      cases flag <;> exact Runs.one rfl (by intro i; cases i <;> rfl)
    | cons => simp at len
  | cons c a ih =>
    cases b with
    | nil => simp at len
    | cons d b =>
      have first : Run (.cmp flag)
          (bank (bits (c::a) ++ .sep :: x) (bits (d::b) ++ .sep :: y) t s)
          (.cmp (flag && (c == d))) (bank (bits a ++ .sep :: x) (bits b ++ .sep :: y)
            (.bit d :: t) (.bit c :: s)) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      have h := first.trans (ih b (Nat.succ.inj len) _ _ _)
      have key : (flag && (c == d) && (a == b)) = (flag && ((c::a) == (d::b))) := by
        simp [Bool.and_assoc]
      rw [key] at h
      simpa only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.length_cons,Nat.one_add] using h

theorem add (a b : List Bool) (len : a.length=b.length) (x y t s : L) :
    Run .add (bank (bits a ++ .last :: x) (bits b ++ .last :: y) t s) .clear
      (bank (.last :: x) y ((bits (List.zipWith Bool.xor b a)).reverse ++ t) s)
      (a.length+1) := by
  induction a generalizing b t with
  | nil =>
    cases b with
    | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
    | cons => simp at len
  | cons c a ih =>
    cases b with
    | nil => simp at len
    | cons d b =>
      have first : Run .add
          (bank (bits (c::a) ++ .last :: x) (bits (d::b) ++ .last :: y) t s)
          .add (bank (bits a ++ .last :: x) (bits b ++ .last :: y)
            (.bit (d ^^ c) :: t) s) 1 :=
        Runs.one rfl (by intro i; cases i <;> rfl)
      simpa only [bits,List.zipWith_cons_cons,List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.length_cons,Nat.one_add] using
        first.trans (ih b (Nat.succ.inj len) _)

theorem same (a b : List Bool) (len : a.length=b.length) (x y t s : L) :
    Run .add (bank (bits a ++ .last :: x) (bits b ++ .last :: y) t s) .fold
      (bank (t.reverse ++ bits (List.zipWith Bool.xor b a) ++ .last :: x) y [] [])
      (2*a.length+s.length+t.length+3) := by
  have one := add a b len x y t s
  have two := one.trans (clear _ _ _ _)
  have three := two.trans (emit _ _ _)
  simp only [List.reverse_append,List.reverse_reverse,List.append_assoc,
    List.length_append,List.length_reverse] at three ⊢
  apply three.mono
  simp only [bits,List.length_map,List.length_zipWith,len,min_self]
  omega

end BitTape.Reduce
#print axioms BitTape.Reduce.compare
#print axioms BitTape.Reduce.same
