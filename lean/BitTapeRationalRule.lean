module

public import BitTapeReduceHead
public import BitTapeNatBits

@[expose] public section

/-! Integer accumulation on sorted records. The reversal, unequal
key branch and comparison use Reduce's tape layout. On equal keys
the finite control copies one framed label, then ripple-adds the
fixed-width low-first magnitudes. -/
namespace BitTape.Rational
open BitTape.Reduce (Stack L bank setup both idle row recBody output_eq row_size no_last header header_size row_form)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 700000

inductive PC where
  | start | flip | fold | cmp (same : Bool) | more | header | value
  | add (carry : Bool) | clear | restore | emit | done
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.start,.flip,.fold,.cmp false,.cmp true,.more,.header,.value,.add false,.add true,
    .clear,.restore,.emit,.done},by
      intro i
      cases i with
      | cmp b | add b => cases b <;> simp
      | _ => simp⟩

def rule : Rule Stack Cell PC
  | .start,h =>
    match h .main with
    | none => (.fold,idle)
    | some c =>
      (if c = .last then .flip else .start,bank .pop .stay (.push c) .stay)
  | .flip,h =>
    match h .temp with
    | none => (.start,idle)
    | some c => (.flip,bank .stay (.push c) .pop .stay)
  | .fold,h =>
    match h .back,h .main with
    | none,_ => (.done,idle)
    | some .mark, some .mark => (.cmp true,both .mark .mark)
    | _,_ => (.more,idle)
  | .cmp same,h =>
    match h .main,h .back with
    | some (.bit x), some (.bit y) =>
      (.cmp (same && (x == y)),both (.bit x) (.bit y))
    | some .sep, some .sep =>
      (if same then .header else .more,both .sep .sep)
    | _,_ => (.done,idle)
  | .more,h =>
    match h .back with
    | none => (.done,idle)
    | some c => (if c = .last then .restore else .more,bank .stay .pop (.push c) .stay)
  | .header,h =>
    match h .main,h .back with
    | some (.bit b), some (.bit _) =>
      (if b then .value else .add false,bank .pop .pop (.push (.bit b)) .stay)
    | _,_ => (.done,idle)
  | .value,h =>
    match h .main,h .back with
    | some (.bit b), some (.bit _) => (.header,bank .pop .pop (.push (.bit b)) .stay)
    | _,_ => (.done,idle)
  | .add carry,h =>
    match h .main,h .back with
    | some (.bit x), some (.bit y) =>
      let d := Rect.addDigit x y carry
      (.add d.2,bank .pop .pop (.push (.bit d.1)) .stay)
    | some .last, some .last => (.clear,bank .stay .pop .stay .stay)
    | _,_ => (.done,idle)
  | .clear,h =>
    match h .save with
    | some _ => (.clear,bank .stay .stay .stay .pop)
    | none => (.emit,idle)
  | .restore,h =>
    match h .save with
    | some c => (.restore,bank (.push c) .stay .stay .pop)
    | none => (.emit,idle)
  | .emit,h =>
    match h .temp with
    | some c => (.emit,bank (.push c) .stay .pop .stay)
    | none => (.fold,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _ => rfl

abbrev Run := Runs rule

theorem grab (a x y t : L) (h : Cell.last ∉ a) :
    Run .start (bank (a ++ .last :: x) y t []) .flip
      (bank x y (.last :: (a.reverse ++ t)) []) (a.length+1) := by
  induction a generalizing t with
  | nil =>
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    obtain ⟨ne,fresh⟩ := not_or.mp (mt List.mem_cons.mpr h)
    have first : Run .start (bank (c :: (a ++ .last :: x)) y t []) .start
        (bank (a ++ .last :: x) y (c::t) []) 1 := by
      apply Runs.one
      · change (if c = .last then PC.flip else PC.start) = .start
        simp [Ne.symm ne]
      · intro i; cases i <;> rfl
    have r := first.trans (ih (c::t) fresh)
    simpa only [List.nil_append,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons, Nat.one_add] using r

theorem flip (x y t : L) :
    Run .flip (bank x y t []) .start (bank x (t.reverse ++ y) [] []) (t.length+1) := by
  induction t generalizing y with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    have first : Run .flip (bank x y (c::t) []) .flip (bank x (c::y) t []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using first.trans (ih (c::y))

theorem reverse_row (w : ℕ) (a : Row) (x y : L) :
    Run .start (bank (row w a ++ x) y [] []) .start (bank x (row w a ++ y) [] [])
      (2*(row w a).length+1) := by
  have read := grab (recBody w a) x y [] (no_last w a)
  have rev : Cell.last :: ((recBody w a).reverse ++ []) = (row w a).reverse := by simp [row]
  rw [rev] at read
  have run := read.trans (flip _ _ _)
  rw [List.reverse_reverse,List.length_reverse] at run
  simp only [row,List.append_assoc,List.singleton_append] at run ⊢
  apply run.mono
  simp only [List.length_append,List.length_singleton]
  omega

theorem reverse_all (w : ℕ) (xs : List Row) (y : L) :
    Run .start (bank (output w xs) y [] []) .fold
      (bank [] (output w xs.reverse ++ y) [] []) (2*(output w xs).length+xs.length+1) := by
  simp only [output_eq]
  induction xs generalizing y with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons a xs ih =>
    have run := (reverse_row w a (xs.flatMap (row w)) y).trans (ih (row w a ++ y))
    simp only [List.flatMap_cons,List.reverse_cons,List.flatMap_append,List.flatMap_nil,
      List.append_nil,List.append_assoc,List.length_append,List.length_cons]
    exact run.mono (by omega)

theorem more (a x y t s : L) (h : Cell.last ∉ a) :
    Run .more (bank x (a ++ .last :: y) t s) .restore
      (bank x y (.last :: (a.reverse ++ t)) s) (a.length+1) := by
  induction a generalizing t with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    obtain ⟨ne,fresh⟩ := not_or.mp (mt List.mem_cons.mpr h)
    have first : Run .more (bank x (c :: (a ++ .last :: y)) t s) .more
        (bank x (a ++ .last :: y) (c::t) s) 1 := by
      apply Runs.one
      · change (if c = .last then PC.restore else PC.more) = .more
        simp [Ne.symm ne]
      · intro i; cases i <;> rfl
    simpa only [List.nil_append,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons, Nat.one_add] using first.trans (ih (c::t) fresh)

theorem restore (x y t s : L) :
    Run .restore (bank x y t s) .emit (bank (s.reverse ++ x) y t []) (s.length+1) := by
  induction s generalizing x with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c s ih =>
    have first : Run .restore (bank x y t (c::s)) .restore (bank (c::x) y t s) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using first.trans (ih (c::x))

theorem clear (x y t s : L) :
    Run .clear (bank x y t s) .emit (bank x y t []) (s.length+1) := by
  induction s with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c s ih =>
    have first : Run .clear (bank x y t (c::s)) .clear (bank x y t s) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.length_cons,Nat.one_add] using first.trans ih

theorem emit (x y t : L) :
    Run .emit (bank x y t []) .fold (bank (t.reverse ++ x) y [] []) (t.length+1) := by
  induction t generalizing x with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    have first : Run .emit (bank x y (c::t) []) .emit (bank (c::x) y t []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using first.trans (ih (c::x))

theorem unequal (a x y t s : L) (h : Cell.last ∉ a) :
    Run .more (bank x (a ++ .last :: y) t s) .fold
      (bank (t.reverse ++ a ++ .last :: (s.reverse ++ x)) y [] [])
      (2*a.length+s.length+t.length+4) := by
  have one := more a x y t s h
  have two := one.trans (restore _ _ _ _)
  have three := two.trans (emit _ _ _)
  simp only [List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
    List.singleton_append,List.length_cons,List.length_append,List.length_reverse] at three ⊢
  exact three.mono (by omega)

def after (f : Bool) : PC := if f then .header else .more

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

theorem start_pair (a b : Row) (w : ℕ) (x y : L)
    (ha : a.1 < 2^w) (hb : b.1 < 2^w) :
    Run .fold (bank (row w b ++ x) (row w a ++ y) [] [])
      (if a.1=b.1 then .header else .more)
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
  have cond : after (true && (u == v)) = if a.1=b.1 then .header else .more := by
    have iff : u = v ↔ a.1 = b.1 :=
      ⟨fun e => (Merge.high_inj hb ha e).symm, fun e => congrArg (fun i => high i w) e.symm⟩
    simp [after,iff]
  have go := read.trans (compare u v len true (tail b x) (tail a y) [.mark] [.mark])
  rw [cond,bound] at go
  simpa only [header,List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,List.cons_append,
    List.append_assoc,tail,u,v] using go

end BitTape.Rational
#print axioms BitTape.Rational.start_pair
