module

public import BitTapeModSubValue

@[expose] public section

/-! Paired difference and correction digits share one scan, and all
inputs are rewound while the chosen result is assembled. -/
namespace BitTape.Mod.Sub
open BitXHeap (sub subDigit)
open BitTape.Rect (addDigit sumBits)
open BitTape.Pick.Scalar (num)

inductive Stack where
  | x | y | n | xBack | yBack | nBack | raw | corrected | result
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.x,.y,.n,.xBack,.yBack,.nBack,.raw,.corrected,.result}
  complete i := by cases i <;> simp

inductive PC where
  | scan (borrow carry : Bool)
  | rewind (borrow : Bool)
  | done
  deriving Fintype, DecidableEq

def store (x y n xb yb nb r c o : List Cell) : Store Stack Cell
  | .x => x
  | .y => y
  | .n => n
  | .xBack => xb
  | .yBack => yb
  | .nBack => nb
  | .raw => r
  | .corrected => c
  | .result => o

def setup (x y n o : List Cell) := store x y n [] [] [] [] [] o

def scanCmd (x y n r c : Bool) : Stack → Cmd Cell
  | .x | .y | .n => .pop
  | .xBack => .push (.bit x)
  | .yBack => .push (.bit y)
  | .nBack => .push (.bit n)
  | .raw => .push (.bit r)
  | .corrected => .push (.bit c)
  | .result => .stay

def rewindCmd (x y n out : Cell) : Stack → Cmd Cell
  | .x => .push x
  | .y => .push y
  | .n => .push n
  | .xBack | .yBack | .nBack | .raw | .corrected => .pop
  | .result => .push out

def rule : Rule Stack Cell PC
  | .scan borrow carry,v =>
    match v .x, v .y, v .n with
    | some (.bit a), some (.bit b), some (.bit n) =>
      let d := subDigit a b borrow
      let p := addDigit d.1 n carry
      (.scan d.2 p.2,scanCmd a b n d.1 p.1)
    | _,_,_ => (.rewind borrow,fun _ => .stay)
  | .rewind borrow,v =>
    match v .xBack, v .yBack, v .nBack, v .raw, v .corrected with
    | some a, some b, some n, some r, some c => (.rewind borrow,rewindCmd a b n (if borrow then c else r))
    | _,_,_,_,_ => (.done,fun _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def price (w : ℕ) : ℕ := 2*w+2

private theorem add_cons (carry a b : Bool) (x y : List Bool) :
    fixedAdd carry (a :: x) (b :: y) = (addDigit a b carry).1 :: fixedAdd (addDigit a b carry).2 x y := by
  simp [fixedAdd,sumBits]

theorem scan (x y n : List Bool) (wy : x.length=y.length) (wn : x.length=n.length)
    (xb yb nb r c : List Cell) (borrow carry : Bool) :
    let z := sub x y borrow
    Runs rule (.scan borrow carry) (store (bits x) (bits y) (bits n) xb yb nb r c []) (.rewind z.2)
      (store [] [] [] ((bits x).reverse ++ xb) ((bits y).reverse ++ yb) ((bits n).reverse ++ nb)
        ((bits z.1).reverse ++ r) ((bits (fixedAdd carry z.1 n)).reverse ++ c) []) (x.length+1) := by
  induction x generalizing y n xb yb nb r c borrow carry with
  | nil =>
    have ey := List.length_eq_zero_iff.mp wy.symm
    have en := List.length_eq_zero_iff.mp wn.symm
    subst y n
    exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons a x ih =>
    cases y with
    | nil => simp at wy
    | cons b y =>
      cases n with
      | nil => simp at wn
      | cons k n =>
        let d := subDigit a b borrow
        let p := addDigit d.1 k carry
        have one : Runs rule (.scan borrow carry)
            (store (bits (a :: x)) (bits (b :: y)) (bits (k :: n)) xb yb nb r c [])
            (.scan d.2 p.2)
            (store (bits x) (bits y) (bits n) (.bit a :: xb) (.bit b :: yb) (.bit k :: nb)
              (.bit d.1 :: r) (.bit p.1 :: c) []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
        have later := ih y n (by simpa using wy) (by simpa using wn)
          (.bit a :: xb) (.bit b :: yb) (.bit k :: nb) (.bit d.1 :: r) (.bit p.1 :: c) d.2 p.2
        simpa [sub,add_cons,d,p,bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans later

private theorem rewind (x y n xb yb nb r c o : List Cell) (borrow : Bool)
    (hy : yb.length=xb.length) (hn : nb.length=xb.length) (hr : r.length=xb.length) (hc : c.length=xb.length) :
    Runs rule (.rewind borrow) (store x y n xb yb nb r c o) .done
      (setup (xb.reverse ++ x) (yb.reverse ++ y) (nb.reverse ++ n)
        ((if borrow then c.reverse else r.reverse) ++ o)) (xb.length+1) := by
  induction xb generalizing x y n yb nb r c o with
  | nil =>
    have ey := List.length_eq_zero_iff.mp hy
    have en := List.length_eq_zero_iff.mp hn
    have er := List.length_eq_zero_iff.mp hr
    have ec := List.length_eq_zero_iff.mp hc
    subst yb nb r c
    cases borrow <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons a xb ih =>
    cases yb with
    | nil => simp at hy
    | cons b yb =>
      cases nb with
      | nil => simp at hn
      | cons k nb =>
        cases r with
        | nil => simp at hr
        | cons s r =>
          cases c with
          | nil => simp at hc
          | cons t c =>
            let out := if borrow then t else s
            have one : Runs rule (.rewind borrow) (store x y n (a :: xb) (b :: yb) (k :: nb) (s :: r) (t :: c) o)
                (.rewind borrow) (store (a :: x) (b :: y) (k :: n) xb yb nb r c (out :: o)) 1 :=
              Runs.one rfl (fun i => by cases i <;> rfl)
            have later := ih (a :: x) (b :: y) (k :: n) yb nb r c (out :: o)
              (by simpa using hy) (by simpa using hn) (by simpa using hr) (by simpa using hc)
            cases borrow <;> simpa [out,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans later

theorem runs (x y n : List Bool) (wy : x.length=y.length) (wn : x.length=n.length) :
    Runs rule (.scan false false) (setup (bits x) (bits y) (bits n) []) .done
      (setup (bits x) (bits y) (bits n) (bits (result x y n))) (price x.length) := by
  let z := sub x y false
  let adj := fixedAdd false z.1 n
  have h := scan x y n wy wn [] [] [] [] [] false false
  have hr : z.1.length=x.length := BitXHeap.sub_length _ _ _
  have hc : adj.length=x.length := (fixedAdd_length _ _ _ (hr.trans wn)).trans hr
  have g := rewind [] [] [] (bits x).reverse (bits y).reverse (bits n).reverse (bits z.1).reverse (bits adj).reverse
    [] z.2 (by simpa using wy.symm) (by simpa using wn.symm) (by simpa using hr) (by simpa using hc)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,Verify.bits_length] at h g
  have chosen : (if z.2 then bits adj else bits z.1)=bits (result x y n) := by
    change _ = bits (if z.2 then adj else z.1)
    cases z.2 <;> rfl
  rw [chosen] at g
  exact (h.trans g).mono (by unfold price; omega)

inductive Port where
  | x | y | n | r
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.y,.n,.r}
  complete i := by cases i <;> simp

def bank (x y n r : List Cell) : Store Port Cell
  | .x => x
  | .y => y
  | .n => n
  | .r => r

def link : Link Stack Port where
  toSlot
    | .x => some .x
    | .y => some .y
    | .n => some .n
    | .result => some .r
    | _ => none
  fromSlot
    | .x => some .x
    | .y => some .y
    | .n => some .n
    | .r => some .result
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by intro i t h; cases i <;> cases h <;> rfl

def block : Block Port := link.call rule (.scan false false) .done stopped

theorem exec_nat {w N a b : ℕ} (fit : N<2^w) (ha : a<N) (hb : b<N) :
    block.Exec (bank (num w a) (num w b) (num w N) [])
      (bank (num w a) (num w b) (num w N) (num w (diff N a b))) (price w) := by
  have h := runs (low a w) (low b w) (low N w) (by simp [low]) (by simp [low])
  rw [result_num fit ha hb] at h
  simp only [low,digits_length] at h
  apply link.invoke stopped h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> cases h

theorem exec_residue {N w : ℕ} [NeZero N] (fit : N<2^w) (a b : ZMod N) :
    block.Exec (bank (num w a.val) (num w b.val) (num w N) [])
      (bank (num w a.val) (num w b.val) (num w N) (num w (a-b).val)) (price w) := by
  simpa only [val_sub] using exec_nat fit (ZMod.val_lt a) (ZMod.val_lt b)

end BitTape.Mod.Sub
#print axioms BitTape.Mod.Sub.exec_residue
