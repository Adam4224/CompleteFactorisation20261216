module

public import BitTapeDivideCore

@[expose] public section

/-! Form a shifted multiple by pushing a zero word for each remaining
position. The selected coefficient gives the zero-word width and is
restored after every copy. The shift counter itself is restored at exit. -/
namespace BitTape.Divide.Shift
open BitTape.Field (word poly)
open BitTape.ScaleRun (maskRow)
open SparseRecoveryCodec (Code PolyTape shift)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

inductive PC where
  | start | move | back | restore | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.start,.move,.back,.restore,.done},by intro i; cases i <;> simp⟩

def rule : Rule Stack Cell PC
  | .start,h =>
    match h (.inl .count) with
    | none => (.restore,idle)
    | some _ => (.move,act fun
      | .count => .pop
      | .save => .push .mark
      | .t => .push .last
      | _ => .stay)
  | .move,h =>
    match h (.inl .sel) with
    | some (.bit b) => (.move,act fun
      | .sel => .pop
      | .tmp => .push (.bit b)
      | .t => .push (.bit false)
      | _ => .stay)
    | _ => (.back,idle)
  | .back,h =>
    match h (.inl .tmp) with
    | some c => (.back,act fun
      | .sel => .push c
      | .tmp => .pop
      | _ => .stay)
    | none => (.start,idle)
  | .restore,h =>
    match h (.inl .save) with
    | some c => (.restore,act fun
      | .count => .push c
      | .save => .pop
      | _ => .stay)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl
abbrev Run := Runs rule

def st (m : Mem) (a t u : L) (n j : ℕ) :=
  bank {m with sel:=a,t,tmp:=u,count:=marks n,save:=marks j}

theorem move (m : Mem) (bs : List Bool) (t u : L) (n j : ℕ) :
    Run .move (st m (maskRow bs) t u n j)
      .back (st m [.last] (List.replicate bs.length (.bit false)++t)
        ((bits bs).reverse++u) n j) (bs.length+1) := by
  induction bs generalizing t u with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b bs ih =>
    have h : Run .move (st m (maskRow (b::bs)) t u n j)
        .move (st m (maskRow bs) (.bit false::t) (.bit b::u) n j) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    have e : List.replicate (bs.length+1) (Cell.bit false) =
        List.replicate bs.length (.bit false) ++ [.bit false] := by
      rw [List.replicate_add];rfl
    simp only [List.length_cons,e,List.append_assoc,List.singleton_append,bits,List.map_cons,
      List.reverse_cons]
    exact (h.trans (ih (.bit false::t) (.bit b::u))).mono (by omega)

theorem back (m : Mem) (a t u : L) (n j : ℕ) :
    Run .back (st m a t u n j) .start (st m (u.reverse++a) t [] n j) (u.length+1) := by
  induction u generalizing a with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons c u ih =>
    have h : Run .back (st m a t (c::u) n j)
        .back (st m (c::a) t u n j) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simpa [Nat.add_comm 1] using h.trans (ih (c::a))

theorem restore (m : Mem) (a t : L) (n j : ℕ) :
    Run .restore (st m a t [] n j) .done (st m a t [] (n+j) 0) (j+1) := by
  induction j generalizing n with
  | zero => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | succ j ih =>
    have h : Run .restore (st m a t [] n (j+1))
        .restore (st m a t [] (n+1) j) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [show n+(j+1)=n+1+j by omega]
    exact (h.trans (ih (n+1))).mono (by omega)

variable {k : ℕ}

theorem once (m : Mem) (x : Code k) (t : L) (n j : ℕ) :
    Run .start (st m (word x) t [] (n+1) j)
      .start (st m (word x) (word (0 : Code k)++t) [] n (j+1)) (2*k+3) := by
  have h : Run .start (st m (word x) t [] (n+1) j)
      .move (st m (word x) (.last::t) [] n (j+1)) 1 :=
    .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  have a := move m (Sparse.encode x) (.last::t) [] n (j+1)
  have b := back m [.last] (word (0 : Code k)++t) (bits (Sparse.encode x)).reverse n (j+1)
  have e : word (0 : Code k)++t = List.replicate k (Cell.bit false)++(.last::t) := by
    simp [word,maskRow,bits]
  rw [List.append_nil,Sparse.length_encode,←e] at a
  rw [List.reverse_reverse,List.length_reverse] at b
  exact ((h.trans a).trans b).mono (by simp [bits];omega)

theorem walk (m : Mem) (x : Code k) (t : L) (n j : ℕ) :
    Run .start (st m (word x) t [] n j)
      .done (st m (word x) (poly (List.replicate n (0 : Code k))++t) [] (j+n) 0)
      (n*(2*k+4)+j+2) := by
  induction n generalizing j t with
  | zero =>
    have h : Run .start (st m (word x) t [] 0 j) .restore (st m (word x) t [] 0 j) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    have u := restore m (word x) t 0 j
    rw [Nat.zero_add] at u
    exact (h.trans u).mono (by omega)
  | succ n ih =>
    have h := (once m x t n j).trans (ih (word (0:Code k)++t) (j+1))
    rw [List.replicate_add,show j+(n+1)=j+1+n by omega,Nat.succ_mul n]
    simp only [poly,List.flatMap_append,List.append_assoc]
    rw [show List.flatMap word (List.replicate 1 (0:Code k)) = word 0 ++ [] from rfl,List.append_nil]
    apply h.mono
    omega

def price (k n : ℕ) := n*(2*k+4)+2

theorem run (m : Mem) (x : Code k) (ys : PolyTape k) (n : ℕ) :
    Run .start (st m (word x) (poly ys) [] n 0)
      .done (st m (word x) (poly (shift n ys)) [] n 0) (price k n) := by
  have h := walk m x (poly ys) n 0
  rw [Nat.zero_add,Nat.add_zero] at h
  rw [SparseRecoveryCodec.shift]
  simp only [poly,List.flatMap_append] at h ⊢
  exact h

end BitTape.Divide.Shift
#print axioms BitTape.Divide.Shift.run
