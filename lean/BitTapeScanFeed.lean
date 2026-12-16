module

public import BitTapeScanTest

@[expose] public section

/-! Wrap the previous chronological prefix into a new parser header.
All entries, including leading zeros, are preserved. -/
namespace BitTape.ScanReader.Feed
open BitXCode (T)
open BitTape.Pair (Port setup)
open TreeIO (tape)
set_option maxHeartbeats 2300000

inductive PC where
  | read | scan | high | low | zero | one | node | top | close | done
  deriving DecidableEq
instance : Fintype PC :=
  ⟨{.read,.scan,.high,.low,.zero,.one,.node,.top,.close,.done},by intro i;cases i <;> simp⟩

def push (q : PC) (x : Bool) : PC × (Port → Cmd Cell) :=
  (q,fun | .x => .push (.bit x) | _ => .stay)

def rule : Rule Port Cell PC
  | .read,h =>
    match h .arg with
    | some b => (.read,fun | .arg => .pop | .first => .push b | _ => .stay)
    | _ => (.scan,fun _ => .stay)
  | .scan,h =>
    match h .first with
    | some (.bit b) => (if b then .high else .one,fun | .x | .first => .pop | _ => .stay)
    | _ => push .close true
  | .high,_ => push .low true
  | .low,_ => push .zero true
  | .zero,_ => push .node false
  | .one,_ => push .node true
  | .node,_ => push .top false
  | .top,_ => push .scan false
  | .close,_ => push .done false
  | .done,_ => (.done,fun _ => .stay)

def bank (x : List Cell) (v t : List Bool) := setup x (bits v) (bits t) (Compact.bin 1)
abbrev Run := Runs rule

def block := (Sweep.identity Port).call rule .read .done (fun _ => rfl)

theorem read (x : List Cell) (v t : List Bool) :
    Run .read (bank x v t) .scan (bank x [] (v.reverse++t)) (v.length+1) := by
  induction v generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b v ih =>
    have a : Run .read (bank x (b::v) t) .read (bank x v (b::t)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (a.trans (ih (b::t))).mono (by simp;omega)

theorem one (x : List Cell) (b : Bool) (u : List Bool) :
    Run .scan (bank (.bit false::x) [] (b::u)) .scan
      (bank (bits (false::false::TreeIO.word (.bit b))++x) [] u) 6 := by
  have a : Run .scan (bank (.bit false::x) [] (b::u)) (if b then .high else .one)
      (bank x [] u) 1 := .one rfl (by intro i;cases i <;> rfl)
  have stop (z : List Cell) :
      Run .node (bank z [] u) .scan (bank (.bit false::.bit false::z) [] u) 2 := by
    have j : Run .node (bank z [] u) .top (bank (.bit false::z) [] u) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact j.trans (.one rfl (by intro i;cases i <;> rfl))
  cases b
  · have r : Run .one (bank x [] u) .node (bank (.bit true::x) [] u) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact ((a.trans r).trans (stop _)).mono (by decide)
  · have p : Run .high (bank x [] u) .low (bank (.bit true::x) [] u) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have q : Run .low (bank (.bit true::x) [] u) .zero (bank (.bit true::.bit true::x) [] u) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have s : Run .zero (bank (.bit true::.bit true::x) [] u) .node
        (bank (.bit false::.bit true::.bit true::x) [] u) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact (((a.trans p).trans q).trans s).trans (stop _)

theorem scan (h : T) (v t : List Bool) :
    Run .scan (bank (tape (buffer h v)) [] t)
      .done (waiting (buffer h (v++t)) []) (6*t.length+2) := by
  induction t generalizing v with
  | nil =>
    rw [List.append_nil]
    let x := tape (buffer h v)
    have a : Run .scan (bank x [] []) .close (bank (.bit true::x) [] []) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have b : Run .close (bank (.bit true::x) [] []) .done (bank (.bit false::.bit true::x) [] []) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact a.trans b
  | cons b t ih =>
    let x := bits (TreeIO.word (.bits v.reverse) ++ TreeIO.word h)
    have e : tape (buffer h (v++[b])) = bits (false::false::TreeIO.word (.bit b))++x := by
      rw [buffer,List.reverse_append]
      change tape (.pair (.pair (.bit b) (.bits v.reverse)) h) = _
      simp [tape,TreeIO.word,bits,x]
    have y := ih (v++[b])
    rw [List.append_assoc,List.singleton_append,e] at y
    exact ((one x b t).trans y).mono (by simp;omega)

theorem exec (h : T) (u : List Bool) :
    block.Exec (bank (tape (buffer h [])) u.reverse []) (waiting (buffer h u) []) (7*u.length+3) := by
  have a := read (tape (buffer h [])) u.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at a
  have b := scan h [] u
  apply (Sweep.identity Port).invoke (fun _ => rfl) ((a.trans b).mono (by omega : _ ≤ 7*u.length+3))
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i e;cases e
end BitTape.ScanReader.Feed
#print axioms BitTape.ScanReader.Feed.exec
