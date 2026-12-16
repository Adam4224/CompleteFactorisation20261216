module

public import BitTapeZeroBits
public import BitTapeNatTrim

@[expose] public section

/-! A single pass over a sorted stream. Compare successive keys, emit
each new key once, and replace every occurrence by its zero-based rank.
A fixed-width counter starts at zero. The last addition gives the
cardinality of the set of keys. -/
namespace BitTape.Rank
open BitTape.Zero (bump bump_low)
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

abbrev L := List Cell
abbrev Edge := ℕ × ℕ

inductive Port where
  | src | prev | count | tmp | dst | labels
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.src,.prev,.count,.tmp,.dst,.labels},by intro i;cases i <;> simp⟩

def bank {α : Type} (s p c t d a : α) : Port → α
  | .src => s
  | .prev => p
  | .count => c
  | .tmp => t
  | .dst => d
  | .labels => a

def mem (src prev count tmp dst labels : L) : Store Port Cell :=
  bank src prev count tmp dst labels

inductive PC where
  | start (seen : Bool)
  | key (seen same : Bool)
  | save (fresh inc : Bool)
  | payload (inc : Bool)
  | sep (inc : Bool)
  | rank (carry : Bool)
  | restore
  | finish (carry : Bool)
  | strip
  | send
  | clear
  | returnRows
  | returnKeys
  | done
  deriving Fintype, DecidableEq

def idle : Port → Cmd Cell := fun _ => .stay

def rule : Rule Port Cell PC
  | .start seen,h => match h .src with
    | some .mark => (.key seen true, bank .pop .stay .stay .stay .stay .stay)
    | _ => (.finish seen,idle)
  | .key seen same,h => match h .src with
    | some (.bit x) =>
      (.key seen (same && (h .prev == some (.bit x))),
        bank .pop .pop .stay (.push (.bit x)) .stay .stay)
    | _ => (.save (!seen || !same) (seen && !same),bank .pop .stay .stay .stay .stay .stay)
  | .save fresh inc,h => match h .tmp with
    | some a => (.save fresh inc,bank .stay (.push a) .stay .pop .stay
        (if fresh then .push a else .stay))
    | _ => (.payload inc,bank .stay .stay .stay .stay .stay (if fresh then .push .last else .stay))
  | .payload inc,h => match h .src with
    | some (.bit x) => (.payload inc,bank .pop .stay .stay .stay (.push (.bit x)) .stay)
    | _ => (.sep inc,bank .pop .stay .stay .stay (.push .mark) .stay)
  | .sep inc,_ => (.rank inc,bank .stay .stay .stay .stay (.push .sep) .stay)
  | .rank c,h => match h .count with
    | some (.bit x) =>
      (.rank (x && c),bank .stay .stay .pop (.push (.bit (x != c))) (.push (.bit (x != c))) .stay)
    | _ => (.restore,bank .stay .stay .stay .stay (.push .last) .stay)
  | .restore,h => match h .tmp with
    | some a => (.restore,bank .stay .stay (.push a) .pop .stay .stay)
    | _ => (.start true,idle)
  | .finish c,h => match h .count with
    | some (.bit x) => (.finish (x && c),bank .stay .stay .pop (.push (.bit (x != c))) .stay .stay)
    | _ => (.strip,idle)
  | .strip,h => match h .tmp with
    | some (.bit false) => (.strip,bank .stay .stay .stay .pop .stay .stay)
    | _ => (.send,idle)
  | .send,h => match h .tmp with
    | some a => (.send,bank .stay .stay (.push a) .pop .stay .stay)
    | _ => (.clear,idle)
  | .clear,h => match h .prev with
    | some _ => (.clear,bank .stay .pop .stay .stay .stay .stay)
    | _ => (.returnRows,idle)
  | .returnRows,h => match h .dst with
    | some a => (.returnRows,bank (.push a) .stay .stay .stay .pop .stay)
    | _ => (.returnKeys,idle)
  | .returnKeys,h => match h .labels with
    | some a => (.returnKeys,bank .stay (.push a) .stay .stay .stay .pop)
    | _ => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _ => rfl

variable {w : ℕ}
@[simp] theorem rev_bits (xs : List Bool) : (bits xs).reverse = bits xs.reverse :=
  by simp [bits]

@[simp] theorem len_bits (xs : List Bool) : (bits xs).length = xs.length := List.length_map _

theorem compare (x y : List Bool) (same : Bool) (s c t d a : L) (len : x.length=y.length) :
    Runs rule (.key true same) (mem (bits x++(.sep::s)) (bits y) c t d a)
      (.save (!(same && decide (x=y))) (!(same && decide (x=y))))
      (mem s [] c ((bits x).reverse++t) d a) (x.length+1) := by
  induction x generalizing y same t with
  | nil =>
    cases y <;> simp at len
    simp only [List.length_nil, bits, List.map_nil, List.reverse_nil,
      List.nil_append,decide_true,Bool.and_true]
    exact .one rfl (by intro i;cases i <;> rfl)
  | cons b x ih =>
    cases y with
    | nil => simp at len
    | cons e y =>
      have h : Runs rule (.key true same) (mem (bits (b::x)++(.sep::s)) (bits (e::y)) c t d a)
          (.key true (same && decide (b=e))) (mem (bits x++(.sep::s)) (bits y) c (.bit b::t) d a) 1 :=
        .one (by cases b <;> cases e <;> rfl) (by intro i;cases i <;> rfl)
      have f := ih y (same && decide (b=e)) (.bit b::t) (by simpa using len)
      have eq : decide (b::x=e::y) = (decide (b=e) && decide (x=y)) := by
        by_cases k : b=e <;> simp [k]
      rw [eq,← Bool.and_assoc]
      simpa only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.length_cons,Nat.one_add] using h.trans f

theorem first (x : List Bool) (same : Bool) (s c t d a : L) :
    Runs rule (.key false same) (mem (bits x++(.sep::s)) [] c t d a)
      (.save true false) (mem s [] c ((bits x).reverse++t) d a) (x.length+1) := by
  induction x generalizing same t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b x ih =>
    have h : Runs rule (.key false same) (mem (bits (b::x)++(.sep::s)) [] c t d a)
        (.key false (same && false)) (mem (bits x++(.sep::s)) [] c (.bit b::t) d a) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    simpa only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.one_add] using h.trans (ih _ _)

end BitTape.Rank
#print axioms BitTape.Rank.compare
