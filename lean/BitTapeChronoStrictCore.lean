module

public import BitTapeTickets
public import BitTapeMergeCompare

@[expose] public section

/-! Each consumed ID deposits one tally cell. A non-increasing adjacent
pair deposits one extra cell. Thus matching every query in the lookup
can discharge the tally only on strictly increasing inputs. -/
namespace BitTape.Chrono.Strict
open Tickets (plain plain_cons)
open ScaleRun (maskRow)
open Merge (key key_succ Order order advance)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

abbrev L := List Cell

def fee (i j : ℕ) := if i<j then 0 else 1

def cost : ℕ → List ℕ → ℕ
  | _,[] => 0
  | i,j::js => 1+fee i j+cost j js

def required : List ℕ → ℕ
  | [] => 0
  | i::ids => 1+cost i ids

def tally (n : ℕ) : L := List.replicate n .mark

theorem cost_range (i : ℕ) (ids : List ℕ) :
    ids.length ≤ cost i ids ∧ cost i ids ≤ 2*ids.length := by
  induction ids generalizing i with
  | nil => simp [cost]
  | cons j ids ih =>
    have h := ih j
    rw [List.length_cons,cost,fee]
    split <;> omega

theorem bounds (ids : List ℕ) :
    ids.length ≤ required ids ∧ required ids ≤ 2*ids.length := by
  cases ids with
  | nil => simp [required]
  | cons i ids =>
    have h := cost_range i ids
    rw [List.length_cons,required]
    omega

theorem cost_exact (i : ℕ) (ids : List ℕ) :
    cost i ids=ids.length ↔ (i::ids).Pairwise (·<·) := by
  induction ids generalizing i with
  | nil => simp [cost]
  | cons j ids ih =>
    have c := cost_range j ids
    rw [cost,List.length_cons,List.pairwise_cons]
    constructor
    · intro h
      have lt : i<j := by by_contra hn; rw [fee,ite_eq_right hn] at h; omega
      have ordered := (ih j).mp (by rw [fee,ite_eq_left lt] at h; omega)
      refine ⟨?_,ordered⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact lt
      · exact lt.trans ((List.pairwise_cons.mp ordered).1 _ mem)
    · rintro ⟨g,ord⟩
      rw [fee,ite_eq_left (g j List.mem_cons_self),(ih j).mpr ord]
      omega

theorem exact_count (ids : List ℕ) : required ids=ids.length ↔ ids.Pairwise (·<·) := by
  cases ids with
  | nil => simp [required]
  | cons i ids =>
    rw [required,List.length_cons,←cost_exact]
    omega

inductive Stack where
  | src | prev | now | aux | count
  deriving DecidableEq
instance : Fintype Stack := ⟨{.src,.prev,.now,.aux,.count},by intro i;cases i <;> simp⟩

def bank {α : Type} (x p q t c : α) : Stack → α
  | .src => x
  | .prev => p
  | .now => q
  | .aux => t
  | .count => c

def setup (x c : L) : Store Stack Cell := bank x [] [] [] c

inductive PC where
  | first | more | compare (r : Order) | back | clear | done
  deriving DecidableEq, Fintype

def idle : Stack → Cmd Cell := fun _=>.stay

def rule : Rule Stack Cell PC
  | .first,h =>
    match h .src with
    | some .last => (.more,bank .pop .stay .stay .stay (.push .mark))
    | some c => (.first,bank .pop (.push c) .stay .stay .stay)
    | none => (.done,idle)
  | .more,h =>
    match h .src with
    | some .last => (.compare .same,bank .pop .stay .stay .stay (.push .mark))
    | some c => (.more,bank .pop .stay (.push c) .stay .stay)
    | none => (.clear,idle)
  | .compare r,h =>
    match h .prev,h .now with
    | some (.bit a),some (.bit b) =>
      (.compare (advance r a b),bank .stay .pop .pop (.push (.bit b)) .stay)
    | _,_ => (.back,bank .stay .stay .stay .stay (if r=.lower then .stay else .push .mark))
  | .back,h =>
    match h .aux with
    | some c => (.back,bank .stay (.push c) .stay .pop .stay)
    | none => (.more,idle)
  | .clear,h =>
    match h .prev with
    | some _ => (.clear,bank .stay .pop .stay .stay .stay)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem first (b : List Bool) (x p : L) :
    Runs rule .first (bank (maskRow b++x) p [] [] [])
      .more (bank x ((bits b).reverse++p) [] [] [.mark]) (b.length+1) := by
  induction b generalizing p with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons a b ih =>
    simp only [ScaleRun.mask_cons,bits,List.map_cons,List.length_cons,List.reverse_cons,
      List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit a::p))).mono (by omega)

theorem more (b : List Bool) (x p q c : L) :
    Runs rule .more (bank (maskRow b++x) p q [] c)
      (.compare .same) (bank x p ((bits b).reverse++q) [] (.mark::c)) (b.length+1) := by
  induction b generalizing q with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons a b ih =>
    simp only [ScaleRun.mask_cons,bits,List.map_cons,List.length_cons,List.reverse_cons,
      List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit a::q))).mono (by omega)

theorem cmp (i j w : ℕ) (x t : L) (c : ℕ) :
    Runs rule (.compare (order (i/2^w) (j/2^w))) (bank x (key i w) (key j w) t (tally c))
      .back (bank x [] [] ((key j w).reverse++t) (tally (c+fee i j))) (w+1) := by
  induction w generalizing t with
  | zero =>
    simp only [pow_zero,Nat.div_one,order,fee]
    split_ifs <;> exact .one rfl (by intro a;cases a <;> rfl)
  | succ w ih =>
    rw [key_succ,key_succ]
    have h := ih (.bit (j.testBit w)::t)
    rw [←Merge.advance_order] at h
    simp only [List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro a;cases a <;> rfl)).trans h).mono (by omega)

end BitTape.Chrono.Strict
#print axioms BitTape.Chrono.Strict.cmp
