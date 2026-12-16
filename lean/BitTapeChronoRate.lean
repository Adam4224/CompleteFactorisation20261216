module

public import BitTapeChronoPlain
public import BitYBackendRate

@[expose] public section

/-! The key bound may grow much faster than the number of actual
records. Only its binary width enters the movement charge. -/
namespace BitTape.Chrono
open Tickets (plain template)
open Lookup (requests TableFit)
open SparseSequentialJoin (attach Ordered)
open PrivateChronologicalScalars (select)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {V : Type} {w b : ℕ} {ids : List ℕ} {xs : List (ℕ × V)}

open BitYBackend (Cost Rate)

theorem scale_rate {X : ℕ → Type} {a : ℝ} {q n w b : Cost X}
    (req : Rate a q) (log : Rate a n) (key : Rate 0 w) (fields : Rate 0 b) (c : ℕ) :
    Rate a (fun N x => 2*(c*(q N x+n N x+1)*(w N x+b N x+2)^2)) := by
  have rows := (req.add log).add ((Rate.c 1).widen req.sign)
  have widths := ((key.add fields).add (Rate.c 2)).pow 2
  exact (Rate.c 2).left (((Rate.c c).left rows).right widths)

theorem price_rate {X : ℕ → Type} {a : ℝ} {q n w b : Cost X}
    (req : Rate a q) (log : Rate a n) (key : Rate 0 w) (fields : Rate 0 b) :
    Rate a (fun N x => 2*price (w N x) (b N x) (q N x) (n N x)) :=
  scale_rate req log key fields 60

theorem Select.price_rate {X : ℕ → Type} {a : ℝ} {q n w b : Cost X}
    (req : Rate a q) (log : Rate a n) (key : Rate 0 w) (fields : Rate 0 b) :
    Rate a (fun N x => 2*Select.price (w N x) (b N x) (q N x) (n N x)) :=
  scale_rate req log key fields 70

theorem Plain.price_rate {X : ℕ → Type} {a : ℝ} {q n w b : Cost X}
    (req : Rate a q) (log : Rate a n) (key : Rate 0 w) (fields : Rate 0 b) :
    Rate a (fun N x => 2*Plain.price (w N x) (b N x) (q N x) (n N x)) :=
  scale_rate req log key fields 80

namespace Scalar
variable {N : ℕ}

def encode (r : PrivateChronological.Row N) := low r.scalar.val N.size

theorem faithful [NeZero N] (r t : PrivateChronological.Row N) :
    encode r=encode t ↔ r.scalar=t.scalar := by
  constructor
  · intro eq
    have h := Merge.low_inj ((ZMod.val_lt r.scalar).trans (Nat.lt_size_self N))
      ((ZMod.val_lt t.scalar).trans (Nat.lt_size_self N)) eq
    exact (ZMod.val_injective N) h
  · intro eq; rw [encode,encode,eq]

theorem values (rs : List (ℕ × PrivateChronological.Row N)) :
    Plain.values encode rs = plain N.size (rs.map fun x=>x.2.scalar.val) := by
  rw [plain,List.flatMap_map]
  rfl

def keyWidth (q cap : ℕ) := (q+cap).size

theorem capacity (q cap : ℕ) : q ≤ 2^keyWidth q cap ∧ cap ≤ 2^keyWidth q cap := by
  have h := (Nat.lt_size_self (q+cap)).le
  exact ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩

theorem width_rate {X : ℕ → Type} {a c : ℝ} {q cap : Cost X} (req : Rate a q) (high : Rate c cap) :
    Rate 0 (fun N x=>keyWidth (q N x) (cap N x)) :=
  ((req.widen (le_max_left a c)).add (high.widen (le_max_right a c))).size

def table (w : ℕ) (rows : List (ℕ × PrivateChronological.Row N)) :=
  output w (Sparse.payloads encode rows)

theorem run {rows : List (ℕ × PrivateChronological.Row N)} (clock : ℕ)
    (order : (rows.map Prod.fst).Pairwise (·<·))
    (keys : ∀ i∈ids,i<2^w) (count : ids.length≤2^w)
    (fit : ∀ x∈rows,x.1<2^w) :
    Plain.program.Exec (setup (plain w ids) (template w) (table w rows) [])
      (Plain.result (table w rows) encode (BitPublicFinalClock.selectRun clock ids rows).1)
      (Plain.price w N.size ids.length rows.length) :=
  Plain.run clock encode order keys count (fun x h=>⟨fit x h,by simp [encode,low]⟩)

structure Job (N : ℕ) where
  cap : ℕ
  ids : List ℕ
  rows : List (ℕ × PrivateChronological.Row N)
  order : (rows.map Prod.fst).Pairwise (·<·)
  requestKeys : ∀ i∈ids,i<cap
  logKeys : ∀ x∈rows,x.1<cap

def Job.width (j : Job N) := keyWidth j.ids.length j.cap
def Job.time (j : Job N) := 2*Plain.price j.width N.size j.ids.length j.rows.length
def Job.paid (j : Job N) :=
  ∀ clock, Plain.program.Paid (setup (plain j.width j.ids) (template j.width) (table j.width j.rows) [])
    (Plain.result (table j.width j.rows) encode (BitPublicFinalClock.selectRun clock j.ids j.rows).1) j.time

theorem Job.run (j : Job N) : j.paid := by
  intro clock
  obtain ⟨q,c⟩ := capacity j.ids.length j.cap
  exact (Scalar.run clock j.order (fun i h=>(j.requestKeys i h).trans_le c) q
    (fun x h=>(j.logKeys x h).trans_le c)).paid

theorem movement {X : ℕ → Type} {a c : ℝ} (j : ∀ N,X N → Job N)
    (req : Rate a (fun N z=>(j N z).ids.length))
    (log : Rate a (fun N z=>(j N z).rows.length))
    (high : Rate c (fun N z=>(j N z).cap)) :
    Rate a (fun N z=>(j N z).time) ∧ ∀ N z,(j N z).paid :=
  ⟨Plain.price_rate req log (width_rate req high) Rate.bits,fun N z=>(j N z).run⟩

end Scalar
end BitTape.Chrono
#print axioms BitTape.Chrono.Scalar.movement
#print axioms BitTape.Chrono.Scalar.faithful
