module

public import BitTapeSamplePorts
public import BitTapeIterate
public import BitTapeDot

@[expose] public section

/-! Emit a scalar observation before every scaled pair of products.
The observation stack grows at its head, so the first phase returns
the records in reverse chronological order. -/
namespace BitTape.Sample
open SparseSolverField (Seed)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open SparseBitField (seedWord)
open BitSparseIndexed (advance dot observe)
open BitTape.Pass (vector weight)
open BitTape.Sparse (encode)
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000

def fee (a b m n w k : ℕ) := Dot.price m w k+1+Advance.fee a b m n w k
def price (a b m n w k t : ℕ) := t*(fee a b m n w k+2)+1

variable {m n k w : ℕ}
variable (s : Seed k) (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
variable (d : Table m (Code k)) (e : Table n (Code k)) (u : Table m (Code k))

noncomputable def prepared (w : ℕ) : Prepared :=
  ⟨Advance.prepared s fw bw d e w,Dot.prepared s u,Dot.blank k⟩

noncomputable def step (a : Table m (Code k) × L) :=
  (Iterate.step s fw bw d e a.1, ScaleRun.maskRow (encode (dot (seedWord s) u a.1)) ++ a.2)

def pack (w : ℕ) (p : Prepared) (a : Table m (Code k) × L) := store p (vector w a.1) a.2

theorem run (hm : m≤2^w) (hn : n≤2^w) (a : Table m (Code k) × L) :
    let p := prepared s fw bw d e u w
    Runs rule start (pack w p a) done (pack w p (step s fw bw d e u a))
      (fee (weight fw) (weight bw) m n w k) := by
  intro p
  exact follow p (vector w a.1) a.2 (vector w (Iterate.step s fw bw d e a.1))
    (ScaleRun.maskRow (encode (dot (seedWord s) u a.1)) ++ a.2)
    (Dot.run s w u a.1 a.2) (Advance.run s fw bw d e hm hn a.1)

noncomputable def samples (t : ℕ) (x : Table m (Code k)) :=
  (observe (seedWord s) fw bw d e u t x).1.map encode

theorem size_samples (t : ℕ) (x : Table m (Code k)) :
    (samples s fw bw d e u t x).length=t := by
  rw [samples,List.length_map]
  exact (BitSparseIndexed.observe_visits _ fw bw d e u x t).1

theorem reaches (t : ℕ) (x : Table m (Code k)) (suffix : L) :
    (step s fw bw d e u)^[t] (x,suffix) =
      ((Iterate.step s fw bw d e)^[t] x,
        (samples s fw bw d e u t x).reverse.flatMap ScaleRun.maskRow ++ suffix) := by
  induction t generalizing x suffix with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    change (step s fw bw d e u)^[t] (Iterate.step s fw bw d e x,
      ScaleRun.maskRow (encode (dot (seedWord s) u x)) ++ suffix) = _
    rw [ih]
    simp only [samples,observe,List.map_cons,List.reverse_cons,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,Iterate.step]

abbrev Loop := Repeat.PC PC
def loop := Repeat.rule rule start done
def counter (t : ℕ) := List.replicate t Cell.mark

theorem loops (hm : m≤2^w) (hn : n≤2^w) (t : ℕ) (x : Table m (Code k)) :
    let p := prepared s fw bw d e u w
    Runs loop Repeat.start (Repeat.pair (counter t) (store p (vector w x) [])) Repeat.done
      (Repeat.pair [] (store p (vector w ((Iterate.step s fw bw d e)^[t] x))
        ((samples s fw bw d e u t x).reverse.flatMap ScaleRun.maskRow)))
      (price (weight fw) (weight bw) m n w k t) := by
  intro p
  have h := Repeat.run (pack (m:=m) (k:=k) w p) (step s fw bw d e u)
    stopped (run s fw bw d e u hm hn) (counter t) (x,[])
  rw [show (counter t).length=t from List.length_replicate,reaches,List.append_nil] at h
  exact h

end BitTape.Sample
#print axioms BitTape.Sample.loops
