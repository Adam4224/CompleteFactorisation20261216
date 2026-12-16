module

public import BitTapeSolveBranch

@[expose] public section

namespace BitTape.Solve
open SparseRecoveryCodec (Code PolyTape)
open SparseRecoveryEuclid (trim recover)
open SparseSequentialEvaluation (shape)
open SparseSupportTranspose (Table)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Field (word poly literal)
open BitTape.Pass (vector weight zeroRows)
open BitSparseIndexed (replay)
set_option maxHeartbeats 5600000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 100000
variable {m n k w : ℕ}

def raw := prepare.seq branch
def program := raw.seq (Sweep.program keep)

def bound (a b m n w k : ℕ) :=
  2*(prepPrice k m+1+branchPrice a b m n w k) + (m*(w+k+3)+2*m*(k+1)) + 2

def response (r : Fixed) (w : ℕ) (z : Answer) :=
  bank r {status := [.bit z.isSome], ans := Validate.binary w z}

def start (r : Fixed) (w : ℕ) (x : Table m (Code k)) (vs : PolyTape k) :=
  bank r {x := vector w x, reads := poly vs}

theorem initial_bound (r : Fixed) (x : Table m (Code k)) (vs : PolyTape k) (len : vs.length=2*m)
    (i : Stack) (h : keep i=false) : (start r w x vs i).length ≤ m*(w+k+3)+2*m*(k+1) := by
  cases i <;> try contradiction
  all_goals simp [start,bank,Field.poly_length,vector,Sparse.output_length,len]

variable (s : Seed k) (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
variable (i : Fin m) (d : Table m (Code k)) (e : Table n (Code k))

noncomputable def answer (vs : PolyTape k) (x : Table m (Code k)) : Answer :=
  (recover (seedWord s) m vs).bind (fun p =>
    if shape p then
      (BitSparseCost.check bw i (replay (seedWord s) fw bw d e (trim p.tail) x).1).1
    else none)

theorem run (kp : 0<k) (hm : m≤2^w) (hn : n≤2^w) (vs : PolyTape k)
    (len : vs.length=2*m) (x : Table m (Code k)) :
    let r := fixed s fw bw i d e w
    program.Exec (start r w x vs) (response r w (answer s fw bw i d e vs x))
      (bound (weight fw) (weight bw) m n w k) := by
  intro r
  have mp : 0<m := Nat.zero_lt_of_lt i.isLt
  obtain ⟨p,hit,_,h⟩ := prepare_run r (vector w x) s rfl kp mp vs len
  rw [answer,hit,Option.bind_some]
  by_cases good : shape p = true
  · rw [ite_eq_left good]
    have le := BitSparseRecovery.replay_width s kp m mp vs len p hit good
    have g := positive s fw bw i d e hm hn p x good le
    apply (h.seq g).sweep keep (initial_bound r x vs len)
    rw [retain]
    rfl
  · rw [ite_eq_right good]
    have g := (reject r (vector w x) p good).mono
      (show 3 ≤ branchPrice (weight fw) (weight bw) m n w k by unfold branchPrice; omega)
    apply (h.seq g).sweep keep (initial_bound r x vs len)
    rw [retain]
    rfl

theorem actual (kp : 0<k) (hm : m≤2^w) (hn : n≤2^w)
    (x u : Table m (Code k)) :
    let f := seedWord s
    let vs := (BitSparseIndexed.observe f fw bw d e u (2*m) x).1
    let r := fixed s fw bw i d e w
    let reply := (BitSparseCost.trial f fw bw i d e x u).reply
    program.Exec (start r w x vs) (response r w reply) (bound (weight fw) (weight bw) m n w k) := by
  intro f vs r reply
  have len : vs.length=2*m := (BitSparseIndexed.observe_visits f fw bw d e u x _).1
  have eq : reply=answer s fw bw i d e vs x := by
    unfold reply BitSparseCost.trial answer vs f
    dsimp only
    split <;> simp_all only [Option.bind_none,Option.bind_some]
    split <;> rfl
  rw [eq]
  exact run s fw bw i d e kp hm hn vs len x

end BitTape.Solve
#print axioms BitTape.Solve.actual
