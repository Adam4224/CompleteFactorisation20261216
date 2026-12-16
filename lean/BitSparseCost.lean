module

public import BitSparseIndexed
public import BitSparseRecovery
public import SparseBitCharges
public import LiteralSparsePacket
public import SparseFiniteSolver

@[expose] public section

/-! Astra 6.2. One bounded indexed-array sparse solve and its bit budget.
The input consists of canonical coordinate tables and the two oriented
support tables. Epoch/archive construction has a separate input budget. -/
namespace BitSparseCost
open BitSparseIndexed
open SparseSupportTranspose (Table)
open SparseSequentialProducts (coordinates edges)
open SparseSequentialTrial (atCoordinate at_coordinates mark project zeroField zeroBinary)
open SparseRecoveryCodec (Code PolyTape isZeroCode)
open SparseBitField (seedWord)
open SparseBitPolynomial (Word)
open SparseSolverField (Seed width)
open scoped BigOperators
set_option maxHeartbeats 9000000

/-- Both validations use the original backward support. The second
validation is reached only if the first gate and basis-bit selection pass. -/
def check {m c w : ℕ} (bw : Table c (List (Fin m))) (i : Fin m) (z : Table m (Code w)) :
    Option (List (ℕ×ZMod 2))×ℕ :=
  if zeroField (keyed (multiply bw z).1) && !isZeroCode (z.get i) then
    match (List.finRange w).find? (fun j=>decide (z.get i j=1)) with
    | none => (none,1)
    | some j =>
      let x := tabulate (fun a=>z.get a j)
      (if x.get i=1 ∧ zeroBinary (keyed (multiply bw x).1)=true then some (keyed x) else none,2)
  else (none,1)

theorem project_value {m w : ℕ} (z : Table m (Code w)) (j : Fin w) :
    project (keyed z) j=keyed (tabulate (fun a=>z.get a j)) := by
  simp only [project,keyed,coordinates,List.map_map,Function.comp_def,get_tabulate]

theorem check_value {m c w : ℕ} (bw : Table c (List (Fin m))) (i : Fin m) (z : Table m (Code w)) :
    (check bw i z).1=SparseSequentialTrial.check c (edges bw.get) i.val (keyed z) := by
  unfold check SparseSequentialTrial.check
  rw [multiply_value]
  have atz : atCoordinate (keyed z) i.val=z.get i := at_coordinates z.get i
  rw [atz,mark,atz]
  split
  · rename_i gate
    cases (List.finRange w).find? (fun j=>decide (z.get i j=1)) with
    | none => rfl
    | some j =>
      rw [Option.bind_some]
      rw [project_value]
      let x := tabulate (fun a=>z.get a j)
      change (if x.get i=1 ∧ zeroBinary (keyed (multiply bw x).1)=true then some (keyed x) else none)=_
      rw [multiply_value]
      change _=(if atCoordinate (keyed x) i.val=1 ∧
        zeroBinary (SparseSequentialJoin.dense c (edges bw.get) (keyed x))=true then some (keyed x) else none)
      rw [show atCoordinate (keyed x) i.val=x.get i from at_coordinates x.get i]
  · rfl

theorem check_visits {m c w : ℕ} (bw : Table c (List (Fin m))) (i : Fin m) (z : Table m (Code w)) :
    (check bw i z).2=1 ∨ (check bw i z).2=2 := by
  unfold check
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inl rfl

structure Run where
  reply : Option (List (ℕ×ZMod 2))
  observations : ℕ
  replayed : ℕ
  validations : ℕ

def trial {m c w : ℕ} (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (i : Fin m) (d : Table m (Code w)) (e : Table c (Code w)) (v u : Table m (Code w)) : Run :=
  let reads := observe f fw bw d e u (2*m) v
  match SparseRecoveryEuclid.recover f m reads.1 with
  | none => ⟨none,reads.2,0,0⟩
  | some p =>
    if SparseSequentialEvaluation.shape p then
      let z := replay f fw bw d e (SparseRecoveryEuclid.trim p.tail) v
      let ans := check bw i z.1
      ⟨ans.1,reads.2,z.2,ans.2⟩
    else ⟨none,reads.2,0,0⟩

theorem trial_value {m c w : ℕ} (f : Word) (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (i : Fin m) (d : Table m (Code w)) (e : Table c (Code w)) (v u : Table m (Code w)) :
    (trial f fw bw i d e v u).reply=SparseSequentialTrial.trial f m c (edges fw.get) (edges bw.get)
      i.val (keyed d) (keyed e) (keyed v) (keyed u) := by
  dsimp only [trial,SparseSequentialTrial.trial]
  rw [←observe_value]
  split
  · rename_i hit
    rw [hit]
    rfl
  · rename_i p hit
    rw [hit,Option.bind_some]
    by_cases good : SparseSequentialEvaluation.shape p=true
    · simp only [if_pos good,check_value,replay_value]
    · simp only [if_neg good]

theorem trial_counts {m c w : ℕ} (s : Seed w) (pos : 0<w)
    (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m))) (i : Fin m)
    (d : Table m (Code w)) (e : Table c (Code w)) (v u : Table m (Code w)) :
    let a := trial (seedWord s) fw bw i d e v u
    a.observations=2*m ∧ a.replayed≤m ∧ a.validations≤2 := by
  dsimp only
  have mp : 0<m := Nat.zero_lt_of_lt i.isLt
  have h := observe_visits (seedWord s) fw bw d e u v (2*m)
  dsimp only [trial]
  split
  · exact ⟨h.2,Nat.zero_le _,Nat.zero_le _⟩
  · rename_i p hit
    split
    · rename_i shape
      simp only [replay_visits]
      refine ⟨h.2,BitSparseRecovery.replay_width s pos m mp _ h.1 p hit shape,?_⟩
      rcases check_visits bw i (replay (seedWord s) fw bw d e (SparseRecoveryEuclid.trim p.tail) v).1
        with one|two <;> omega
    · exact ⟨h.2,Nat.zero_le _,Nat.zero_le _⟩

theorem seed_upper (m : ℕ) (mp : 0<m) : 2^(width m)<128*m^2 := by
  have h := SparseBitCharges.candidate_slots m mp
  rwa [SparseBitSeed.candidate_length] at h

/-- Word operation budget for passes over resident arrays. `q` is the
sum of the executed quotient shifts. Predicate and trim scans, the two
cofactor updates, normalization, and the padded division scratch are
covered by the recovery term. `seedSlots` includes candidate generation
and checking one candidate per slot. -/
def charged (m c S j q seedSlots : ℕ) (a : Run) : ℕ :=
  (a.observations+a.replayed+a.validations)*(S+4*(m+c+1))+
    (2*m+q+2)*(12*(2*m+1))+seedSlots+(3*m+c+j+1)

def printedCharge (m c S j : ℕ) : ℕ :=
  (3*m+2)*(S+4*(m+c+1))+(4*m+2)*(12*(2*m+1))+128*m^2+(3*m+c+j+1)

theorem charged_le {m c S j q n : ℕ} {a : Run}
    (o : a.observations=2*m) (r : a.replayed≤m) (v : a.validations≤2)
    (qsmall : q≤2*m) (seed : n≤128*m^2) :
    charged m c S j q n a≤printedCharge m c S j := by
  unfold charged printedCharge
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega))) seed) _

/-- Operation count for each seed outcome. The caller may price the counted
operations at any common bit cost. Both support orientations contribute to `S`. -/
theorem actual_bit_bound {m c : ℕ} (s : Seed (width m))
    (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m))) (i : Fin m)
    (d : Table m (Code (width m))) (e : Table c (Code (width m)))
    (v u : Table m (Code (width m))) (j : ℕ) :
    let w := width m
    let o := (observe (seedWord s) fw bw d e u (2*m) v).1
    let q := (SparseRecoveryTrace.shifts (seedWord s) m (2*m)
      (SparseRecoveryEuclid.first w m) (SparseRecoveryEuclid.second o.reverse)).sum
    let S := (edges fw.get).length+(edges bw.get).length
    charged m c S j q (SparseBitSeed.candidates w).length (trial (seedWord s) fw bw i d e v u)
      ≤printedCharge m c S j := by
  dsimp only
  have mp : 0<m := Nat.zero_lt_of_lt i.isLt
  have pos := SparseSolverField.width_pos mp
  have len := (observe_visits (seedWord s) fw bw d e u v (2*m)).1
  have q := (BitSparseRecovery.actual_frame s pos m mp _ len).1
  have counts := trial_counts s pos fw bw i d e v u
  exact charged_le counts.1 counts.2.1 counts.2.2 q (SparseBitCharges.candidate_slots m mp).le

theorem printed_simplify {m c S j : ℕ} (mp : 0<m) (cp : c≤m) :
    printedCharge m c S j≤512*(m*S+m^2+j+1) := by
  have mm : m≤m*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (show 1≤m by omega)
  have mS : S≤m*S := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right S (show 1≤m by omega)
  have term : (3*m+2)*(S+4*(m+c+1))≤(3*m+2)*(S+4*(m+m+1)) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  unfold printedCharge
  nlinarith only [term,cp,mm,mS]

/-- Uniform expected-cost bound in cleared-denominator form, with any
finite history-dependent sample domain. -/
theorem finite_mean {T : Type*} (pool : Finset T) (cost : T→ℕ) (B : ℕ)
    (bound : ∀ t∈pool,cost t≤B) : (∑ t∈pool,cost t)≤pool.card*B := by
  calc
    _ ≤ ∑ _t∈pool,B := Finset.sum_le_sum bound
    _ = _ := by simp

section Canonical
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds)
open SparseSequentialProducts (forwardEdges backwardEdges)
open SparseSequentialBits (encoded)
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable {A : Matrix R C (ZMod 2)}

def front (P : Pattern A) : Table (Fintype.card R) (List (Fin (Fintype.card C))) :=
  tabulate (fun i=>(P.row (P.rowOrder.symm i)).map P.colOrder)

def back (P : Pattern A) : Table (Fintype.card C) (List (Fin (Fintype.card R))) :=
  tabulate (fun i=>(P.col (P.colOrder.symm i)).map P.rowOrder)

theorem front_edges (P : Pattern A) : edges (front P).get=forwardEdges P := by
  unfold forwardEdges front
  apply congrArg edges
  funext i
  exact get_tabulate _ _

theorem back_edges (P : Pattern A) : edges (back P).get=backwardEdges P := by
  unfold backwardEdges back
  apply congrArg edges
  funext i
  exact get_tabulate _ _

noncomputable def encode {w n : ℕ} (s : Seed w) (v : Fin n→s.Scalar) : Table n (Code w) :=
  tabulate (fun i=>s.codec.symm (v i))

theorem encode_keyed {w n : ℕ} (s : Seed w) (v : Fin n→s.Scalar) :
    keyed (encode s v)=encoded s v := by
  unfold keyed encoded encode
  apply congrArg coordinates
  funext i
  exact get_tabulate _ _

noncomputable def canonical {w : ℕ} (s : Seed w) (P : Pattern A) (i : R)
    (t : Seeds R C s.Scalar) : Run :=
  trial (seedWord s) (front P) (back P) (P.rowOrder i)
    (encode s (t.1.1 ∘ P.rowOrder.symm)) (encode s (t.1.2 ∘ P.colOrder.symm))
    (encode s (t.2.1 ∘ P.rowOrder.symm)) (encode s (t.2.2 ∘ P.rowOrder.symm))

theorem canonical_value {w : ℕ} (s : Seed w) (pos : 0<w) (P : Pattern A) (i : R)
    (t : Seeds R C s.Scalar) :
    (canonical s P i t).reply=(SparseFiniteSolver.execute A s.basis i t).map
      (fun x=>coordinates (x ∘ P.rowOrder.symm)) := by
  unfold canonical
  rw [trial_value,front_edges,back_edges]
  simp only [encode_keyed]
  rw [SparseSequentialTrial.actual_bits s P pos,Pattern.trial_eq]
  rfl

/-- Uniform count on the same four independent inputs as the printed
solver. Via `Seed.tapeCodec` each sample is exactly one bit packet. -/
theorem finite_failure (s : Seed (width (Fintype.card R))) (P : Pattern A) (i : R)
    (feasible : RetainedPivotMarkCore.Feasible A i) :
    (16*Fintype.card R)*(SparseFiniteSolver.events
      (fun t : Seeds R C s.Scalar=>(canonical s P i t).reply=none)).card≤Fintype.card (Seeds R C s.Scalar) := by
  classical
  have pos := SparseSolverField.width_pos (Fintype.card_pos_iff.mpr ⟨i⟩)
  have same : SparseFiniteSolver.events (fun t : Seeds R C s.Scalar=>(canonical s P i t).reply=none)=
      SparseFiniteSolver.failure A s.basis i := by
    ext t
    unfold SparseFiniteSolver.failure
    simp only [SparseFiniteSolver.mem_events,canonical_value s pos P i]
    cases SparseFiniteSolver.execute A s.basis i t <;> simp
  rw [same]
  apply SparseFiniteSolver.printed_price A s.basis i feasible
  rw [s.cardinality]
  exact SparseSolverField.width_bound _

end Canonical

theorem packet_count {j m c w : ℕ} (t : KalaiExactCoin.Word j×Seed.Tape w (Fin m) (Fin c))
    (tail : List Bool) :
    (LiteralSparsePacket.write t).length=j+(3*m+c)*w ∧
    LiteralSparsePacket.read j m c w (LiteralSparsePacket.write t++tail)=
      some (LiteralSparsePacket.packet t,tail) :=
  ⟨LiteralSparsePacket.write_length t,LiteralSparsePacket.roundtrip t tail⟩

end BitSparseCost
set_option linter.hashCommand false in
#print axioms BitSparseCost.trial_value
set_option linter.hashCommand false in
#print axioms BitSparseCost.trial_counts
set_option linter.hashCommand false in
#print axioms BitSparseCost.packet_count
set_option linter.hashCommand false in
#print axioms BitSparseCost.actual_bit_bound
set_option linter.hashCommand false in
#print axioms BitSparseCost.printed_simplify
set_option linter.hashCommand false in
#print axioms BitSparseCost.finite_mean
set_option linter.hashCommand false in
#print axioms BitSparseCost.canonical_value
set_option linter.hashCommand false in
#print axioms BitSparseCost.finite_failure
