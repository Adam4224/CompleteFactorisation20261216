module

public import SparseTailEvaluate
public import LatePublicSparseErasure

@[expose] public section

/-! Astra 6.2. Numerical replay equality also holds on a malformed or
uncertified public history. It uses only the bounded dimensions of the
literal sparse row/transpose lists. -/
namespace LiteralNumericReplay
open SparseTailEvaluate SparseSequentialEvaluation
open SparseSequentialBits SparseSequentialProducts SparseSequentialJoin SparseBitPolynomial SparseSolverField
open SparseRecoveryCodec
set_option maxHeartbeats 6800000
set_option maxRecDepth 18000

variable {k r c : ℕ} (f : Word) (fw : Fin r→List (Fin c)) (bw : Fin c→List (Fin r))
variable (d : Fin r→Seed.Bits k) (e : Fin c→Seed.Bits k)

theorem scale_coord {n : ℕ} (a b : Fin n→Seed.Bits k) :
    scaleTape f (coordinates a) (coordinates b)=coordinates (fun i=>prod f (a i) (b i)) := by
  unfold scaleTape coordinates
  induction (List.finRange n) with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]

theorem times_coord {n : ℕ} (a : Seed.Bits k) (b : Fin n→Seed.Bits k) :
    timesTape f a (coordinates b)=coordinates (fun i=>prod f a (b i)) := by
  simp [timesTape,coordinates,List.map_map,Function.comp_def]

theorem plus_coord {n : ℕ} (a b : Fin n→Seed.Bits k) :
    plusTape (coordinates a) (coordinates b)=coordinates (a+b) := by
  unfold plusTape coordinates
  induction (List.finRange n) with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]; rfl

theorem zero_coord {n : ℕ} (a : Fin n→Seed.Bits k) :
    zeroTape (coordinates a)=coordinates (0 : Fin n→Seed.Bits k) := by
  simp [zeroTape,coordinates,List.map_map,Function.comp_def]

def move (v : Fin r→Seed.Bits k) : Fin r→Seed.Bits k :=
  fun i=>prod f (d i) (((fw i).map (fun j=>prod f (e j) (((bw j).map v).sum))).sum)

theorem actual_move (v : Fin r→Seed.Bits k) :
    step f r c (edges fw) (edges bw) (coordinates d) (coordinates e) (coordinates v)=
      coordinates (move f fw bw d e v) := by
  dsimp only [step]
  rw [apply_dense bw,scale_coord,apply_dense fw,scale_coord]
  rfl

def measured : PolyTape k→(Fin r→Seed.Bits k)→(Fin r→Seed.Bits k)
  | [], _ => 0
  | a::as,v => (fun i=>prod f a (v i)) + measured as (move f fw bw d e v)

theorem head_eval (p : PolyTape k) (v : Fin r→Seed.Bits k) :
    evaluate f r c (edges fw) (edges bw) (coordinates d) (coordinates e) p (coordinates v) =
      coordinates (measured f fw bw d e p v) := by
  induction p generalizing v with
  | nil => simp only [evaluate,measured,zero_coord]
  | cons z p ih => simp only [evaluate,measured,actual_move f fw bw d e,times_coord f,ih,plus_coord]

theorem tail_eval (p : PolyTape k) (v acc : Fin r→Seed.Bits k) :
    SparseTailEvaluate.run f r c (edges fw) (edges bw) (coordinates d) (coordinates e)
      p (coordinates v) (coordinates acc) = coordinates (acc+measured f fw bw d e p v) := by
  induction p generalizing v acc with
  | nil => simp only [SparseTailEvaluate.run,measured,add_zero]
  | cons z p ih =>
    simp only [SparseTailEvaluate.run,measured,actual_move f fw bw d e,times_coord f,plus_coord,ih,add_assoc]

theorem trial_eq (mark : ℕ) (v u : Fin r→Seed.Bits k) :
    SparseTailEvaluate.trial f r c (edges fw) (edges bw) mark
      (coordinates d) (coordinates e) (coordinates v) (coordinates u) =
    SparseSequentialTrial.trial f r c (edges fw) (edges bw) mark
      (coordinates d) (coordinates e) (coordinates v) (coordinates u) := by
  simp only [SparseTailEvaluate.trial,SparseSequentialTrial.trial,evaluateTail,zero_coord,
    tail_eval f fw bw d e,zero_add,head_eval f fw bw d e]

def raw {X : Type*} (code : X→ℕ) (table : List (List X)) (m mark : ℕ)
    (d e v u : SparseSequentialBits.Tape k) : Option (List (ℕ×ZMod 2)) :=
  let n := (LatePublicSparseErasure.keys code table).length
  let rs := LatePublicSparseErasure.supports code table m
  let cs := SparseSupportTranspose.columns rs
  let w := width m
  (SparseBitSeed.search w (SparseBitSeed.candidates w)).bind fun f=>
    SparseTailEvaluate.trial f m n (edges rs) (edges cs.get) mark d e v u

theorem raw_eq {X : Type*} (code : X→ℕ) (table : List (List X)) (m mark : ℕ)
    (d v u : Fin m→Seed.Bits k) (e : Fin (LatePublicSparseErasure.keys code table).length→Seed.Bits k) :
    raw code table m mark (coordinates d) (coordinates e) (coordinates v) (coordinates u) =
      LatePublicSparseErasure.raw code table m mark (coordinates d) (coordinates e) (coordinates v) (coordinates u) := by
  simp only [raw,LatePublicSparseErasure.raw,trial_eq]

end LiteralNumericReplay
set_option linter.hashCommand false in
#print axioms LiteralNumericReplay.raw_eq
