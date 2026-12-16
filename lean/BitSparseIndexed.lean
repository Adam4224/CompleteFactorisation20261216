module

public import SparseSequentialTrial
public import SparseSupportTranspose

@[expose] public section

/-! Astra 6.2. Indexed arrays for the two sparse products, the scalar
observation and polynomial replay. The clock counts array-loop visits,
independent of any ordering needed by a sequential machine. -/
namespace BitSparseIndexed
open SparseSupportTranspose (Table)
open SparseSequentialProducts (coordinates edges edges_length)
open SparseSequentialBits (prod)
open SparseSolverField (Seed)
open SparseBitPolynomial (Word)
open SparseRecoveryCodec (Code PolyTape)
set_option maxHeartbeats 6200000

def tabulate {n : ℕ} {V : Type*} (f : Fin n→V) : Table n V :=
  ⟨Array.ofFn f,Array.size_ofFn⟩

@[simp] theorem get_tabulate {n : ℕ} {V : Type*} (f : Fin n→V) (i : Fin n) :
    (tabulate f).get i=f i := by
  simp [tabulate,SparseSupportTranspose.Table.get]

def keyed {n : ℕ} {V : Type*} (a : Table n V) : List (ℕ×V) :=
  coordinates a.get

@[simp] theorem keyed_length {n : ℕ} {V : Type*} (a : Table n V) : (keyed a).length=n :=
  SparseSequentialProducts.coordinates_length a.get

/-- One indexed load and one accumulator addition for each support index. -/
def row {n : ℕ} {V : Type*} [AddCommMonoid V] (v : Table n V) :
    List (Fin n)→V×ℕ
  | [] => (0,0)
  | i::is =>
    let result := row v is
    (v.get i+result.1,result.2+1)

theorem row_value {n : ℕ} {V : Type*} [AddCommMonoid V] (v : Table n V) (is : List (Fin n)) :
    (row v is).1=(is.map v.get).sum := by
  induction is with
  | nil=>rfl
  | cons i is ih=>simp only [row,ih,List.map_cons,List.sum_cons]

theorem row_visits {n : ℕ} {V : Type*} [AddCommMonoid V] (v : Table n V) (is : List (Fin n)) :
    (row v is).2=is.length := by
  induction is with
  | nil=>rfl
  | cons i is ih=>simp only [row,ih,List.length_cons]

def multiply {m n : ℕ} {V : Type*} [AddCommMonoid V]
    (support : Table m (List (Fin n))) (v : Table n V) : Table m V×ℕ :=
  let answers := tabulate (fun i=>row v (support.get i))
  (tabulate (fun i=>(answers.get i).1),
    ((List.finRange m).map (fun i=>(answers.get i).2)).sum)

theorem multiply_value {m n : ℕ} {V : Type*} [AddCommMonoid V]
    (support : Table m (List (Fin n))) (v : Table n V) :
    keyed (multiply support v).1=SparseSequentialJoin.dense m (edges support.get) (keyed v) := by
  rw [keyed,keyed,SparseSequentialProducts.apply_dense]
  apply congrArg coordinates
  funext i
  simp only [multiply,get_tabulate,row_value]

theorem multiply_visits {m n : ℕ} {V : Type*} [AddCommMonoid V]
    (support : Table m (List (Fin n))) (v : Table n V) :
    (multiply support v).2=(edges support.get).length := by
  simp only [multiply,get_tabulate,row_visits,edges_length]

def scale {n w : ℕ} (f : Word) (d x : Table n (Code w)) : Table n (Code w) :=
  tabulate (fun i=>prod f (d.get i) (x.get i))

theorem scale_coords {n w : ℕ} (f : Word) (d x : Fin n→Code w) :
    SparseSequentialBits.scaleTape f (coordinates d) (coordinates x)=
      coordinates (fun i=>prod f (d i) (x i)) := by
  unfold SparseSequentialBits.scaleTape coordinates
  induction (List.finRange n) with
  | nil=>rfl
  | cons i is ih=>simp only [List.map_cons,List.zipWith_cons_cons,ih]

theorem scale_value {n w : ℕ} (f : Word) (d x : Table n (Code w)) :
    keyed (scale f d x)=SparseSequentialBits.scaleTape f (keyed d) (keyed x) := by
  rw [keyed,keyed,keyed,scale_coords]
  apply congrArg coordinates
  funext i
  simp only [scale,get_tabulate]

def advance {m c w : ℕ} (f : Word)
    (forward : Table m (List (Fin c))) (backward : Table c (List (Fin m)))
    (d : Table m (Code w)) (e : Table c (Code w)) (x : Table m (Code w)) : Table m (Code w)×(ℕ×ℕ) :=
  let a := multiply backward x
  let b := multiply forward (scale f e a.1)
  (scale f d b.1,(a.2+b.2,m+c))

theorem advance_value {m c w : ℕ} (f : Word)
    (forward : Table m (List (Fin c))) (backward : Table c (List (Fin m)))
    (d : Table m (Code w)) (e : Table c (Code w)) (x : Table m (Code w)) :
    keyed (advance f forward backward d e x).1=
      SparseSequentialBits.step f m c (edges forward.get) (edges backward.get) (keyed d) (keyed e) (keyed x) := by
  unfold advance SparseSequentialBits.step
  simp only [scale_value,multiply_value]

theorem advance_visits {m c w : ℕ} (f : Word)
    (forward : Table m (List (Fin c))) (backward : Table c (List (Fin m)))
    (d : Table m (Code w)) (e : Table c (Code w)) (x : Table m (Code w)) :
    (advance f forward backward d e x).2=
      ((edges backward.get).length+(edges forward.get).length,m+c) := by
  simp only [advance,multiply_visits]

def dot {m w : ℕ} (f : Word) (u x : Table m (Code w)) : Code w :=
  ((List.finRange m).map (fun i=>prod f (u.get i) (x.get i))).sum

theorem dot_value {m w : ℕ} (f : Word) (u x : Table m (Code w)) :
    dot f u x=SparseSequentialBits.read f (keyed u) (keyed x) := by
  rw [SparseSequentialBits.read,keyed,keyed,scale_coords]
  simp [dot,coordinates,List.map_map,Function.comp_def]

def observe {m c w : ℕ} (f : Word)
    (forward : Table m (List (Fin c))) (backward : Table c (List (Fin m)))
    (d : Table m (Code w)) (e : Table c (Code w)) (u : Table m (Code w)) :
    ℕ→Table m (Code w)→List (Code w)×ℕ
  | 0,_=>([],0)
  | t+1,x=>
    let later := observe f forward backward d e u t (advance f forward backward d e x).1
    (dot f u x::later.1,later.2+1)

theorem observe_value {m c w : ℕ} (f : Word)
    (forward : Table m (List (Fin c))) (backward : Table c (List (Fin m)))
    (d : Table m (Code w)) (e : Table c (Code w)) (u : Table m (Code w))
    (t : ℕ) (x : Table m (Code w)) :
    (observe f forward backward d e u t x).1 =
      SparseSequentialBits.observations f m c (edges forward.get) (edges backward.get)
        (keyed d) (keyed e) (keyed u) t (keyed x) := by
  induction t generalizing x with
  | zero=>rfl
  | succ t ih=>
    simp only [observe,SparseSequentialBits.observations,dot_value,ih,advance_value]

theorem observe_visits {m c w : ℕ} (f : Word)
    (forward : Table m (List (Fin c))) (backward : Table c (List (Fin m)))
    (d : Table m (Code w)) (e : Table c (Code w)) (u x : Table m (Code w)) (t : ℕ) :
    (observe f forward backward d e u t x).1.length=t ∧
      (observe f forward backward d e u t x).2=t := by
  induction t generalizing x with
  | zero=>exact ⟨rfl,rfl⟩
  | succ t ih=>
    have h := ih (advance f forward backward d e x).1
    simp only [observe,List.length_cons,h.1,h.2,true_and]

def combine {m w : ℕ} (f : Word) (a : Code w) (x z : Table m (Code w)) : Table m (Code w) :=
  tabulate (fun i=>prod f a (x.get i)+z.get i)

theorem combine_value {m w : ℕ} (f : Word) (a : Code w) (x z : Table m (Code w)) :
    keyed (combine f a x z)=
      SparseSequentialEvaluation.plusTape (SparseSequentialEvaluation.timesTape f a (keyed x)) (keyed z) := by
  simp only [keyed,combine,get_tabulate,SparseSequentialEvaluation.timesTape,coordinates,List.map_map,Function.comp_def]
  unfold SparseSequentialEvaluation.plusTape
  induction (List.finRange m) with
  | nil=>rfl
  | cons i is ih=>simp only [List.map_cons,List.zipWith_cons_cons,ih]

def replay {m c w : ℕ} (f : Word)
    (forward : Table m (List (Fin c))) (backward : Table c (List (Fin m)))
    (d : Table m (Code w)) (e : Table c (Code w)) : PolyTape w→Table m (Code w)→Table m (Code w)×ℕ
  | [],_=>(tabulate (fun _=>0),0)
  | a::as,x=>
    let rest := replay f forward backward d e as (advance f forward backward d e x).1
    (combine f a x rest.1,rest.2+1)

theorem replay_value {m c w : ℕ} (f : Word)
    (forward : Table m (List (Fin c))) (backward : Table c (List (Fin m)))
    (d : Table m (Code w)) (e : Table c (Code w)) (p : PolyTape w) (x : Table m (Code w)) :
    keyed (replay f forward backward d e p x).1=
      SparseSequentialEvaluation.evaluate f m c (edges forward.get) (edges backward.get)
        (keyed d) (keyed e) p (keyed x) := by
  induction p generalizing x with
  | nil => simp [replay,SparseSequentialEvaluation.evaluate,SparseSequentialEvaluation.zeroTape,keyed,coordinates,List.map_map,Function.comp_def]
  | cons a p ih =>
    simp only [replay,SparseSequentialEvaluation.evaluate,combine_value,ih,advance_value]

theorem replay_visits {m c w : ℕ} (f : Word)
    (forward : Table m (List (Fin c))) (backward : Table c (List (Fin m)))
    (d : Table m (Code w)) (e : Table c (Code w)) (p : PolyTape w) (x : Table m (Code w)) :
    (replay f forward backward d e p x).2=p.length := by
  induction p generalizing x with
  | nil=>rfl
  | cons a p ih=>simp only [replay,ih,List.length_cons]

end BitSparseIndexed
set_option linter.hashCommand false in
#print axioms BitSparseIndexed.advance_value
set_option linter.hashCommand false in
#print axioms BitSparseIndexed.observe_value
set_option linter.hashCommand false in
#print axioms BitSparseIndexed.replay_value
set_option linter.hashCommand false in
#print axioms BitSparseIndexed.advance_visits
set_option linter.hashCommand false in
#print axioms BitSparseIndexed.observe_visits
set_option linter.hashCommand false in
#print axioms BitSparseIndexed.replay_visits
