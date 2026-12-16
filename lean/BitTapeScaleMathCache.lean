module

public import BitTapeScaleMathProd

@[expose] public section

/-! A producer of the binary masks with one field multiplication per
column. The producer folds a stream of k basis columns into k row lists.
The field word is the result of the solver's literal seed search. -/
namespace BitTape.ScaleMath
open SparseBitPolynomial (Word)
open SparseRecoveryCodec (Code)
open SparseSequentialBits (prod Tape)
open BitTape.Sparse (encode length_encode)
variable {k : ℕ}

def columns (f : Word) (a : Code k) : List (List Bool) :=
  (List.finRange k).map fun j => encode (prod f a (unit j))

def transposeBits (k : ℕ) (cs : List (List Bool)) :=
  cs.foldr (List.zipWith List.cons) (List.replicate k [])

def generate (f : Word) (a : Code k) := transposeBits k (columns f a)

@[simp] theorem columns_length (f : Word) (a : Code k) : (columns f a).length = k := by
  simp [columns]

theorem columns_width (f : Word) (a : Code k) :
    ∀ c∈columns f a, c.length = k := by
  intro c h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact length_encode _

private theorem zip_columns (g : Fin k → Bool) (h : Fin k → List Bool) :
    List.zipWith List.cons (List.ofFn g) (List.ofFn h) =
      List.ofFn (fun i=>g i :: h i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.zipWith_cons_cons]
    exact congrArg (List.cons _) (ih (fun i=>g i.succ) (fun i=>h i.succ))

theorem transpose_eq (g : Fin k → Fin k → Bool) (js : List (Fin k)) :
    transposeBits k (js.map (fun j=>List.ofFn (fun i=>g i j))) =
      List.ofFn (fun i=>js.map (fun j=>g i j)) := by
  induction js with
  | nil => exact (List.ofFn_const k ([] : List Bool)).symm
  | cons j js ih =>
    unfold transposeBits at ih ⊢
    simp only [List.map_cons,List.foldr_cons,ih,zip_columns]

theorem generate_eq (f : Word) (a : Code k) : generate f a = masks f a := by
  have eq := transpose_eq (fun i j=>decide (prod f a (unit j) i ≠ 0)) (List.finRange k)
  unfold generate columns
  rw [show (fun j=>encode (prod f a (unit j))) =
    (fun j=>List.ofFn (fun i=>decide (prod f a (unit j) i ≠ 0))) by rfl,eq]
  exact congrArg List.ofFn (funext fun i=>List.ofFn_eq_map.symm)

def generateBlocks (f : Word) (d : Tape k) := d.map (fun a=>generate f a.2)

theorem generateBlocks_eq (f : Word) (d : Tape k) :
    generateBlocks f d = blocks f d := by simp [generateBlocks,blocks,generate_eq]

theorem generated_width (f : Word) (d : Tape k) :
    (generateBlocks f d).length = d.length ∧
    ∀ ms∈generateBlocks f d, ms.length=k ∧ ∀ row∈ms, row.length=k := by
  rw [generateBlocks_eq]
  refine ⟨List.length_map _,?_⟩
  intro ms h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact ⟨length_masks _ _,masks_width _ _⟩

open SparseBitSeed (search candidates exact_word)
open SparseFieldSeedSearch (picked)
open SparseBitField (seedWord)

theorem generated_by_search (pos : 0<k) (d : Tape k) :
    (search k (candidates k)).map (fun f=>generateBlocks f d) =
      some (blocks (seedWord (picked k pos)) d) := by
  rw [exact_word k pos,Option.map_some,generateBlocks_eq]

end BitTape.ScaleMath
#print axioms BitTape.ScaleMath.generate_eq
#print axioms BitTape.ScaleMath.generated_by_search
