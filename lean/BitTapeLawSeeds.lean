module

public import BitTapeSparseActual
public import BitTapeKey
public import LiteralSparseFair

@[expose] public section

/-! A zero-bit mark with four literal coefficient vectors. The
physical packet order is d, e, v, u. Coordinates are reindexed by
the exact row and column permutations of the supplied pattern. -/
noncomputable section
namespace BitTape.Law
open SparseSolverField (Seed width)
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds events)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open BitSparseIndexed (keyed tabulate)
open BitSparseCost (canonical)
open BitTape.Field (poly)
open BitTape.Sparse (rowInput colInput)
open LiteralSparseFair (Raw)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 14000
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : Matrix R C (ZMod 2)} {k : ℕ}

abbrev Input (m n k : ℕ) :=
  KalaiExactCoin.Word 0 × Seed.Tape k (Fin m) (Fin n)

def discard (m n k : ℕ) : Input m n k ≃ Seed.Tape k (Fin m) (Fin n) where
  toFun := Prod.snd
  invFun t := ((),t)
  left_inv := by rintro ⟨j,t⟩; cases j; rfl
  right_inv _ := rfl

def seeds (s : Seed k) (P : Pattern A) :
    Input (Fintype.card R) (Fintype.card C) k ≃ Seeds R C s.Scalar :=
  let r := Equiv.arrowCongr P.rowOrder.symm s.codec
  let c := Equiv.arrowCongr P.colOrder.symm s.codec
  (discard _ _ _).trans ((r.prodCongr c).prodCongr (r.prodCongr r))

theorem column_poly {m : ℕ} (v : Table m (Code k)) :
    Column.source (keyed v) = poly (List.ofFn v.get) := by
  simp only [Column.source,keyed,SparseSequentialProducts.coordinates,List.flatMap_map,
    poly,List.ofFn_eq_map]
  rfl

variable (s : Seed k) (P : Pattern A) (t : Input (Fintype.card R) (Fintype.card C) k)

theorem d_table : rowInput s P (seeds s P t).1.1 = tabulate t.2.1.1 := by
  unfold rowInput BitSparseCost.encode
  apply congrArg tabulate
  funext i
  change s.codec.symm (s.codec (t.2.1.1 (P.rowOrder (P.rowOrder.symm i)))) = t.2.1.1 i
  simp

theorem e_table : colInput s P (seeds s P t).1.2 = tabulate t.2.1.2 := by
  unfold colInput BitSparseCost.encode
  apply congrArg tabulate
  funext i
  change s.codec.symm (s.codec (t.2.1.2 (P.colOrder (P.colOrder.symm i)))) = t.2.1.2 i
  simp

theorem v_table : rowInput s P (seeds s P t).2.1 = tabulate t.2.2.1 := by
  unfold rowInput BitSparseCost.encode
  apply congrArg tabulate
  funext i
  change s.codec.symm (s.codec (t.2.2.1 (P.rowOrder (P.rowOrder.symm i)))) = t.2.2.1 i
  simp

theorem u_table : rowInput s P (seeds s P t).2.2 = tabulate t.2.2.2 := by
  unfold rowInput BitSparseCost.encode
  apply congrArg tabulate
  funext i
  change s.codec.symm (s.codec (t.2.2.2 (P.rowOrder (P.rowOrder.symm i)))) = t.2.2.2 i
  simp

theorem get {m : ℕ} (v : Fin m → Code k) : (tabulate v).get = v :=
  funext (BitSparseIndexed.get_tabulate v)

theorem d_eq : poly (List.ofFn t.2.1.1) = Column.source (keyed (rowInput s P (seeds s P t).1.1)) := by
  rw [column_poly,d_table,get]

theorem e_eq : poly (List.ofFn t.2.1.2) = Column.source (keyed (colInput s P (seeds s P t).1.2)) := by
  rw [column_poly,e_table,get]

theorem v_eq : poly (List.ofFn t.2.2.1) = poly (List.ofFn (rowInput s P (seeds s P t).2.1).get) := by
  rw [v_table,get]

theorem u_eq : poly (List.ofFn t.2.2.2) = Column.source (keyed (rowInput s P (seeds s P t).2.2)) := by
  rw [column_poly,u_table,get]

end BitTape.Law
#print axioms BitTape.Law.d_eq
#print axioms BitTape.Law.v_eq
