module

public import BitTapeSparseActual

@[expose] public section

/-! The source pattern can order columns arbitrarily. The physical
transpose lists them by increasing row number. They have the same
contributions, including empty columns, by a permutation argument. -/
namespace BitTape.Sparse
open SparseSupportTranspose (Table columns column_member column_nodup)
open SparsePrintedIteration (Pattern)
open BitSparseCost (front back)
open SparseRecoveryCodec (Code)
open BitSparseIndexed (multiply row_value tabulate get_tabulate advance observe)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

theorem membership {α β : Type} (e : α ≃ β) (xs : List α) (i : β) :
    i ∈ xs.map e ↔ e.symm i ∈ xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    simpa only [Equiv.symm_apply_apply] using h
  · exact fun h => ⟨_,h,e.apply_symm_apply i⟩

variable {R C : Type} [Fintype R] [Fintype C]
variable {A : Matrix R C (ZMod 2)} {k : ℕ} (P : Pattern A)

theorem front_nd (i : Fin (Fintype.card R)) : ((front P).get i).Nodup := by
  rw [front,get_tabulate]
  exact (P.rowDistinct _).map P.colOrder.injective

theorem back_nd (j : Fin (Fintype.card C)) : ((back P).get j).Nodup := by
  rw [back,get_tabulate]
  exact (P.colDistinct _).map P.rowOrder.injective

theorem column_perm (j : Fin (Fintype.card C)) :
    ((columns (front P).get).get j).Perm ((back P).get j) := by
  apply (List.perm_ext_iff_of_nodup (column_nodup _ (front_nd P) j) (back_nd P j)).mpr
  intro i
  rw [column_member _ (front_nd P),front,back,get_tabulate,get_tabulate,
    membership,membership,P.rowSupport,P.colSupport]

theorem column_product {V : Type} [AddCommMonoid V] (x : Table (Fintype.card R) V) :
    (multiply (columns (front P).get) x).1 = (multiply (back P) x).1 := by
  unfold multiply
  apply congrArg tabulate
  funext j
  simp only [get_tabulate,row_value]
  exact ((column_perm P j).map x.get).sum_eq

variable (s : Seed k) (d : Table (Fintype.card R) (Code k)) (e : Table (Fintype.card C) (Code k))

theorem column_step :
    Iterate.step s (front P) (columns (front P).get) d e =
      Iterate.step s (front P) (back P) d e := by
  funext x
  simp only [Iterate.step,advance,column_product]

theorem column_observe (u : Table (Fintype.card R) (Code k)) (t : ℕ) (x : Table (Fintype.card R) (Code k)) :
    observe (seedWord s) (front P) (columns (front P).get) d e u t x =
      observe (seedWord s) (front P) (back P) d e u t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [observe,observe]
    simp only [advance,column_product,ih]

end BitTape.Sparse
#print axioms BitTape.Sparse.column_step
#print axioms BitTape.Sparse.column_observe
