module

public import BitYSparseTab

@[expose] public section

/-! A counted implementation of matrix application on the actual binary
tree interpreter. The number of visits is affine in the total number of
stored entries (with repetitions), given fixed dimensions and widths. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Vector)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (row matrix)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {m n w : ℕ} {u x : T} {s : Table m (List (Fin n))} {v : Vector n w}

theorem matrix_work (s : Table m (List (Fin n))) (v : Vector n w) :
    (matrix s v).work=(∑ i:Fin m,(row v (s.get i)).work)+4*m := by
  simp only [matrix,BitSparsePaidFold.widen,BitSparsePaidFold.castValue,BitSparsePaidFold.tab,
    BitSparseIndexed.get_tabulate,←List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_def,id_eq]

def push (x f ρ : T) : T := .pair x (.pair f ρ)
def callback : T := .app (.app (.app (.app rowCode (index 4)) (index 3)) (index 1))
  (get (index 2) .arg)
def matrixBody : T := tab (index 4) callback
def matrixEnv (m n w : ℕ) (u x ρ : T) : T :=
  push x matrixBody (push u (.lam matrixBody) (push (num w) (.lam (.lam matrixBody))
    (push (num n) (.lam (.lam (.lam matrixBody)))
    (push (num m) (.lam (.lam (.lam (.lam matrixBody)))) ρ))))
def matrixBound (m w S : ℕ) := S*(8*(w+1)+3)+m*(w+1)+4*m
def matrixCost (m n w S : ℕ) :=
  let B := matrixBound m w S
  10+((S+m)*rowCost n w B+m*(22*m.size+64))+tabCost m B

theorem matrix_counted (hs : RSupport m n s u) (hv : RVector n w v x) (ρ : T) :
    ∃ y,Within matrixBody (matrixEnv m n w u x ρ) y
      (matrixCost m n w (edges s.get).length) ∧ RR (RVector m w) (matrix s v) y := by
  let B := matrixBound m w (edges s.get).length
  let work := fun i=>(row v (s.get i)).work
  let C := fun i=>((s.get i).length+1)*rowCost n w B+(22*m.size+64)
  have ok : (∑ i,work i)+4*m≤B := (matrix_work s v).symm.le.trans (matrix s v).fits
  let env := matrixEnv m n w u x ρ
  have each (i : Fin m) : ∃ t,Within callback (push (num i.val) callback env)
        (paid t (work i)) (C i) ∧ RPacked w (BitSparseCorePrice.row v (s.get i)).1 t := by
    have ri : work i≤B :=
      (Finset.single_le_sum (f:=work) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans
        ((Nat.le_add_right _ _).trans ok)
    let e := push (num i.val) callback env
    have en := idx 4 (num n) (env:=e) rfl
    have ew := idx 3 (num w) (env:=e) rfl
    have ev := idx 1 x (env:=e) rfl
    obtain ⟨t,et,ht⟩ := get_eval hs (idx 2 u (env:=e) rfl) i Within.arg
    obtain ⟨z,ez,hz⟩ := row_counted hv ht ri (push (num n) (.lam (.lam (.lam rowBody))) e)
    refine ⟨z,?_,hz⟩
    apply ((((Within.lam.app en .lam).app ew .lam).app ev .lam).app et ez).mono
    unfold C
    omega
  have sum : (∑ i,C i)=((edges s.get).length+m)*rowCost n w B+m*(22*m.size+64) := by
    have h : (edges s.get).length=∑ i,(s.get i).length := by
      rw [SparseSequentialProducts.edges_length,←List.ofFn_id,List.map_ofFn,List.sum_ofFn]
      rfl
    simp only [C,h,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    ring
  obtain ⟨y,ey,hy⟩ := tab_eval (idx 4 (num m) (env:=env) rfl) each ok
  rw [sum,show (∑ i,work i)+4*m=(matrix s v).work from (matrix_work s v).symm] at ey
  refine ⟨_,ey,paid_rep _ ?_⟩
  simpa only [BitSparseCorePrice.applyMatrix,BitSparseIndexed.get_tabulate] using hy

end BitYSparseCode
open BitYSparseCode BitXCode
set_option autoImplicit false

def YPrograms.code.BitSparsePaidVector.row : T := rowCode
theorem YPrograms.correct.BitSparsePaidVector.row (ρ : T) :
    Realizes (Arrow RN fun {n}=>Arrow RN fun {w}=>Arrow (RVector n w) fun _v=>
      Arrow (RL (RF n)) fun _xs=>RR (RPacked w))
    (@BitSparsePaidVector.row) YPrograms.code.BitSparsePaidVector.row ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  intro v x hv
  apply Realizes.lam
  intro xs t ht
  obtain ⟨z,e,h⟩ := row_counted hv ht (_root_.BitSparsePaidVector.row v xs).fits
    (push (num n) (.lam (.lam (.lam rowBody))) ρ)
  exact ⟨_,e.value,paid_rep _ h⟩

def YPrograms.code.BitSparsePaidVector.matrix : T := .lam (.lam (.lam (.lam (.lam matrixBody))))
theorem YPrograms.correct.BitSparsePaidVector.matrix (ρ : T) :
    Realizes (Arrow RN fun {m}=>Arrow RN fun {n}=>Arrow RN fun {w}=>
      Arrow (RSupport m n) fun _s=>Arrow (RVector n w) fun _v=>RR (RVector m w))
    (@BitSparsePaidVector.matrix) YPrograms.code.BitSparsePaidVector.matrix ρ := by
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  intro s u hs
  apply Realizes.lam
  intro v x hv
  obtain ⟨y,ev,hy⟩ := matrix_counted hs hv ρ
  exact ⟨y,ev.value,hy⟩

set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitSparsePaidVector.matrix
