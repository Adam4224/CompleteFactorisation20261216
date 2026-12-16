module

public import RetainedLogSolver
public import RetainedSparseAssembly

@[expose] public section

/-! Astra 6.2. Arithmetic-slot count for the actual materialized
sparse solve. Label creation and machine simulation are separate. -/
noncomputable section
namespace RetainedSparseCharge
open Finset RetainedMatrixCompact SparsePrintedIteration SparseScalarTranscript
open SparseForwardRecovery SparseForwardEuclid Polynomial SparseSolverField
open scoped Classical BigOperators Polynomial Matrix
set_option maxHeartbeats 4400000
set_option maxRecDepth 15000

section Solver
variable {R C F : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] [Field F]
  [Algebra (ZMod 2) F]
variable {A : Matrix R C (ZMod 2)} (P : Pattern A)

def nnz : ℕ := ∑ r : R,(P.row r).length

theorem transpose_nnz : ∑ c : C,(P.col c).length=(nnz P) := by
  have row (i : R) :
      (P.row i).toFinset = (univ : Finset C).filter (fun j=>A i j=1) := by
    ext j
    simp only [List.mem_toFinset,P.rowSupport,mem_filter,mem_univ,true_and]
  have col (j : C) :
      (P.col j).toFinset = (univ : Finset R).filter (fun i=>A i j=1) := by
    ext i
    simp only [List.mem_toFinset,P.colSupport,mem_filter,mem_univ,true_and]
  have rowSize (i : R) : (P.row i).length = ∑ j : C,if A i j=1 then 1 else 0 := by
    rw [←List.toFinset_card_of_nodup (P.rowDistinct i),row,card_filter]
  have colSize (j : C) : (P.col j).length = ∑ i : R,if A i j=1 then 1 else 0 := by
    rw [←List.toFinset_card_of_nodup (P.colDistinct j),col,card_filter]
  simp only [nnz,rowSize,colSize]
  exact sum_comm

theorem columns_le_nnz (live : ∀ j,∃ i,A i j=1) : Fintype.card C≤(nnz P) := by
  rw [←transpose_nnz P]
  have each (j : C) : 1≤(P.col j).length := by
    obtain ⟨i,present⟩ := live j
    have h := (P.colSupport i j).mpr present
    cases e : P.col j with
    | nil => simp [e] at h
    | cons a tl => simp [e]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id] using! sum_le_sum (fun j (_ : j∈univ)=>each j)

theorem observed_length (d : R→F) (e : C→F) (u : R→F) (m : ℕ) (v : R→F) :
    (P.observe d e u m v).length=m := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => simp only [Pattern.observe,List.length_cons,ih]

end Solver

/-- The number of read iterations and vector evaluation iterations is
bounded by 2M and M. The two sparse passes inside each advance cost
one scan of the S entries in each orientation. -/
def scalarSlots (M C S eval : ℕ) :=
  (2*M+eval)*(2*S+C+3*M)+2*(S+C+1)

theorem scalar_slots (M C S eval : ℕ) (Mpos : 0<M) (live : C≤S) (evalBound : eval≤M) :
    scalarSlots M C S eval≤13*M*S+11*M^2 := by
  have zeroOne : 1≤M := Mpos
  have sides : 2*S+C+3*M≤3*S+3*M := by omega
  have loop : 2*M+eval≤3*M := by omega
  have forVerify : 2*(S+C+1)≤4*M*S+2*M^2 := by
    calc
      _ ≤ 4*S+2 := by omega
      _ = 4*1*S+2*1^2 := by norm_num
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ zeroOne))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zeroOne _))
  unfold scalarSlots
  calc
    _ ≤ (3*M)*(3*S+3*M)+(4*M*S+2*M^2) :=
      Nat.add_le_add (Nat.mul_le_mul loop sides) forVerify
    _ = _ := by ring

section Quotient
variable {F : Type*} [Field F]

theorem candidate_degree (M : ℕ) (pos : 0<M) (s : ℕ→F) {p : F[X]} (found : recover M s=some p) :
    p.natDegree≤M ∧ p.Monic := by
  obtain ⟨x,seen,valid⟩ := SparseForwardEuclid.returns M _ pos (degree_reversed M pos s)
  unfold recover at found
  rw [seen] at found
  have eq : x.den*Polynomial.C x.den.leadingCoeff⁻¹=p := Option.some.inj found
  have shape := monic_mul_leadingCoeff_inv valid.denNonzero
  refine ⟨?_,eq ▸ shape⟩
  rw [←eq,natDegree_mul valid.denNonzero (by simp [leadingCoeff_ne_zero.mpr valid.denNonzero]),natDegree_C,add_zero]
  exact valid.denSmall

theorem evaluation_fuel (M : ℕ) (pos : 0<M) (s : ℕ→F) {p q : F[X]}
    (found : recover M s=some p) (split : p=X*q) :
    q.natDegree+1≤M := by
  have bounds := candidate_degree M pos s found
  have nz : q≠0 := fun z=>bounds.2.ne_zero (by simp [split,z])
  have h := bounds.1
  rw [split,natDegree_mul X_ne_zero nz,natDegree_X,add_comm] at h
  exact h

end Quotient

section Actual
open KalaiAdaptiveTranscript PublicDependencyLedger PrintedPublicMatrixLayout

variable {N n : ℕ} {Obs Payload Result F B Aux : Type*} {K Atom Probe : F→Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {L : Log Obs Payload Result n}
variable (I : Input (N:=N) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)

theorem live_support (j : I.Columns) : ∃ i : I.Rows,I.binary i j=1 := by
  have h := (I.mem_live.mp (fromList_mem I.liveNodup j)).2
  obtain ⟨r,ret,seen⟩ := h
  have hr : r∈rowList L I.pivots := List.mem_toFinset.mp (I.retained_eq.symm ▸ ret)
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp hr
  have e : I.rowID i=r := eq
  have nz : I.binary i j≠0 := by
    unfold Input.binary
    rw [e]
    exact seen
  have small := ZMod.val_lt (I.binary i j)
  have val : (I.binary i j).val≠0 := fun h=>nz (ZMod.val_injective 2 (by simpa using h))
  exact ⟨i,ZMod.val_injective 2 (by rw [ZMod.val_one_eq_one_mod]; exact (show (I.binary i j).val=1 from by omega))⟩

theorem physical_slots (P : Pattern I.binary) (pos : 0<Fintype.card I.Rows) (k : ℕ)
    (bound : k≤Fintype.card I.Rows) :
    scalarSlots (Fintype.card I.Rows) (Fintype.card I.Columns) (nnz P) k ≤
      13*Fintype.card I.Rows*(nnz P)+11*(Fintype.card I.Rows)^2 :=
  scalar_slots _ _ _ _ pos (columns_le_nnz P (live_support I)) bound

end Actual
end RetainedSparseCharge
#print axioms RetainedSparseCharge.physical_slots
