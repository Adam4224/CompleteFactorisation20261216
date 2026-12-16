module

public import BitYSparseLoad
public import BitYSparseSeed

@[expose] public section

/-! The input mark is tested before any seed or array materialization.
Both orientations fit under the total mounted incidence count. -/
namespace BitYSparseCore
open BitXCode BitYCost BitYSparseCode
open BitSparseCorePrice (Packed Vector)
open BitSparseLiveReserve (Mounted)
open BitSparsePackedPacket (Packet Buffer load loadCost)
open BitSparsePaidMounted (core coreBudget)
open SparseSolverField (width)
open SparseSequentialProducts (edges)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {m c n w i j k : ℕ} {x y z p q r ρ : T}
variable {M : Mounted m c} {a : Packet m c (width m)}
open BitSparseSeedClock (seed)
open BitSparsePaidTrial (trial)
open BitSparsePaidRecover (Good)
open SparseBitPolynomial (Word)

theorem marked_seed (mp : 0<m) {f : Word} (eq : (seed m).1=some f) :
    Good (width m) f := by
  let wp := SparseSolverField.width_pos mp
  let s := SparseFieldSeedSearch.picked (width m) wp
  exact ⟨s,Option.some.inj ((eq.symm.trans (BitSparseSeedClock.seed_value m)).trans
    (SparseBitSeed.exact_word _ _))⟩

theorem core_stop (M : Mounted m c) (a : Packet m c (width m)) (outside : ¬a.mark<m) :
    (core M a).value=none ∧ (core M a).work=2 := by
  unfold core
  split
  · contradiction
  · exact ⟨rfl,rfl⟩

theorem core_none (M : Mounted m c) (a : Packet m c (width m)) (inside : a.mark<m)
    (eq : (seed m).1=none) :
    (core M a).value=none ∧ (core M a).work=(seed m).2+4 := by
  unfold core
  split
  · dsimp only
    split
    · exact ⟨rfl,rfl⟩
    · rename_i e
      rw [eq] at e
      contradiction
  · contradiction

theorem core_live (M : Mounted m c) (a : Packet m c (width m)) (inside : a.mark<m)
    {f : Word} (eq : (seed m).1=some f) :
    let pos := Nat.zero_lt_of_lt inside
    let d := load a.left
    let e := load a.right
    let v := load a.vector
    let u := load a.test
    let r := trial f (marked_seed pos eq) (SparseSolverField.width_pos pos)
      M.forward M.backward ⟨a.mark,inside⟩ d.value e.value v.value u.value
    (core M a).value=r.value ∧
    (core M a).work=(seed m).2+d.work+e.work+v.work+u.work+r.work+10 := by
  unfold core
  split
  · dsimp only
    split
    · rename_i e
      rw [eq] at e
      contradiction
    · rename_i e
      rw [eq] at e
      cases e
      exact ⟨rfl,rfl⟩
  · contradiction

attribute [local gcongr] Nat.size_le_size

theorem trial_mono {S L V : ℕ} (h : S≤V) (g : L≤V) :
    trialCost m c w S L≤trialCost m c w V V := by
  have b : trialClock m c w S L≤trialClock m c w V V := by
    unfold trialClock BitSparsePaidTrial.budget BitSparsePaidKrylov.step BitSparsePaidCheck.Budget
    gcongr
  have check : BitSparsePaidCheck.Budget m c L w ≤ BitSparsePaidCheck.Budget m c V w := by
    unfold BitSparsePaidCheck.Budget
    gcongr
  dsimp only [trialCost,observeCost,advCost,afterCost,lastCost,
    replayCost,replayBase,checkCost,seekCost,finishCost,binaryCost,binaryStep,unitTime,
    matrixCost,matrixBound,rowCost,tabCost,collectStep,advBound,tick]
  gcongr

end BitYSparseCore
set_option linter.hashCommand false in
#print axioms BitYSparseCore.core_live
