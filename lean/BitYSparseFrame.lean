module

public import BitYSparsePoint

@[expose] public section

/-! Each frame returns at most one committed trial. Earlier unsuccessful
point evaluations never appear in the word. The geometric factor below
counts only the accepted child words and the head atom. -/
namespace BitYSparse
open SmallFactorStreamedTrials (Input ret thenRead transform)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open FifthRecursiveSourceTransaction (Result)
open FifthIncoming (fieldPrimes offsets)
open PhysicalStripRank (decode fullCount stripFits pointMem)
open BitPrivateFrameInput (drive)
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {N : ℕ}

def Width (M V Q r b : ℕ) : Prop :=
  Q∈fieldPrimes M ∧ r∈offsets M ∧ 16≤M*V ∧ V.size≤b

theorem Width.coordinates {q M V Q r b rank : ℕ} (h : Width M V Q r b) (s : ZMod q)
    (qp : 0<q) {v : ℕ×ℕ} (found : decode q M V Q r s.val rank=some v) :
    v.1.size≤b ∧ v.2.size≤b := by
  obtain ⟨prime,off,big,size⟩ := h
  unfold decode at found
  split at found
  · rename_i fit
    rw [fullCount s qp prime off (stripFits big)] at fit
    cases Option.some.inj found
    have mem := pointMem s qp prime off (stripFits big) fit
    obtain ⟨x,y⟩ := Finset.mem_product.mp (Finset.mem_filter.mp mem).1
    have hy := (Finset.mem_Ioc.mp y).2
    exact ⟨(Nat.size_le_size (Finset.mem_range.mp x).le).trans size,
      (Nat.size_le_size (hy.trans (by omega : 3*V/4≤V))).trans size⟩
  · contradiction

theorem drive_bound (once : Input (Result N Unit)) (raw alg cand w : ℕ)
    (ok : Yields once (fun z=>Short w z.outcome)) :
    Yields (drive once raw alg cand) (fun z=>Short w z.2) := by
  induction raw generalizing alg cand with
  | zero => rw [drive]; exact Yields.pure trivial
  | succ raw ih =>
    cases alg with
    | zero => rw [drive]; exact Yields.pure trivial
    | succ alg =>
      cases cand with
      | zero => rw [drive]; exact Yields.pure trivial
      | succ cand =>
        rw [drive]
        refine Yields.bind ok ?_
        intro z hz
        dsimp only
        split
        · exact Yields.map (ih _ _) (fun _ h=>h)
        · exact Yields.pure hz

theorem aux_drive_eq (once : Input (Result N Unit)) (raw alg cand : ℕ) :
    BitAuxiliarySourceCursor.drive once raw alg cand=drive once raw alg cand := by
  induction raw generalizing alg cand with
  | zero => rfl
  | succ raw ih =>
    cases alg with
    | zero => rfl
    | succ alg =>
      cases cand with
      | zero => rfl
      | succ cand =>
        simp only [BitAuxiliarySourceCursor.drive,drive,BitPrivateFrameInput.charge_eq,
          BitAuxiliarySourceCursor.numericCharge_value,ih]

def stepWord (N b w : ℕ) := atomBits b+((N.size+1)*w+1)+1
def budget (N b h : ℕ) := (N.size+2)^h*(atomBits b+b+10)

theorem budget_step (N b h : ℕ) :
    stepWord N b (budget N b h)+b+5 ≤ budget N b (h+1) := by
  have room : atomBits b+b+10≤budget N b h := Nat.le_mul_of_pos_left _ (by positivity)
  have eq : budget N b (h+1)=(N.size+1)*budget N b h+budget N b h := by
    unfold budget
    rw [pow_succ]
    ring
  rw [eq]
  unfold stepWord
  omega

theorem budget_mono (N b : ℕ) {h j : ℕ} (le : h≤j) :
    budget N b h ≤ budget N b j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) le)

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.drive_bound
set_option linter.hashCommand false in
#print axioms BitYSparse.Width.coordinates
