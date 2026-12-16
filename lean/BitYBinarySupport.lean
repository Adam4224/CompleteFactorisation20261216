module

public import BitYBinaryProgram
public import BitXCodeFinsetRange
public import BitXStruct

@[expose] public section

/-! Scan a binary word once, appending one index to the support for
each nonzero bit. Coefficient queries keep the original word. -/
namespace BitYBinaryPoly
open BitXCode BitYCost BitYSparseCode BitYBinary
open SparseBitPolynomial (Word)
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000

def nz : Word → ℕ → List ℕ
  | [],_ => []
  | b::xs,i => if b=0 then nz xs (i+1) else i :: nz xs (i+1)

theorem ge {w : Word} {i j : ℕ} (h : j ∈ nz w i) : i ≤ j := by
  induction w generalizing i with
  | nil => simp [nz] at h
  | cons b xs ih =>
    rw [nz] at h
    split at h
    · exact Nat.le_of_lt (ih h)
    · rcases List.mem_cons.mp h with e | h
      · omega
      · exact Nat.le_of_lt (ih h)

theorem distinct (w : Word) (i : ℕ) : (nz w i).Nodup := by
  induction w generalizing i with
  | nil => simp [nz]
  | cons b xs ih =>
    rw [nz]
    split
    · exact ih _
    · exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl i (ge h),ih _⟩

theorem membership (w : Word) (i j : ℕ) :
    i+j ∈ nz w i ↔ j < w.length ∧ w.getD j 0 ≠ 0 := by
  induction w generalizing i j with
  | nil => simp [nz]
  | cons b xs ih =>
    cases j with
    | zero =>
      have absent : i ∉ nz xs (i+1) := fun e => Nat.lt_irrefl i (ge e)
      by_cases h : b = 0 <;> simp [nz,h,absent,List.getD]
    | succ j =>
      have step : i+j.succ = (i+1)+j := by omega
      have ne : (i+1)+j ≠ i := by omega
      rw [nz,step]
      split <;> simp [ne,ih,List.getD]

theorem support (w : Word) :
    RFinset RN ((Finset.range w.length).filter (fun i => w.getD i 0 ≠ 0)) (nums (nz w 0)) := by
  let s : Finset ℕ := ⟨nz w 0,distinct w 0⟩
  have e : (Finset.range w.length).filter (fun i => w.getD i 0 ≠ 0) = s := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    change _ ↔ j ∈ nz w 0
    simpa only [zero_add] using (membership w 0 j).symm
  rw [e]
  exact ⟨nz w 0,rfl,nums_realized _⟩

def rest : T := .app .self (.mk (.snd (.fst .arg)) (inc (.snd .arg)))
def scan : T := .branch (.fst .arg) (.literal .nil)
  (.branch (.fst (.fst .arg)) rest (.mk (.snd .arg) rest))

theorem scan_count (w : Word) (i B : ℕ) (len : i+w.length ≤ B) (ρ : T) :
    Within scan (push (.pair (enc w) (num i)) scan ρ) (nums (nz w i))
      (w.length*(tick B+40)+6) := by
  induction w generalizing i with
  | nil => exact (Within.no Within.arg.left .literal).mono (by simp)
  | cons b xs ih =>
    rw [List.length_cons] at len ⊢
    have a : Within .arg (push (.pair (enc (b::xs)) (num i)) scan ρ)
        (.pair (.pair (residue 2 b) (enc xs)) (num i)) 2 := .arg
    have t := Within.app .self (a.left.right.mk (inc_eval a.right (B:=B) (by omega)))
      (ih (i+1) (by omega))
    rw [Nat.succ_mul,nz]
    rcases bits_cases b with rfl|rfl
    · rw [ite_eq_left rfl]
      exact (a.left.yes (Within.no a.left.left t)).mono (by omega)
    · rw [ite_eq_right one_ne_zero]
      exact (a.left.yes (Within.positive a.left.left (show 0<1 by decide) (a.right.mk t))).mono (by omega)

end BitYBinaryPoly
set_option linter.hashCommand false in
#print axioms BitYBinaryPoly.scan_count
