module

public import BitTapeDegree
public import BitTapeMove
public import BitSparseRecovery

@[expose] public section

/-! Compare the trimmed coefficient count with m. The gate consumes
the count and restores the bound. One marker means keep going. -/
namespace BitTape.Euclid.Gate
open SparseRecoveryCodec (PolyTape degree? natDegree)
open SparseRecoveryEuclid (trim)
open BitTape.Degree (tally)
abbrev L := List Cell

inductive Stack where
  | count | limit | save | flag
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.count,.limit,.save,.flag},by intro i; cases i <;> simp⟩

inductive PC where
  | test | erase | restore | done
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.test,.erase,.restore,.done},by intro i; cases i <;> simp⟩

def bank {α : Type} (c m t b : α) : Stack → α
  | .count => c
  | .limit => m
  | .save => t
  | .flag => b

def idle : Stack → Cmd Cell := fun _ => .stay

def rule : Rule Stack Cell PC
  | .test,v =>
    match v .limit with
    | some _ => (.test,bank .pop .pop (.push .mark) .stay)
    | none =>
      match v .count with
      | none => (.restore,idle)
      | some _ => (.erase,bank .pop .stay .stay (.push .mark))
  | .erase,v =>
    match v .count with
    | none => (.restore,idle)
    | some _ => (.erase,bank .pop .stay .stay .stay)
  | .restore,v =>
    match v .save with
    | none => (.done,idle)
    | some _ => (.restore,bank .stay (.push .mark) .pop .stay)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _ => rfl
abbrev Run := Runs rule

theorem count (n m t : ℕ) :
    Run .test (bank (tally n) (tally m) (tally t) [])
      .test (bank (tally (n-m)) [] (tally (m+t)) []) m := by
  induction m generalizing n t with
  | zero => simp only [Nat.zero_add,Nat.sub_zero]; exact Runs.refl _ _
  | succ m ih =>
    have h : Run .test (bank (tally n) (tally (m+1)) (tally t) [])
        .test (bank (tally (n-1)) (tally m) (tally (t+1)) []) 1 := by
      cases n <;> exact Runs.one rfl (by intro i; cases i <;> rfl)
    have g := h.trans (ih (n-1) (t+1))
    rw [show n-1-m=n-(m+1) by omega,show m+(t+1)=m+1+t by omega,Nat.one_add] at g
    exact g

theorem erase (n : ℕ) (s b : L) :
    Run .erase (bank (tally n) [] s b) .restore (bank [] [] s b) (n+1) := by
  induction n with
  | zero => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ n ih =>
    have h : Run .erase (bank (tally (n+1)) [] s b) .erase (bank (tally n) [] s b) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact (h.trans ih).mono (by omega)

theorem signal (n : ℕ) (s : L) :
    Run .test (bank (tally n) [] s []) .restore
      (bank [] [] s (if n = 0 then [] else [.mark])) (n+1) := by
  cases n with
  | zero => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ n =>
    have h : Run .test (bank (tally (n+1)) [] s []) .erase (bank (tally n) [] s [.mark]) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact (h.trans (erase _ _ _)).mono (by omega)

theorem restore (m t : ℕ) (b : L) :
    Run .restore (bank [] (tally t) (tally m) b) .done
      (bank [] (tally (m+t)) [] b) (m+1) := by
  induction m generalizing t with
  | zero => rw [Nat.zero_add]; exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ m ih =>
    have h : Run .restore (bank [] (tally t) (tally (m+1)) b) .restore
        (bank [] (tally (t+1)) (tally m) b) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    rw [show m+1+t=m+(t+1) by omega]
    exact (h.trans (ih _)).mono (by omega)

variable {k : ℕ}
def flag (m : ℕ) (a : PolyTape k) : L := if natDegree a < m then [] else [.mark]

theorem run (m : ℕ) (pos : 0<m) (a : PolyTape k) :
    Run .test (bank (tally (trim a).length) (tally m) [] [])
      .done (bank [] (tally m) [] (flag m a)) (2*m+a.length+2) := by
  have e : (trim a).length-m=0 ↔ natDegree a < m := by
    cases h : degree? a with
    | none => simp [trim,natDegree,h,pos]
    | some d =>
      rw [Degree.length_trim h,natDegree,h,Option.getD_some]
      omega
  have h := ((count (trim a).length m 0).trans (signal _ _)).trans
    (restore m 0 (if (trim a).length-m=0 then [] else [.mark]))
  simp only [e,Nat.add_zero] at h
  exact h.mono (by have := BitSparseRecovery.trim_le a; omega)

end BitTape.Euclid.Gate
#print axioms BitTape.Euclid.Gate.run
