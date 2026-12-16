module

public import BitYSparseReports

@[expose] public section

/-! A completed field call contributes one word. Its accepted child
list adds at most one such word per position. Stopping early creates
no further append or scan in any committed row. -/
namespace BitYSparse
open SmallFactorStreamedTrials (Input ret thenRead transform)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open BitPrivateChildrenInput (children descend)
open BitAuxiliaryPaidDrive (Pay cursor)
open BitFlagScan (atom walk)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

variable {N : ℕ}

def Holds {α : Type} (P : α→Prop) : Outcome N α → Prop
  | .row x => P x
  | _ => True

def Short (b : ℕ) (z : Outcome N Word) := Holds (fun w=>wordBits w≤b) z
def Committed (b : ℕ) (z : Outcome N (List Word)) := Holds (fun ws=>wordBits ws.flatten≤b) z

theorem Short.mono {b c : ℕ} {z : Outcome N Word} (h : Short b z) (le : b≤c) :
    Short c z := by
  cases z with
  | failed | factor => trivial
  | row w => exact le_trans h le

theorem word_append (x y : Word) : wordBits (x++y) ≤ wordBits x + wordBits y := by
  induction x with
  | nil => exact Nat.le_add_left _ _
  | cons a xs ih =>
    rw [List.cons_append]
    change (atom a).bits+wordBits (xs++y)+1 ≤ (atom a).bits+wordBits xs+1+wordBits y
    omega

theorem children_bound (child : ℕ→Input (Outcome N Word)) (fuel : ℕ) (qs : List ℕ) (b : ℕ)
    (ok : ∀ q,Yields (child q) (Short b)) :
    Yields (children child fuel qs) (Committed (fuel*b+1)) := by
  induction fuel generalizing qs with
  | zero =>
    cases qs with
    | nil => rw [children]; exact Yields.pure (show 1≤0*b+1 by omega)
    | cons => rw [children]; exact Yields.pure trivial
  | succ n ih =>
    cases qs with
    | nil => rw [children]; exact Yields.pure (show 1≤(n+1)*b+1 by omega)
    | cons q qs =>
      rw [children]
      refine Yields.bind (ok q) ?_
      intro out first
      cases out with
      | failed | factor => exact Yields.pure trivial
      | row w =>
        refine Yields.map (ih qs) ?_
        intro z rest
        cases z with
        | failed | factor => trivial
        | row ws =>
          change wordBits w≤b at first
          change wordBits ws.flatten≤n*b+1 at rest
          change wordBits (w::ws).flatten≤(n+1)*b+1
          rw [List.flatten_cons,Nat.succ_mul]
          exact (word_append w ws.flatten).trans (by omega)

theorem children_same (child : ℕ→Input (Outcome N Word)) (fuel : ℕ) (qs : List ℕ) :
    BitAuxiliaryTrialCursor.children child fuel qs = children child fuel qs := by
  induction fuel generalizing qs with
  | zero => cases qs <;> rfl
  | succ n ih =>
    cases qs with
    | nil => rfl
    | cons p ps =>
      simp only [BitAuxiliaryTrialCursor.children,children,ih]
      apply congrArg (thenRead (child p))
      funext out
      cases out <;> rfl

theorem private_children (base fuel : ℕ) (bad : ℤ) (child : ∀ q : ℕ,ZMod q→Input (Outcome N Word))
    (v : ℕ×ℕ) (alg : FifthPrintedGateWiring.Report) (b : ℕ)
    (ok : ∀ q t,Yields (child q t) (Short b)) :
    Yields (descend base fuel bad child v alg) (Committed (fuel*b+1)) :=
  children_bound _ _ _ _ (fun q=>ok q _)

theorem auxiliary_children (base fuel : ℕ) (bad : ℤ) (child : ∀ q : ℕ,ZMod q→Pay (Outcome N Word))
    (v : ℕ×ℕ) (alg : FifthPrintedGateWiring.Report) (b : ℕ)
    (ok : ∀ q t,Yields (cursor (child q t)) (Short b)) :
    Yields (cursor (BitAuxiliaryPaidReport.descend base fuel bad child v alg)) (Committed (fuel*b+1)) := by
  rw [BitAuxiliaryPaidReport.descend_value,children_same]
  exact children_bound _ _ _ _ (fun q=>ok q _)

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.private_children
set_option linter.hashCommand false in
#print axioms BitYSparse.auxiliary_children
