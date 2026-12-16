module

public import BitFlagHeight
public import BitFlagSummary

@[expose] public section

/-! Astra 6.2. Bound the words used for integer sign evaluation. -/
namespace BitFlagSignCost
open MainInternalRequestLoop (Word Atom)
open PrivateWordProduct (Records)
set_option autoImplicit false

def coord (w : Word) := w.foldr (fun a n=>max (max a.point.1 a.point.2) n) 1
def maxCoord (xs : Records) := xs.foldr (fun w n=>max (coord w.2) n) 1
def scans (xs : Records) := (xs.map (fun w=>w.2.length+1)).sum

theorem word_width (w : Word) (a : Atom) (inside : a∈w) : max a.point.1 a.point.2≤coord w := by
  induction w with
  | nil => simp at inside
  | cons b tl ih =>
    rcases List.mem_cons.mp inside with eq|mem
    · subst b; exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

theorem record_width (xs : Records) (w : (ℕ×ℕ)×Word) (inside : w∈xs) : coord w.2≤maxCoord xs := by
  induction xs with
  | nil => simp at inside
  | cons v tl ih =>
    rcases List.mem_cons.mp inside with eq|mem
    · subst v; exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

def tariff {d : ℕ} (F : FieldIncidences.Form d) (A occ : ℕ) (rs : Records) :=
  let width := BitFlagHeight.width d (BitFlagHeight.coefficient F) (maxCoord rs)
  BitFlagAtom.wordBill A (width+occ.size+(scans rs).size+3)

def sign {d : ℕ} (F : FieldIncidences.Form d) (A occ : ℕ) (rs : Records) :=
  let r := BitFlagSummary.sign F A rs
  (r.value,(r.work+8*(d+scans rs+1))*tariff F A occ rs)

theorem value {N k : ℕ} (F : NativeMixedLedger.Family N k) (j : NativeMixedLedger.FieldSlot k) (A occ : ℕ) (rs : Records) :
    (sign (F.proposal j).form A occ rs).1=LiteralPublicFlags.signCount F j rs := BitFlagSummary.sign_value F j A rs

theorem partial_bound {d : ℕ} (F : FieldIncidences.Form d) (xs : Records) (w : (ℕ×ℕ)×Word) (ws : w∈xs)
    (a : Atom) (wa : a∈w.2) (is : List (Fin (d+1))) (len : is.length≤d+1) :
    ((is.map (BitFlagEvaluation.term F a.point)).sum).natAbs.size≤
      BitFlagHeight.width d (BitFlagHeight.coefficient F) (maxCoord xs) := by
  have pair := (word_width _ _ wa).trans (record_width _ _ ws)
  exact BitFlagHeight.partial_width F a.point _ _ (BitFlagHeight.co_max F)
    ((le_max_left _ _).trans pair) ((le_max_right _ _).trans pair) is len

end BitFlagSignCost
set_option linter.hashCommand false in
#print axioms BitFlagSignCost.partial_bound
