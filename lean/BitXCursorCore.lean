module

public import BoundedNativeWord
public import SmallFactorStreamedGuarantee

@[expose] public section

/-! A finite reader witnesses agreement of a partial cursor on all sufficiently
long words. Its leaves retain the answers, and its paths retain the exact
prefixes consumed by those answers. -/
namespace BitXCursor

open FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (Cursor leafMax)

variable {α β : Type*}

abbrev Input (α : Type*) := List Bool → Option (α × List Bool)

def Agrees (r : Reader α) (p : Input α) : Prop :=
  ∃ B : ℕ, ∀ w : List Bool, B ≤ w.length → r.read w = p w

theorem of_eq {r : Reader α} {p : Input α} (h : r.read = p) : Agrees r p :=
  ⟨0, fun w _ => congrFun h w⟩

theorem of_fits {r : Reader α} {p : Cursor α} (h : FairCursorLaw.fits r p) :
    Agrees r (fun w => some (p w)) := h

theorem done (x : α) : Agrees (.done x) (fun w => some (x,w)) := of_eq rfl

theorem bind {r : Reader α} {p : Input α} (h : Agrees r p)
    {next : α → Reader β} {q : α → Input β} (more : ∀ a, Agrees (next a) (q a)) :
    Agrees (r.bind next) (fun w => (p w).bind fun (a,tail) => q a tail) := by
  classical
  choose K eq using more
  obtain ⟨B,first⟩ := h
  refine ⟨B + r.depth + leafMax r K, fun w room => ?_⟩
  have same := first w (by omega)
  change _ = (p w).bind (fun (a,tail) => q a tail)
  rw [execute_bind, same]
  cases observed : p w with
  | none => rfl
  | some answer =>
    obtain ⟨x,rest⟩ := answer
    have cost := LiteralIntervalRetry.consumed r w rest x (same.trans observed)
    have reached := FairCursorLaw.leaf_bound r K (same.trans observed)
    exact eq x rest (by omega)

/-- A returned suffix can be removed entirely and the finite reader
    still returns the same value. -/
theorem read_prefix (r : Reader α) {w tail : List Bool} {a : α}
    (h : r.read w = some (a,tail)) :
    ∃ used, w = used ++ tail ∧ used.length ≤ r.depth ∧ r.read used = some (a,[]) := by
  induction r generalizing w with
  | done v =>
    have ⟨hv, hw⟩ := Prod.mk.inj (Option.some.inj h)
    subst v
    subst w
    exact ⟨[],rfl,by simp,rfl⟩
  | draw l u il iu =>
    cases w with
    | nil => contradiction
    | cons b w =>
      cases b with
      | false =>
        obtain ⟨used,split,le,read⟩ := il h
        exact ⟨false :: used, congrArg (List.cons false) split,
          Nat.succ_le_succ (le.trans (le_max_left _ _)), read⟩
      | true =>
        obtain ⟨used,split,le,read⟩ := iu h
        exact ⟨true :: used, congrArg (List.cons true) split,
          Nat.succ_le_succ (le.trans (le_max_right _ _)), read⟩

theorem stable {r : Reader α} {p : Input α} (h : Agrees r p) :
    ∃ B : ℕ, ∀ w : List Bool, B ≤ w.length →
      ∃ a tail used, p w = some (a,tail) ∧ w = used ++ tail ∧
        used.length ≤ B ∧ r.read used = some (a,[]) ∧
        ∀ rest : List Bool, B ≤ (used ++ rest).length → p (used ++ rest) = some (a,rest) := by
  obtain ⟨T,eq⟩ := h
  refine ⟨max T r.depth, fun w room => ?_⟩
  obtain ⟨a,tail,seen⟩ := SmallFactorStreamedGuarantee.reads r w ((le_max_right _ _).trans room)
  obtain ⟨used,split,count,stop⟩ := read_prefix r seen
  refine ⟨a,tail,used, (eq _ ((le_max_left _ _).trans room)).symm.trans seen,
    split, count.trans (le_max_right _ _), stop, fun rest enough => ?_⟩
  rw [← eq _ ((le_max_left _ _).trans enough)]
  exact BoundedNativeWord.read_append r used [] a stop rest

end BitXCursor
