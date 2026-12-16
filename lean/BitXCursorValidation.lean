module

public import BitXLinked
public import BitXCodeNatDiv

@[expose] public section

/-! Validate a returned divisor in the deterministic interpreter before
the wrapper emits it. Comparisons and division are ordinary tree code. -/
namespace BitXCursor

open BitXCode

def validateBody : T :=
  let boxed := T.fst .arg
  let d := T.fst boxed
  let N := T.fst .outer
  let reject := T.literal (.pair .nil .nil)
  .branch .arg (.literal .nil)
    (.branch boxed reject
      (.branch (.app (.app ltCode (.literal (num 1))) d) reject
        (.branch (.app (.app ltCode d) N) reject
          (.branch (.app (.app modCode N) d) .arg reject))))

theorem validated_result (N k : ℕ) (w : List Bool) (answer : Option (Option ℕ))
    (safe : ∀ d, answer = some (some d) → 1 < d ∧ d < N ∧ d ∣ N) :
    Eval validateBody
      (.pair (BitXLinked.outputCode answer) (.pair validateBody (BitXLinked.inputCode N k w)))
      (BitXLinked.outputCode answer) := by
  rcases answer with _ | (_ | d)
  · exact .no .arg .literal
  · exact .yes .arg (.no (Eval.left .arg) .literal)
  · obtain ⟨unit,below,dvd⟩ := safe d rfl
    let ρ := T.pair (BitXLinked.outputCode (some (some d)))
      (.pair validateBody (BitXLinked.inputCode N k w))
    have ed : Eval (.fst (.fst .arg)) ρ (num d) := Eval.left (Eval.left .arg)
    have eN : Eval (.fst .outer) ρ (num N) := Eval.left .outer
    have one : Eval (.literal (num 1)) ρ (num 1) := .literal
    have big : Eval (.app (.app ltCode (.literal (num 1))) (.fst (.fst .arg))) ρ (T.bit true) := by
      simpa only [decide_eq_true unit] using lt_eval one ed
    have small : Eval (.app (.app ltCode (.fst (.fst .arg))) (.fst .outer)) ρ (T.bit true) := by
      simpa only [decide_eq_true below] using lt_eval ed eN
    have divisible : Eval (.app (.app modCode (.fst .outer)) (.fst (.fst .arg))) ρ .nil := by
      simpa only [Nat.dvd_iff_mod_eq_zero.mp dvd,num_zero] using mod_eval eN ed
    exact .yes .arg (.yes (Eval.left .arg) (.yes big (.yes small (.no divisible .arg))))

def validatedCode (c : T) : T := .app (.lam validateBody) (BitXLinked.wrap c)

theorem validated_runs {c : T} (proof : ∀ ρ, Realizes BitXLinked.TestRel inspectNat c ρ)
    (N k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (bs : List Bool) :
    Eval (validatedCode c) (BitXLinked.inputCode N k bs) (BitXLinked.outputCode (inspectNat k N rh grh bs)) :=
  .app .lam (BitXLinked.runs proof N k rh grh bs)
    (validated_result N k bs _ (fun _ => BitXLinked.proper))

end BitXCursor

set_option linter.hashCommand false in
#print axioms BitXCursor.validated_runs
