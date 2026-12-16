module

public import BitYPreLogic
public import BitYPreRange

@[expose] public section

/-! Count the emitted proper-divisor decision and its materialized
ascending search. All candidates, including 0 and 1, are charged. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost
open GuardedCantorArithmetic (proper)

local instance (a d : ℕ) : Decidable (proper a d) :=
  inferInstanceAs (Decidable (1<d ∧ d<a ∧ d∣a))

def decisionResult (p : T) : T := .app (.app (.lam (.lam (.fst .outer))) p) (.literal .nil)

theorem decision_result {p ρ v : T} {c : ℕ} (r : Within p ρ v c) :
    Within (decisionResult p) ρ v (c+9) :=
  (Within.app (Within.app Within.lam r Within.lam) Within.literal Within.outer.left).mono (by omega)

noncomputable def properCode : T := .lam (.lam (decisionResult
  (.app (.app YPrograms.code.Bool.and (.app (.app leCode (.app succCode (.literal (num 1)))) (index 0)))
    (.app (.app YPrograms.code.Bool.and (.app (.app leCode (.app succCode (index 0))) (index 1)))
      (.app (.app eqCode (.app (.app modCode (index 1)) (index 0))) (.literal (num 0)))))))

def divTestCost (b : ℕ) : ℕ := b*(159*b+192)+150*b+400

theorem proper_counted {A D ρ : T} {a d b i j : ℕ} (ha : Within A ρ (num a) i) (hd : Within D ρ (num d) j)
    (aRoom : a.size ≤ b) (dRoom : d.size ≤ b) :
    Within (.app (.app YPrograms.code.SmallFactorPreparation.properDec A) D) ρ
      (.bit (decide (proper a d))) (i+j+divTestCost b) := by
  let body := match properCode with | .lam (.lam body) => body | _ => .nil
  let inner := T.pair (num d) (.pair body (.pair (num a) (.pair (.lam body) ρ)))
  have x : Within (index 0) inner (num d) 2 := indexed 0 rfl
  have y : Within (index 1) inner (num a) 4 := indexed 1 rfl
  have two : Within (.app succCode (.literal (num 1))) inner (num 2) 22 := succ_apply Within.literal
  have left := le_apply two x
  have right := le_apply (succ_apply x) y
  have residue := eq_apply (mod_apply y x) (Within.literal (y := num 0))
  have residue' : Within (.app (.app eqCode (.app (.app modCode (index 1)) (index 0)))
      (.literal (num 0))) inner (.bit (decide (a%d=0))) (b*(159*b+192)+138) := by
    have h := BitYArithmetic.divCost_le aRoom dRoom
    exact residue.mono (by simp only [Nat.size_zero,min_zero] at *; omega)
  have first : Within (.app (.app leCode (.app succCode (.literal (num 1)))) (index 0))
      inner (.bit (decide (2≤d))) (38*b+61) := left.mono (by have := min_le_right (2:ℕ).size d.size; omega)
  have second : Within (.app (.app leCode (.app succCode (index 0))) (index 1))
      inner (.bit (decide (d+1≤a))) (53*b+49) := right.mono (by have := min_le_right (d+1).size a.size; omega)
  have boolean : (decide (2≤d) && (decide (d+1≤a) && decide (a%d=0))) = decide (proper a d) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,Bool.and_eq_true]
    simp only [decide_eq_true_eq,proper,Nat.dvd_iff_mod_eq_zero]
    omega
  have all := decision_result (and_apply first (and_apply second residue'))
  rw [boolean] at all
  have final : Within body inner (.bit (decide (proper a d))) (divTestCost b-5) :=
    all.mono (by unfold divTestCost; omega)
  change Within (.app (.app (.lam (.lam body)) A) D) ρ _ _
  exact (Within.app (Within.app Within.lam ha Within.lam) hd final).mono (by unfold divTestCost; omega)

def selectedDivisor (a d : ℕ) : Option T :=
  if proper a d then some (num d) else none

def divisorFound : T := .app (.lam (.mk .arg (.literal .nil))) (decisionResult (index 1))

noncomputable def divisorTestBody : T := .app (.app (.app dchooseCode
  (.app (.app YPrograms.code.SmallFactorPreparation.properDec (index 2)) (index 0)))
  (.lam divisorFound)) (.lam (.literal .nil))

theorem divisor_test (a d b : ℕ) (z root cap : T) (aRoom : a.size ≤ b) (dRoom : d.size ≤ b) :
    Call (.pair divisorTestBody (.pair z (.pair root (.pair (num a) cap)))) (num d)
      (optionTree (selectedDivisor a d)) (divTestCost b+50) := by
  apply Call.body
  let outer := T.pair z (.pair root (.pair (num a) cap))
  let env := T.pair (num d) (.pair divisorTestBody outer)
  have hx : Within (index 2) env (num a) 6 := indexed 2 rfl
  have hy : Within (index 0) env (num d) 2 := indexed 0 rfl
  have test := proper_counted hx hy aRoom dRoom
  by_cases found : proper a d
  · rw [decide_eq_true found] at test
    have picked : Call (.pair divisorFound env) .nil (.pair (num d) .nil) 19 := by
      apply Call.body
      let inner := T.pair .nil (.pair divisorFound env)
      have previous : Within (index 1) inner (num d) 4 := indexed 1 rfl
      exact Within.app Within.lam (decision_result previous) (Within.mk Within.arg Within.literal)
    have out := choose_apply test (Within.lam (p := .literal .nil)) Within.lam (b := true) picked
    rw [selectedDivisor,ite_eq_left found]
    exact out.mono (by omega)
  · rw [decide_eq_false found] at test
    have picked : Call (.pair (.literal .nil) env) .nil .nil 1 := Call.body Within.literal
    have out := choose_apply test Within.lam (Within.lam (p := divisorFound)) (b := false) picked
    rw [selectedDivisor,ite_eq_right found]
    exact out.mono (by omega)

def trialLimit : T :=
  let next := T.app (.app addCode (index 0)) (.literal (num 1))
  .branch (.app (.app leCode (index 1)) next) next (index 1)

noncomputable def trialBody : T := .app (.app (.lam (.lam findSomeBody)) (.lam divisorTestBody)) (.app rangeCode trialLimit)

def trialDivisorCost (a z : ℕ) : ℕ :=
  rangeCost (min a (z+1)) + min a (z+1)*(divTestCost a.size+82)+280*(a.size+z.size+1)

private theorem divisor_search_repr (a : ℕ) (xs : List ℕ) :
    (xs.findSome? (fun d => if h : proper a d then some (⟨d,h⟩ : SmallFactorBranch.Divisor a) else none)).map
      (fun d => num d.val) = xs.findSome? (selectedDivisor a) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    rw [List.findSome?,List.findSome?,selectedDivisor]
    by_cases test : proper a d
    · simp only [dite_eq_left test,ite_eq_left test,Option.map_some]
    · simpa only [dite_eq_right test,ite_eq_right test] using ih

theorem trial_divisor_counted {A Z ρ : T} {a z i j : ℕ} (ha : Within A ρ (num a) i) (hz : Within Z ρ (num z) j) :
    Within (.app (.app YPrograms.code.SmallFactorPreparation.trialDivisor A) Z) ρ
      (optionTree ((SmallFactorPreparation.trialDivisor a z).map (fun d => num d.val))) (i+j+trialDivisorCost a z) := by
  let env := T.pair (num z) (.pair trialBody (.pair (num a) (.pair (.lam trialBody) ρ)))
  have x : Within (index 1) env (num a) 4 := indexed 1 rfl
  have y : Within (index 0) env (num z) 2 := indexed 0 rfl
  have next : Within (.app (.app addCode (index 0)) (.literal (num 1))) env (num (z+1)) (15*z.size+91) :=
    (add_apply y (Within.literal (y := num 1))).mono (by rw [Nat.size_one]; omega)
  have order := le_apply x next
  have chosen := bool_branch order next x
  have lim : Within trialLimit env (num (min a (z+1))) (30*z.size+38*a.size+225) := by
    have h : min a.size (z+1).size ≤ a.size := min_le_left _ _
    by_cases fits : a ≤ z+1
    · rw [min_eq_left fits]
      simp only [decide_eq_true fits,ite_true] at chosen
      exact chosen.mono (by omega)
    · rw [min_eq_right (by omega : z+1≤a)]
      simp only [decide_eq_false fits,Bool.false_eq_true,ite_false] at chosen
      exact chosen.mono (by omega)
  let test := T.pair divisorTestBody env
  have checks (d : ℕ) (mem : d ∈ List.range (min a (z+1))) :
      Call test (num d) (optionTree (selectedDivisor a d)) (divTestCost a.size+50) := by
    have le : d ≤ a := (List.mem_range.mp mem).le.trans (min_le_left _ _)
    exact divisor_test a d a.size (num z) trialBody (.pair (.lam trialBody) ρ) le_rfl (Nat.size_le_size le)
  have work := findSome_counted (ρ := env) (f := test) (F := .lam divisorTestBody)
    (selectedDivisor a) (List.range (min a (z+1))) Within.lam (range_counted lim) checks
  rw [← divisor_search_repr a _] at work
  have result : Within trialBody env (optionTree ((SmallFactorPreparation.trialDivisor a z).map (fun d => num d.val)))
      (trialDivisorCost a z-5) := by
    apply work.mono
    simp only [trialDivisorCost,List.length_range,show divTestCost a.size+50+32 = divTestCost a.size+82 by omega]
    omega
  change Within (.app (.app (.lam (.lam trialBody)) A) Z) ρ _ _
  exact (Within.app (Within.app Within.lam ha Within.lam) hz result).mono (by unfold trialDivisorCost; omega)

end BitYPre
