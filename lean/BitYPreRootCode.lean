module

public import BitYPreLogic

@[expose] public section

/-! The emitted root bisection. Separate the selection of the zero or
successor closure from the arithmetic in its successor branch. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost

def rootStepBody : T :=
  .app (.lam (.app (.app (.lam (.app .arg (.literal .nil))) (index 1))
    (.branch (.app (.app leCode (.app (.app powCode (index 0)) (index 7))) (index 8)) (index 2) (index 0))))
    (.app (.app addCode (index 1)) (.app (.app powCode (.literal (num 2))) (index 2)))

def rootCaseBody : T :=
  .app (.app (.app BitYChoices.natCases (index 3)) (.app (index 1) (index 2)))
    (.lam (.app (.app (index 1) (index 0)) (index 3)))

def rootSelected : T :=
  .app (.app (.app (.app (.lam (.lam (.lam (.lam rootCaseBody)))) (index 2)) (index 0))
    (.lam (.lam (index 1)))) (.lam (.lam (.lam rootStepBody)))

def rootBody : T := .app rootSelected (index 1)

def rootCap (a k : ℕ) (ρ : T) : T :=
  fp (num k) (.lam (.lam (.lam rootBody))) (fp (num a) (.lam (.lam (.lam (.lam rootBody)))) ρ)

def rootHandler (a k : ℕ) (ρ : T) : T := .pair (.lam (.lam rootBody)) (rootCap a k ρ)

def rootFrame (a k n : ℕ) (ρ t : T) : T :=
  fp t (.lam rootBody) (fp (num n) (.lam (.lam rootBody)) (rootCap a k ρ))

theorem root_handler {a k : ℕ} {x y ρ : T} {i j : ℕ}
    (arg : Within x ρ (num a) i) (exp : Within y ρ (num k) j) :
    Within (.app (.app YPrograms.code.SmallFactorPreparation.rootSearch._f x) y) ρ
      (rootHandler a k ρ) (i+j+5) := by
  change Within (.app (.app (.lam (.lam (.lam (.lam (.lam rootBody))))) x) y) ρ _ _
  exact (Within.app (Within.app Within.lam arg Within.lam) exp Within.lam).mono (by omega)

theorem root_handler_first (a k n : ℕ) (ρ : T) :
    Call (rootHandler a k ρ) (num n) (.pair (.lam rootBody) (fp (num n) (.lam (.lam rootBody)) (rootCap a k ρ))) 1 :=
  Call.body Within.lam

theorem root_handler_second (a k n : ℕ) (ρ t : T) :
    Call (.pair (.lam rootBody) (fp (num n) (.lam (.lam rootBody)) (rootCap a k ρ))) t
      (.pair rootBody (rootFrame a k n ρ t)) 1 := Call.body Within.lam

theorem root_request {a k n : ℕ} {ρ cap env p : T} {j : ℕ}
    (word : Within p env (BitYDelayed.delay BitYDelayed.smaller (num n) (rootHandler a k ρ) cap) j)
    {t : T} {cost : ℕ} (prep : BitYDelayCost.Prepare BitYDelayed.smaller (num n) (rootHandler a k ρ) cap t cost) :
    Within (.app (.lam (.app .arg (.literal .nil))) p) env (.pair rootBody (rootFrame a k n ρ t))
      (j+cost+23) := by
  exact (BitYDelayCost.request word prep (root_handler_first a k n ρ) (root_handler_second a k n ρ t)).mono (by omega)

private def baseBranch (ρ : T) : T := .pair (.lam (index 1)) ρ
private def succBranch (ρ : T) : T := .pair (.lam (.lam rootStepBody)) ρ

private def caseFrame (n lo : ℕ) (ρ : T) : T :=
  fp (succBranch ρ) rootCaseBody
    (fp (baseBranch ρ) (.lam rootCaseBody)
      (fp (num lo) (.lam (.lam rootCaseBody)) (fp (num n) (.lam (.lam (.lam rootCaseBody))) ρ)))

private def selectedBase (lo : ℕ) (ρ : T) : T := .pair (index 1) (fp (num lo) (.lam (index 1)) ρ)

def rootSuccessor (n lo : ℕ) (oldEnv : T) : T :=
  .pair rootStepBody (fp (num lo) (.lam rootStepBody) (fp (num n) (.lam (.lam rootStepBody)) oldEnv))

private theorem select_zero (lo : ℕ) (ρ : T) :
    Within rootCaseBody (caseFrame 0 lo ρ) (selectedBase lo ρ) 38 := by
  have test : Within (index 3) (caseFrame 0 lo ρ) (num 0) 8 := indexed 3 rfl
  have base : Within (.app (index 1) (index 2)) (caseFrame 0 lo ρ) (selectedBase lo ρ) 12 :=
    Within.app (indexed 1 (show _ = baseBranch ρ from rfl)) (indexed 2 (show _ = num lo from rfl)) Within.lam
  exact nat_case_zero test base Within.lam

private theorem select_succ (n lo : ℕ) (ρ : T) :
    Within rootCaseBody (caseFrame (n+1) lo ρ) (rootSuccessor n lo ρ) (15*(n+1).size+67) := by
  let env := caseFrame (n+1) lo ρ
  let b := T.app (.app (index 1) (index 0)) (index 3)
  have test : Within (index 3) env (num (n+1)) 8 := indexed 3 rfl
  have base : Within (.app (index 1) (index 2)) env (selectedBase lo ρ) 12 :=
    Within.app (indexed 1 (show _ = baseBranch ρ from rfl)) (indexed 2 (show _ = num lo from rfl)) Within.lam
  have handler : Call (.pair b env) (num n) (rootSuccessor n lo ρ) 18 := by
    apply Call.body
    let inner := fp (num n) b env
    have f : Within (index 1) inner (succBranch ρ) 4 := indexed 1 rfl
    have prev : Within (index 0) inner (num n) 2 := indexed 0 rfl
    have initial : Within (index 3) inner (num lo) 8 := indexed 3 rfl
    exact Within.app (Within.app f prev Within.lam) initial Within.lam
  exact (nat_case_succ test base Within.lam handler).mono (by omega)

private theorem select_path {ρ out : T} {n lo c : ℕ}
    (digit : Within (index 2) ρ (num n) 6) (initial : Within (index 0) ρ (num lo) 2)
    (take : Within rootCaseBody (caseFrame n lo ρ) out c) :
    Within rootSelected ρ out (c+18) := by
  unfold rootSelected
  exact (Within.app (Within.app (Within.app (Within.app Within.lam digit Within.lam) initial Within.lam)
    Within.lam Within.lam) Within.lam take).mono (by omega)

theorem root_zero (a k lo : ℕ) (ρ t : T) :
    Call (.pair rootBody (rootFrame a k 0 ρ t)) (num lo) (num lo) 65 := by
  apply Call.body
  let env := fp (num lo) rootBody (rootFrame a k 0 ρ t)
  have select := select_path (ρ := env) (indexed 2 (show _ = num 0 from rfl))
    (indexed 0 (show _ = num lo from rfl)) (select_zero lo env)
  have finish : Call (selectedBase lo env) t (num lo) 4 := Call.body (indexed 1 rfl)
  exact (finish.run select (indexed 1 (show _ = t from rfl))).mono (by omega)

theorem root_succ {a k n lo : ℕ} {ρ t out : T} {cost : ℕ}
    (step : Call (rootSuccessor n lo (fp (num lo) rootBody (rootFrame a k (n+1) ρ t))) t out cost) :
    Call (.pair rootBody (rootFrame a k (n+1) ρ t)) (num lo) out (15*(n+1).size+90+cost) := by
  apply Call.body
  let env := fp (num lo) rootBody (rootFrame a k (n+1) ρ t)
  have select := select_path (ρ := env) (indexed 2 (show _ = num (n+1) from rfl))
    (indexed 0 (show _ = num lo from rfl)) (select_succ n lo env)
  exact (step.run select (indexed 1 (show _ = t from rfl))).mono (by omega)

end BitYPre
