module

public import BitYPublicReport

@[expose] public section

/-! Visit count for the delayed list flattening code emitted inside
sourceCommit. Each copied atom is charged to the input word once. -/
noncomputable section
namespace BitYPublic.Commit
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYPublic.Transaction (RReport)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open FifthPrintedGateWiring (Report)
open FifthRecursiveSourceExecution (sourceCommit)
open BitYSetup.Field (OutcomeR)
set_option maxRecDepth 34000
set_option maxHeartbeats 4800000
variable {a b c d e f g x y z t u ρ η : T} {i j k n : ℕ}
open BitYDelayed (delay)
open BitYDelayCost (head)
variable {w v : Word}

def append (a b : T) := T.app (.app (.lam (.lam
  (.app (.lam listAppendBody) (.mk (.fst .outer) .arg)))) a) b

theorem append_body (rx : RWord w x) (ry : RWord v y) :
    ∃ z, RWord (w++v) z ∧ ∀ ρ, Within listAppendBody (push (.pair x y) listAppendBody ρ)
      z (30*w.length+10) := by
  induction w generalizing x with
  | nil =>
    change x=.nil at rx
    subst x
    exact ⟨_,ry,fun _ => (Within.no Within.arg.left Within.arg.right).mono (by simp)⟩
  | cons a w ih =>
    obtain ⟨u,t,rfl,ru,rt⟩ := rx
    obtain ⟨z,hz,h⟩ := ih rt
    refine ⟨.pair u z,⟨_,_,rfl,ru,hz⟩,fun ρ => ?_⟩
    have arg : Within .arg (push (.pair (.pair u t) y) listAppendBody ρ)
        (.pair (.pair u t) y) 2 := .arg
    exact (arg.left.yes (arg.left.left.mk (.app .self (arg.left.right.mk arg.right)
      (h ρ)))).mono (by rw [List.length_cons]; omega)

theorem append_run (ok : ∀ ρ, Within listAppendBody (push (.pair x y) listAppendBody ρ) z n)
    {a b ρ : T} {i j : ℕ} (p : Within a ρ x i) (q : Within b ρ y j) :
    Within (append a b) ρ z (i+j+n+20) :=
  (Within.app (.app .lam p .lam) q (.app .lam (Within.outer.left.mk Within.arg)
    (ok _))).mono (by omega)

noncomputable def step : T :=
  let choose := T.lam (.lam (.lam (.app (.app (.app BitYChoices.listCases (index 2))
    (.app (index 1) YPrograms.code.Unit.unit)) (.lam (.lam
      (.app (.app (index 2) (index 1)) (index 0)))))))
  let go := T.lam (.lam (.lam (append (index 2) (.app (.lam (.app .arg (.literal .nil))) (index 0)))))
  .app (.app (.app (.app choose (index 1)) (.lam (.lam (.literal .nil)))) go) (index 0)

noncomputable def worker (ρ : T) := T.pair (.lam step) ρ
noncomputable def flat := T.lam (.app (.app (.lam (.lam (BitYDelayed.call BitYDelayed.tail))) (index 0))
  (.lam (.lam step)))

def price (ws : List Word) := 300*ws.length+30*ws.flatten.length+200

theorem previous (r : Call (delay BitYDelayed.tail x (worker ρ) η) .nil y i)
    {a δ : T} {j : ℕ} (p : Within a δ (delay BitYDelayed.tail x (worker ρ) η) j) :
    Within (.app (.lam (.app .arg (.literal .nil))) a) δ y (j+i+6) :=
  (Within.app .lam p (r.run .arg .literal)).mono (by omega)

theorem delay_run {ws : List Word} (rx : RL RWord ws x) (ρ η : T) :
    ∃ z, RWord ws.flatten z ∧ Call (delay BitYDelayed.tail x (worker ρ) η) .nil z (price ws) := by
  induction ws generalizing x with
  | nil =>
    change x=.nil at rx
    subst x
    let env := push .nil step (push .nil (.lam step) ρ)
    have h := within_eval% step at env using []
    refine ⟨.nil,rfl,?_⟩
    have run := head (BitYDelayCost.stop BitYDelayed.tail (worker ρ) η) (Call.body Within.lam) (Call.body h)
    exact run.mono (by unfold price; simp)
  | cons w ws ih =>
    obtain ⟨u,t,rfl,ru,rt⟩ := rx
    obtain ⟨v,rv,call⟩ := ih rt
    obtain ⟨y,ry,join⟩ := append_body ru rv
    let env := push (delay BitYDelayed.tail t (worker ρ) η) step (push (.pair u t) (.lam step) ρ)
    have h := within_eval% step at env using [previous call,append_run join]
    have run := head (BitYDelayCost.list u t (worker ρ) η) (Call.body Within.lam) (Call.body h)
    exact ⟨y,ry,run.mono (by simp only [price,List.flatten_cons,List.length_append,List.length_cons]; omega)⟩

theorem flat_run {ws : List Word} (rx : RL RWord ws x) (h : Within a ρ x i) :
    ∃ z, RWord ws.flatten z ∧ Within (.app flat a) ρ z (i+price ws+25) := by
  let env := push x flat.right ρ
  obtain ⟨z,rz,run⟩ := delay_run rx env (BitYDelayCost.closure BitYDelayed.tail x env)
  let cap := T.pair (worker env) (BitYDelayCost.closure BitYDelayed.tail x env)
  have t : Within (BitYDelayed.call BitYDelayed.tail) cap z (7+1+price ws+1) :=
    run.run (.app .lam Within.outer.left .lam) .literal
  exact ⟨z,rz,(Within.app .lam h (.app (.app .lam .arg .lam) .lam t)).mono (by omega)⟩

end BitYPublic.Commit
#print axioms BitYPublic.Commit.flat_run
