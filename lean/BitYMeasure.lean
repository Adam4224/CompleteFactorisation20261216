module

public import BitXCodeFix
public import BitYCost
public import BitYTrieCounted

@[expose] public section

/-! A natural-valued termination measure is proof data. The execution
passes a recursive callback without constructing the measure or an
array of the possible predecessors. -/
namespace BitYMeasure
open BitXCode BitYCost
universe u v
variable {α : Sort u} {C : α → Sort v}

theorem fix_eq (h : α → ℕ) :
    @WellFounded.Nat.fix α C h = @WellFounded.fix α C _ (measure h).wf := by
  funext F x
  induction x using (measure h).wf.induction with
  | h x ih =>
    rw [WellFounded.Nat.fix_eq,WellFounded.fix_eq]
    exact congrArg (F x) (funext fun y => funext fun a => ih y a)

def code : T := .app (.lam (.lam (.lam (fixLoop 1)))) (.literal .nil)

theorem fix (R : Rel α) (Q : ∀ x, Rel (C x)) (h : α → ℕ) (ρ : T) :
    Realizes (Arrow (FixStep (measure h).rel R Q) (fun _ => Arrow R Q))
      (@WellFounded.Nat.fix α C h) code ρ := by
  rw [fix_eq]
  exact (wf_fix _ R Q ρ).app (erased (measure h).wf ρ)

def callback (v cap : T) :=
  T.pair (.lam (.app (.snd (.snd (.snd .outer))) (index 1)))
    (.pair v (.pair (fixLoop 1) cap))

theorem loop {x f y z c : T} {i j : ℕ}
    (hf : Call f x y i) (hy : Call y (callback x (.pair f c)) z j) :
    Within (fixLoop 1) (.pair x (.pair (fixLoop 1) (.pair f c))) z (i+j+9) := by
  have arg : Within (index 1) (.pair x (.pair (fixLoop 1) (.pair f c))) f 4 :=
    exact_cost (BitYTrie.frame_counted 1 f rfl)
  exact (hy.run (hf.run arg .arg) .lam).mono (by omega)

theorem recurse {x y v cap : T} {i : ℕ}
    (run : Within (fixLoop 1) (.pair x (.pair (fixLoop 1) cap)) y i) :
    Call (callback v cap) x
      (.pair (.app (.snd (.snd (.snd .outer))) (index 1)) (.pair x (callback v cap))) 1 ∧
    Call (.pair (.app (.snd (.snd (.snd .outer))) (index 1)) (.pair x (callback v cap)))
      .nil y (i+11) := by
  refine ⟨Call.body .lam,Call.body ?_⟩
  let ρ := T.pair .nil (.pair (.app (.snd (.snd (.snd .outer))) (index 1)) (.pair x (callback v cap)))
  have arg : Within (index 1) ρ x 4 := exact_cost (BitYTrie.frame_counted 1 x rfl)
  exact (Within.app Within.outer.right.right.right arg run).mono (by omega)

end BitYMeasure
#print axioms BitYMeasure.fix
#print axioms BitYMeasure.loop
#print axioms BitYMeasure.recurse
