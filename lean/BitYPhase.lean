module

public import BitYVisits
public import BitXCursorLinkedExecution

@[expose] public section

/-! A phase is a closed tree function on the binary input, stage and
remaining bits. Its environment contains no pointer to the caller's stack.
A return can share the remaining suffix at no extra traversal cost. -/
noncomputable section
namespace BitYPhase
open BitXCode BitXHeap BitYCost BitYVisits
open BitXCursor.Heap (inputCode outputCode)
open PrintedDovetailRound (Factor)
open BitSeededFactor (Phase)
set_option maxRecDepth 16000

def answer {N : ℕ} : Option (Factor N) → T
  | none => .nil
  | some d => .pair (num d.val) .nil

def receipt {N : ℕ} : Phase N → T
  | none => .nil
  | some (d,t) => .pair (.pair (answer d) (.bits t)) .nil

def summary {N : ℕ} (o : Phase N) :=
  outputCode (o.map fun z => z.1.map Subtype.val)

def root (p : T) (N k : ℕ) (w : Word) :=
  T.pair (inputCode N k w) (.pair p .nil)

def time (p : T) (N k : ℕ) (w : Word) := visits p (root p N k w)
def invoke (p x : T) : T := .app (.literal (.pair p .nil)) x

def Executes (p : T) (N k : ℕ) (w : Word) (o : Phase N) : Prop :=
  Eval p (root p N k w) (receipt o)

variable {p q x ρ : T} {N k n : ℕ} {w : Word} {o : Phase N}

theorem charge (ok : Executes p N k w o) : Within p (root p N k w) (receipt o) (time p N k w) :=
  exact_cost (reached ok)

theorem call (ok : Executes p N k w o) (arg : Within x ρ (inputCode N k w) n) :
    Within (invoke p x) ρ (receipt o) (1+n+time p N k w+1) :=
  .app .literal arg (charge ok)

def emit : T := .branch .arg (.literal .nil) (.mk (.fst (.fst .arg)) (.literal .nil))

theorem emitted (o : Phase N) (c : T) :
    Within emit (.pair (receipt o) (.pair emit c)) (summary o) 9 := by
  rcases o with _ | ⟨_ | d,t⟩
  · exact (Within.no .arg .literal).mono (by decide)
  · exact .yes .arg (.mk Within.arg.left.left .literal)
  · exact .yes .arg (.mk Within.arg.left.left .literal)

/-- A continuing miss passes its actual suffix to the second program.
A win bypasses that invocation entirely. -/
def nextInput : T :=
  .mk (.fst .outer) (.mk (.fst (.snd .outer)) (.snd (.fst .arg)))

def resume (q : T) : T :=
  .branch .arg (.literal .nil) (.branch (.fst (.fst .arg))
    (.app (.lam emit) (invoke q nextInput)) (.mk (.fst (.fst .arg)) (.literal .nil)))

def join (p q : T) : T :=
  .branch (.fst .env) (.literal (.pair .nil .nil))
    (.app (.lam (resume q)) (invoke p .env))

theorem zero (p q : T) (k : ℕ) (w : Word) :
    Within (join p q) (inputCode 0 k w) (outputCode (some none)) 4 := by
  change Within _ (.pair (num 0) _) _ _
  rw [num_zero]
  exact .no Within.env.left .literal

theorem bypass (pos : 0 < N) (ok : Executes p N k w o)
    (finished : ∀ t, o ≠ some (none,t)) :
    Within (join p q) (inputCode N k w) (summary o) (time p N k w + 23) := by
  have h : Within (resume q) (.pair (receipt o) (.pair (resume q) (inputCode N k w)))
      (summary o) 14 := by
    rcases o with _ | ⟨_ | d,t⟩
    · exact (Within.no .arg .literal).mono (by decide)
    · exact (finished t rfl).elim
    · exact .yes .arg (.yes Within.arg.left.left (.mk Within.arg.left.left .literal))
  exact (Within.positive Within.env.left pos
    (.app .lam (call ok .env) h)).mono (by omega)

theorem continue_on {t : Word} (pos : 0 < N) (prior : Executes p N k w (some (none,t)))
    (later : Executes q N k t o) :
    Within (join p q) (inputCode N k w) (summary o)
      (time p N k w + time q N k t + 46) := by
  let c := T.pair (receipt (N:=N) (some (none,t))) (.pair (resume q) (inputCode N k w))
  have input : Within nextInput c (inputCode N k t) 15 :=
    .mk Within.outer.left (.mk Within.outer.right.left Within.arg.left.right)
  have after : Within (resume q) c (summary o) (time q N k t + 36) :=
    (Within.yes .arg (.no Within.arg.left.left
      (.app .lam (call later input) (emitted o c)))).mono (by omega)
  exact (Within.positive Within.env.left pos
    (.app .lam (call prior .env) after)).mono (by omega)

end BitYPhase

#print axioms BitYPhase.bypass
#print axioms BitYPhase.continue_on
