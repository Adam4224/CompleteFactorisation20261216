module

public import BitTapeDrawSweep
public import BitTapeCompact
public import BitTapeDFSReverse

@[expose] public section

/-! A deadline in stack ticks. On expiry, expose the candidate
register even if the inner block has not returned. The outer caller
will validate it against an untouched copy of the input. -/
namespace BitTape.Quota
open Arena (tally)
open Draw (Covers)
variable {I Q : Type} [DecidableEq Q]
set_option maxHeartbeats 1400000

def fill {α : Type} (n : α) (s : I → α) : Option I → α
  | none => n
  | some i => s i
def mount (n : ℕ) (s : Store I Cell) := fill (tally n) s

def rule (P : Draw.Rule I Cell Q) : Draw.Rule (Option I) Cell (Option Q)
  | none,_ => Draw.idle none
  | some q,v =>
    if (v none).isSome then
      let z := P q (fun i => v (some i))
      (z.1,fun b => (some (z.2 b).1,fill .pop (z.2 b).2))
    else Draw.idle none

theorem stopped (P : Draw.Rule I Cell Q) : Draw.Stopped (rule P) none := fun _ => rfl

variable {P : Draw.Rule I Cell Q} {done : Q}

theorem advance (stop : Draw.Stopped P done) (q : Q) (m : Store I Cell) (p : ℕ) (w : Stream) :
    let t := Draw.step P q m (w p)
    ((Draw.compile P done).next w)^[2] (enter q m p) =
      enter t.1 t.2.1 (p+t.2.2.length) := by
  by_cases e : q=done
  · subst q
    have a : Draw.step P done m (w p)=(done,m,[]) := by rw [Draw.step,stop];rfl
    have b : (Draw.compile P done).next w (enter done m p)=enter done m p := by
      simp only [Machine.next,Draw.compile,enter,decide_eq_true_eq,ite_true]
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,a,b,List.length_nil,Nat.add_zero]
  exact Draw.twice e m p w

theorem first (P : Draw.Rule I Cell Q) (q : Q) (m : Store I Cell) (n p : ℕ) (w : Stream) :
    let t := Draw.step P q m (w p)
    Draw.Runs (rule P) (some q) (mount (n+1) m) (some t.1) (mount n t.2.1) t.2.2 1 ∧
    Covers w p t.2.2 := by
  constructor
  · exact .one (w p) rfl rfl (by rintro (_|i) <;> rfl)
  · simp only [Draw.step]
    split
    · exact ⟨rfl,True.intro⟩
    · trivial

theorem run (stop : Draw.Stopped P done) (q : Q) (m : Store I Cell) (n p : ℕ) (w : Stream) :
    ∃ r s xs, Draw.Runs (rule P) (some q) (mount n m) none (mount 0 s) xs (n+1) ∧
      Covers w p xs ∧ ((Draw.compile P done).next w)^[2*n] (enter q m p) =
        enter r s (p+xs.length) := by
  induction n generalizing q m p with
  | zero => exact ⟨q,m,[],.single false rfl,True.intro,rfl⟩
  | succ n ih =>
    let z := Draw.step P q m (w p)
    obtain ⟨r,s,xs,a,b,e⟩ := ih z.1 z.2.1 (p+z.2.2.length)
    obtain ⟨j,k⟩ := first P q m n p w
    refine ⟨r,s,z.2.2++xs,(j.trans a).mono (by omega),Draw.covers_append.mpr ⟨k,b⟩,?_⟩
    rw [List.length_append,←Nat.add_assoc,Nat.mul_succ,Function.iterate_add_apply,
      advance stop q m p w]
    exact e

end BitTape.Quota
#print axioms BitTape.Quota.run
