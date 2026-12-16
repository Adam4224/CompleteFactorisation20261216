module

public import BitYFeasibleNat

@[expose] public section

/-! Counted bounded iteration. The step sees the original input, the
index and just the preceding state. Its hypotheses are needed only on
the states actually attained in this loop. -/
namespace BitYFeasible
open BitXCode BitXHeap.Tree BitYCost
set_option maxHeartbeats 2400000
variable {S : Type} {w f : S → ℕ} {e : S → T} {x : S → ℕ → T}

def loop (z p : T) : T :=
  let i := T.app predCode .arg
  .branch .arg (.app (.lam z) (.fst .outer))
    (.app (.lam p) (.mk (.fst .outer) (.mk i (.app .self i))))

def stepInput (e : T) (i : ℕ) (t : T) : T := .pair e (.pair (num i) t)

theorem count {z p a : T} {n A B : ℕ} {v : ℕ → T}
    (init : ∀ c, Within z (.pair a c) (v 0) A)
    (step : ∀ i < n, ∀ c, Within p (.pair (stepInput a i (v i)) c) (v (i+1)) B)
    (c : T) (i : ℕ) (lt : i ≤ n) :
    Within (loop z p) (.pair (num i) (.pair (loop z p) (.pair a c)))
      (v i) (A + 9 + i * (B + 30*n.size + 32)) := by
  induction i with
  | zero =>
    rw [num_zero]
    exact (Within.no .arg (.app .lam Within.outer.left (init _))).mono (by omega)
  | succ i ih =>
    let ctx := T.pair (num (i+1)) (.pair (loop z p) (.pair a c))
    have pred : Within (.app predCode .arg) ctx (num i) (2+15*(i+1).size+6) :=
      BitYArithmetic.pred_counted (n:=i+1) (p:=2) (.fst .env)
    have prev : Within (.app .self (.app predCode .arg)) ctx (v i)
        (2 + (2+15*(i+1).size+6) + (A+9+i*(B+30*n.size+32)) + 1) :=
      .app .self pred (ih (by omega))
    have wide : (i+1).size ≤ n.size := Nat.size_le_size lt
    rw [Nat.succ_mul i]
    exact (Within.positive .arg (Nat.succ_pos i)
      (.app .lam (.mk Within.outer.left (.mk pred prev)) (step i lt _))).mono (by omega)

abbrev Index (f : S → ℕ) := (s : S) × Fin (f s)

def inputs (e : S → T) (f : S → ℕ) (x : S → ℕ → T) (u : Index f) : T :=
  stepInput (e u.1) u.2.val (x u.1 u.2.val)

theorem Fast.iterate (steps : Num e w f) (limit : Small w f)
    (init : Fast e w (fun s => x s 0))
    (step : Fast (inputs e f x) (fun u => w u.1) (fun u => x u.1 (u.2.val+1))) :
    Fast e w (fun s => x s (f s)) := by
  obtain ⟨b,_,hb,eb⟩ := steps.fast
  obtain ⟨z,_,hz,ez⟩ := init
  obtain ⟨p,_,hp,ep⟩ := step
  obtain ⟨d,hd⟩ := hp
  have cpu := ((Small.scale (w:=w)).add (.const 2)).pow d
  have fee := (hz.add (.const 9)).add
    (limit.mul ((cpu.add ((Small.const 30).mul steps.width)).add (.const 32)))
  refine ⟨.app (.lam (loop z p)) b,_,(((Small.const 1).add hb).add fee).add (.const 1),?_⟩
  intro s c
  refine Within.app .lam (eb s c) (count (v:=x s) (n:=f s) (ez s) ?_ c _ le_rfl)
  intro i ilt t
  exact (ep ⟨s,i,ilt⟩ t).mono (hd _)

theorem base (e : S → T) (w f : S → ℕ) (x : S → ℕ → T) :
    Fast (inputs e f x) (fun u => w u.1) (fun u => e u.1) :=
  Fast.left (y:=fun u => T.pair (num u.2.val) (x u.1 u.2.val)) Fast.input

theorem index (e : S → T) (x : S → ℕ → T) (hf : Small w f) :
    Num (inputs e f x) (fun u => w u.1) (fun u => u.2.val) := by
  apply Num.of_small ((hf.pull (fun u : Index f => u.1)).mono (fun u => u.2.isLt.le))
  exact Fast.left (y:=fun u => x u.1 u.2.val)
    (Fast.right (x:=fun u => e u.1) Fast.input)

theorem state (e : S → T) (w f : S → ℕ) (x : S → ℕ → T) :
    Fast (inputs e f x) (fun u => w u.1) (fun u => x u.1 u.2.val) :=
  Fast.right (x:=fun u => num u.2.val) (Fast.right (x:=fun u => e u.1) Fast.input)

end BitYFeasible

#print axioms BitYFeasible.Fast.iterate
