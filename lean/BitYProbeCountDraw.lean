module

public import BitYProbeCountOptions

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYCost
open NativeProbeBinaryScalar (Word Tape width low wideTrial trial draw)
set_option maxHeartbeats 2000000
set_option maxRecDepth 11000
variable {S : Type} {e : S → T} {w m k b : S → ℕ}

theorem low_val {u v : ℕ} (h : v≤u) (x : Word u) :
    (low u v h x).val = x.val % (2^v) := rfl

theorem trial_exec (hm : Num e w m) (h : ∀ s, width (m s) ≤ k s)
    (v : ∀ s, Word (k s)) (q : Num e w (fun s => (v s).val)) :
    Fast e w (fun s => maybe (fun i : Fin (m s) => num i.val) (wideTrial (m s) (k s) (h s) (v s))) := by
  have l := (Num.const 2).clog hm
  have hl : Small w (fun s => width (m s)) :=
    hm.width.mono (fun s => Nat.clog_le_of_le_pow (Nat.lt_size_self _).le)
  have z := q.remainder ((Num.const 2).pow l hl)
  have step := chooseBit (leBit (z.add (.const 1)) hm) (z.fast.pair (.const .nil)) (.const .nil)
  have eq (s : S) :
      (if decide ((v s).val % 2^(width (m s))+1≤m s)
        then T.pair (num ((v s).val % 2^(width (m s)))) .nil else .nil) =
      maybe (fun i : Fin (m s) => num i.val) (wideTrial (m s) (k s) (h s) (v s)) := by
    unfold wideTrial trial
    let a := low (k s) (width (m s)) (h s) (v s)
    rw [← low_val (h s)]
    by_cases l : a.val < m s
    · rw [dite_eq_left l,ite_eq_left (decide_eq_true (show a.val+1 ≤ m s from l))]
      rfl
    · rw [dite_eq_right l,decide_eq_false (show ¬ a.val+1 ≤ m s from l)]
      rfl
  exact funext eq ▸ step

theorem draw_exec (hm : Num e w m) (hb : Num e w b) (lim : Small w b)
    (h : ∀ s, width (m s) ≤ k s) (v : ∀ s, Tape (k s) (b s))
    (q : Num (rowIn e b) (fun u => w u.1) (fun u => (v u.1 u.2).val)) :
    Fast e w (fun s => maybe (fun i : Fin (m s) => num i.val) (draw (m s) (k s) (b s) (h s) (v s))) := by
  have src : Fast (rowIn e b) (fun u => w u.1) (fun u => .pair (e u.1) (num u.2.val)) := .input
  have t := trial_exec (hm.bind (fun u : Index b => u.1) src.left)
    (fun u => h u.1) (fun u => v u.1 u.2) q
  simp only [draw,first_eq]
  exact foldRows _ hb lim t firstSome .nil someFirst

theorem draw_call (hm : Num e w m) (hb : Num e w b) (lim : Small w b)
    (h : ∀ s, width (m s) ≤ k s) (v : ∀ s, Tape (k s) (b s))
    (bits : Small w k) {f : S → T} {K : S → ℕ}
    (code : Fast e w f) (budget : Small w K)
    (lookup : ∀ s (j : Fin (b s)), Call (f s) (num j.val) (num (v s j).val) (K s)) :
    Fast e w (fun s => maybe (fun i : Fin (m s) => num i.val) (draw (m s) (k s) (b s) (h s) (v s))) := by
  apply draw_exec hm hb lim h v
  let r := fun u : Index b => u.1
  have src : Fast (rowIn e b) (fun u => w u.1) (fun u => .pair (e u.1) (num u.2.val)) := .input
  obtain ⟨a,_,ha,ea⟩ := Fast.bind r src.left code
  obtain ⟨i,_,hi,ei⟩ := src.right
  refine ⟨(bits.pull r).mono (fun u => Nat.size_le.mpr (v u.1 u.2).isLt),
    .app a i,_,((ha.add hi).add (budget.pull r)).add (.const 1),?_⟩
  exact fun u c => (lookup _ _).run (ea u c) (ei u c)

end BitYProbeCount
#print axioms BitYProbeCount.draw_call
