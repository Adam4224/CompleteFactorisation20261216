module

public import BitYProbeCountArith

@[expose] public section

/-! A bounded clock scan for two natural registers. The potential
is the remaining instruction bill. It is used only in the proof. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible
variable {S : Type} {w f g count : S → ℕ} {e : S → T}
set_option maxHeartbeats 2500000

structure Counter where
  next : (ℕ × ℕ) → (ℕ × ℕ)
  debt : (ℕ × ℕ) → ℕ
  fee : (ℕ × ℕ) → ℕ
  pay (r : ℕ × ℕ) : debt (next r) + fee r = debt r
  decrease (r : ℕ × ℕ) : debt r = 0 ∨ debt (next r) < debt r
  size (r : ℕ × ℕ) : max (next r).1 (next r).2 ≤ max r.1 r.2
  execute {U : Type} {a b w : U → ℕ} {env : U → T} :
    Num env w a → Num env w b →
    Num env w (fun u => (next (a u,b u)).1) ∧
    Num env w (fun u => (next (a u,b u)).2) ∧
    Num env w (fun u => fee (a u,b u))

theorem Counter.run (c : Counter) (a : Num e w f) (b : Num e w g)
    (steps : Num e w count) (len : Small w count)
    (limit : ∀ s, c.debt (f s,g s) ≤ count s) :
    Num e w (fun s => c.debt (f s,g s)) := by
  let r := fun s i => c.next^[i] (f s,g s)
  let paid := fun s i => c.debt (f s,g s) - c.debt (r s i)
  let x := fun s i => T.pair (num (r s i).1) (.pair (num (r s i).2) (num (paid s i)))
  have move (s : S) (i : ℕ) : r s (i+1) = c.next (r s i) := Function.iterate_succ_apply' _ _ _
  have size (s : S) (i : ℕ) :
      max (r s i).1 (r s i).2 ≤ max (f s) (g s) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [move]; exact (c.size _).trans ih
  have remain (s : S) (i : ℕ) : c.debt (r s i) ≤ c.debt (f s,g s)-i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [move]
      have := c.decrease (r s i)
      have := c.pay (r s i)
      omega
  have done (s : S) : paid s (count s) = c.debt (f s,g s) := by
    have := remain s (count s)
    have := limit s
    unfold paid
    omega
  have advance (s : S) (i : ℕ) : paid s i+c.fee (r s i) = paid s (i+1) := by
    have := c.pay (r s i)
    have := remain s i
    unfold paid
    rw [move]
    omega
  have m : Small w (fun s => (max (f s) (g s)).size) :=
    (a.width.max b.width).mono (by
      intro s
      rcases le_total (f s) (g s) with h|h
      · rw [max_eq_right h]; exact le_max_right _ _
      · rw [max_eq_left h]; exact le_max_left _ _)
  have start : Fast e w (fun s => x s 0) := by
    simpa only [x,paid,r,Function.iterate_zero_apply,Nat.sub_self] using
      a.fast.pair (b.fast.pair (Fast.const (num 0)))
  have computed : Fast e w (fun s => x s (count s)) := by
    apply Fast.iterate (x:=x) steps len start
    let u := fun z : Index count => z.1
    have prev := state e w count x
    unfold x at prev
    have av : Num (inputs e count x) (fun z => w z.1) (fun z => (r z.1 z.2.val).1) :=
      ⟨(m.pull u).mono (fun z => Nat.size_le_size
        ((le_max_left _ _).trans (size _ _))),prev.left⟩
    have bv : Num (inputs e count x) (fun z => w z.1) (fun z => (r z.1 z.2.val).2) :=
      ⟨(m.pull u).mono (fun z => Nat.size_le_size
        ((le_max_right _ _).trans (size _ _))),prev.right.left⟩
    have pv : Num (inputs e count x) (fun z => w z.1) (fun z => paid z.1 z.2.val) :=
      Num.of_small ((len.pull u).mono
        (fun z => (Nat.sub_le _ _).trans (limit z.1))) prev.right.right
    obtain ⟨av',bv',fee⟩ := c.execute av bv
    have ap := (pv.add fee).eq (b:=fun z => paid z.1 (z.2.val+1))
      (fun z => advance z.1 z.2.val)
    simp only [x,move]
    exact av'.fast.pair (bv'.fast.pair ap.fast)
  unfold x at computed
  simp only [done] at computed
  exact Num.of_small (len.mono limit) computed.right.right

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.Counter.run
