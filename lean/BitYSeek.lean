module

public import BitYParameters

@[expose] public section

/-! A binary interval search with arbitrary nonnegative test score.
The number of iterations is a bit length. Both endpoints remain
bounded by the original upper endpoint on every evaluation. -/
namespace BitYSeek
open BitXCode BitYFeasible PhysicalPrefixRank
set_option maxHeartbeats 2400000

def next (c : ℕ → ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  let m := (q.1+q.2)/2
  (if q.2 ≤ q.1+1 then q.1 else if c m ≤ 0 then m else q.1,
   if q.2 ≤ q.1+1 then q.2 else if c m ≤ 0 then q.2 else m)

def path (c : ℕ → ℕ) (q : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => q
  | i+1 => next c (path c q i)

theorem small (c : ℕ → ℕ) (b i : ℕ) :
    (path c (0,b) i).1 ≤ b ∧ (path c (0,b) i).2 ≤ b := by
  induction i with
  | zero => simp [path]
  | succ i ih => rw [path]; unfold next; dsimp only; split_ifs <;> omega

theorem realize (c : ℕ → ℕ) (q : ℕ × ℕ) (i : ℕ) :
    (path c q i).1 = seek c 0 i q.1 q.2 := by
  have eq (q : ℕ × ℕ) (j : ℕ) : path c q (j+1) = path c (next c q) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [path,ih]; rfl
  induction i generalizing q with
  | zero => rfl
  | succ i ih =>
    rw [eq q i,ih,seek]
    by_cases close : q.2 ≤ q.1+1
    · have done (j : ℕ) : seek c 0 j q.1 q.2 = q.1 := by
        cases j <;> simp [seek,close]
      simp only [next,close,ite_true,done]
    · by_cases test : 0 < c ((q.1+q.2)/2)
      · simp [next,close,test,not_le.mpr test]
      · simp [next,close,test,Nat.le_of_not_gt test]

variable {S : Type} {w f : S → ℕ} {e : S → T} {c : S → ℕ → ℕ}

def scores (e : S → T) (w : S → ℕ) (c : S → ℕ → ℕ) :=
  ∀ {U : Type} (r : U → S) {a : U → T} {u : U → ℕ},
    Fast a (w ∘ r) (e ∘ r) → Num a (w ∘ r) u →
      Num a (w ∘ r) (fun t => c (r t) (u t))

theorem search (b : Num e w f) (test : scores e w c) :
    Num e w (fun s => seek (c s) 0 (f s).size 0 (f s)) := by
  let len := fun s => (f s).size
  let left := fun s i => (path (c s) (0,f s) i).1
  let right := fun s i => (path (c s) (0,f s) i).2
  let val := fun s i => T.pair (num (left s i)) (num (right s i))
  let a := inputs e len val
  let r : Index len → S := fun t => t.1
  have prior := state e w len val
  have bl := b.width.pull r
  have lo : Num a (w ∘ r) (fun t => left t.1 t.2.val) :=
    ⟨bl.mono (fun t => Nat.size_le_size (small (c t.1) (f t.1) t.2.val).1),
      Fast.left (y:=fun t : Index len => num (right t.1 t.2.val)) prior⟩
  have hi : Num a (w ∘ r) (fun t => right t.1 t.2.val) :=
    ⟨bl.mono (fun t => Nat.size_le_size (small (c t.1) (f t.1) t.2.val).2),
      Fast.right (x:=fun t : Index len => num (left t.1 t.2.val)) prior⟩
  have mid := (lo.add hi).div (.const 2)
  have check := test r (base e w len val) mid
  have l := hi.branch (lo.add (.const 1)) lo (check.branch (.const 0) mid lo)
  have h := hi.branch (lo.add (.const 1)) hi (check.branch (.const 0) hi mid)
  have all := Fast.iterate (x:=val) b.size b.width ((Fast.const (num 0)).pair b.fast)
    (l.fast.pair h.fast)
  have result : Num e w (fun s => left s (len s)) :=
    ⟨b.width.mono (fun s => Nat.size_le_size (small (c s) (f s) (len s)).1),
      Fast.left (y:=fun s : S => num (right s (len s))) all⟩
  exact result.eq fun s => realize (c s) (0,f s) (len s)

end BitYSeek
