module

public import BitYBinaryFees

@[expose] public section

/-! Recover the exact sparse Euclidean account in reverse order.
Rebuilding an intermediate pair is polynomial in the word length. -/
namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSeed
open BitSparseScalarSlotTrace BitSparseSeedClock
open SparseBitPolynomial (Word)
set_option maxHeartbeats 3200000
variable {S : Type} {e : S → T} {w n : S → ℕ} {a b : S → Word}

theorem turns (x : Vec e w a) (y : Vec e w b) (l : S → ℕ) (hl : Bounded e w l) :
    Vec e w (fun s => (turn^[l s] (a s,b s)).1) ∧
    Vec e w (fun s => (turn^[l s] (a s,b s)).2) := by
  let p := fun s i => turn^[i] (a s,b s)
  let t := fun s i => T.pair (enc (p s i).1) (enc (p s i).2)
  let v := inputs e l t
  let r := fun u : Index l => u.1
  let q := fun u : Index l => p u.1 u.2.val
  have prior := state e w l t
  have m := x.len.max y.len
  have left : Vec v (w ∘ r) (fun u => (q u).1) :=
    ⟨(m.pull r).mono (fun u => (limit (a u.1) (b u.1) u.2.val).1),
    Fast.left (y:=fun u => enc (q u).2) prior⟩
  have right : Vec v (w ∘ r) (fun u => (q u).2) :=
    ⟨(m.pull r).mono (fun u => (limit (a u.1) (b u.1) u.2.val).2),
    Fast.right (x:=fun u => enc (q u).1) prior⟩
  have z := zeroBranch left.depth.num prior ((right.rem left).fast.pair left.fast)
  have next : Fast v (w ∘ r) (fun u => t u.1 (u.2.val+1)) := by
    apply equal z
    intro u
    dsimp only [t,p,q]
    rw [Function.iterate_succ_apply']
    have h (v : Word × Word) :
        (if BitYBinary.depth v.1 ≤ 0 then T.pair (enc v.1) (enc v.2)
         else T.pair (enc (SparseBitGcd.rem v.2 v.1)) (enc v.1)) =
        T.pair (enc (turn v).1) (enc (turn v).2) := by
      unfold turn
      split <;> rfl
    exact h (q u)
  have all := Fast.iterate (x:=t) hl.num hl.small (x.fast.pair y.fast) next
  exact ⟨⟨m.mono (fun s => (limit (a s) (b s) (l s)).1),
    Fast.left (y:=fun s => enc (p s (l s)).2) all⟩,
    ⟨m.mono (fun s => (limit (a s) (b s) (l s)).2),
    Fast.right (x:=fun s => enc (p s (l s)).1) all⟩⟩

def budgetAt (a b : Word) (n i : ℕ) :=
  let v := turn^[n-i] (a,b)
  (gcdLoop i v.1 v.2).2

theorem next_budget (a b : Word) (n i : ℕ) (hi : i<n) :
    let v := turn^[n-(i+1)] (a,b)
    budgetAt a b n (i+1) = if depth v.1 ≤ 0 then (isZeroRun v.1).2 + 1 else
      (isZeroRun v.1).2 + (BitSparseSeedClock.rem v.2 v.1).2 + budgetAt a b n i + 1 := by
  dsimp only [budgetAt]
  rw [show n-i = n-(i+1)+1 by omega,Function.iterate_succ_apply']
  generalize turn^[n-(i+1)] (a,b) = v
  rw [gcdLoop,is_zero_value]
  by_cases z : depth v.1 ≤ 0 <;> simp [← zero_eq,turn,z,rem_value]

theorem euclid (x : Vec e w a) (y : Vec e w b) (z : Bounded e w n) :
    Num e w (fun s => (gcdLoop (n s) (a s) (b s)).2) := by
  let m := fun s => max (a s).length (b s).length
  have u := (x.len.max y.len).add (.const 1)
  have fee := (Small.const 1).add (z.small.mul (((Small.const 8).mul u).add
    (u.mul ((Small.const 7).mul u))))
  have all : Num e w (fun s => budgetAt (a s) (b s) (n s) (n s)) := by
    refine Num.recursion (x:=fun s => budgetAt (a s) (b s) (n s)) z.num z.small fee.bits
      ?_ (.const 1) ?_
    · intro s i le
      have bounds := limit (a s) (b s) (n s-i)
      exact Nat.size_le_size ((gcd_slots i _ _ _ bounds.1 bounds.2).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _))
    intro orig idx prev
    let r := fun t : Index n => t.1
    have l := (Bounded.mk (z.num.bind r orig) (z.small.pull r)).sub (idx.add (.const 1))
    obtain ⟨left,right⟩ := turns (x.bind r orig) (y.bind r orig) _ l
    have part := left.zeroFee
    have total := ((part.add (right.remFee left)).add prev).add (.const 1)
    exact (left.depth.num.branch (.const 0) (part.add (.const 1)) total).eq
      (fun t => (next_budget _ _ _ _ t.2.isLt).symm)
  exact all.eq (fun _ => by simp [budgetAt])

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.euclid
