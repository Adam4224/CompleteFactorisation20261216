module

public import BitYBinaryTest
public import BitYBinaryProgram

@[expose] public section

/-! A single candidate check returns exactly the source boolean and its
short-circuit inspection charge. -/
namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSeed
open BitSparseScalarSlotTrace BitSparseSeedClock
open SparseBitPolynomial (Word)
open SparseBitSeed (Xword)
set_option maxHeartbeats 3200000
variable {S : Type} {e : S → T} {w n d : S → ℕ} {a : S → Word}

def trail (d i : ℕ) := List.range' (d/2-i) i

theorem trail_end (d : ℕ) : trail d (d/2) = List.range (d/2) := by
  rw [trail,Nat.sub_self,List.range_eq_range']

theorem trail_succ (d i : ℕ) (h : i<d/2) :
    trail d (i+1) = (d/2-(i+1)) :: trail d i := by
  rw [trail,List.range'_succ,trail,show d/2-(i+1)+1=d/2-i by omega]

theorem trail_limit (d i : ℕ) (hi : i ≤ d/2) (j : ℕ) (h : j ∈ trail d i) : j < d/2 := by
  induction i with
  | zero => simp [trail] at h
  | succ i ih =>
    rw [trail_succ d i hi] at h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact ih (by omega) h

theorem Vec.checkFee (x : Vec e w a) (size : Bounded e w d)
    (hw : ∀ s, (a s).length ≤ d s+1) (hd : ∀ s, SparseBitGcd.degree? (a s) = some (d s)) :
    Num e w (fun s => (BitSparseSeedClock.check (a s) (d s)).2) := by
  have count := size.div (.const 2)
  let l := fun s => d s/2
  have bound := (Small.const 1).add (count.small.mul
    ((Small.const 1).add ((Small.const 250).mul ((size.small.add (.const 1)).pow 3))))
  have v : Num e w (fun s => (verify (a s) (trail (d s) (l s))).2) := by
    refine Num.recursion (x:=fun s i => (verify (a s) (trail (d s) i)).2)
      count.num count.small bound.bits ?_ (.const 1) ?_
    · intro s i le
      have h := verify_slots _ _ _ (trail_limit _ _ le) (hw s) (hd s)
      apply Nat.size_le_size
      refine h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
      simpa only [trail,List.length_range'] using le
    intro orig idx prev
    let r := fun t : Index l => t.1
    have f := x.bind r orig
    have q := Bounded.mk (size.num.bind r orig) (size.small.pull r)
    have j := (q.div (.const 2)).sub (idx.add (.const 1))
    have fx := f.frob (size.small.pull r) (fun t => hd t.1) (j.add (.const 1))
    have g := (f.gcd (fx.add (.const Xword))).natDegree
    have cost := f.testFee q (fun t => hw _) (fun t => hd _) j
    apply (g.branch (.const 0) ((cost.add prev).add (.const 1)) (cost.add (.const 1))).eq
    intro t
    rw [trail_succ _ _ t.2.isLt,verify]
    simp only [test_value,decide_eq_true_eq,Nat.le_zero,r]
    split <;> rfl
  apply (v.add (count.num.add (.const 1))).eq
  intro s
  simp only [l,trail_end,BitSparseSeedClock.check]

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.Vec.checkFee
