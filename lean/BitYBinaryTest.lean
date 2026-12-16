module

public import BitYBinaryEuclid

@[expose] public section

namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSeed
open BitSparseScalarSlotTrace BitSparseSeedClock
open SparseBitPolynomial (Word)
open SparseBitSeed (Xword)
set_option maxHeartbeats 3200000
variable {S : Type} {e : S → T} {w n d : S → ℕ} {a : S → Word}

theorem Vec.fee (x : Vec e w a) (size : Bounded e w d)
    (hw : ∀ s, (a s).length ≤ d s+1) (hd : ∀ s, SparseBitGcd.degree? (a s) = some (d s))
    (z : Bounded e w n) :
    Num e w (fun s => (frobenius (a s) (n s)).2) := by
  have m := (z.small.add (.const 1)).mul
    ((Small.const 100).mul ((size.small.add (.const 1)).pow 2))
  refine Num.recursion (x:=fun s i => (frobenius (a s) i).2) z.num z.small m.bits ?_
    ((Vec.const Xword).remFee x) ?_
  · intro s i h
    exact Nat.size_le_size ((frobenius_slots _ _ _ (hw s) (hd s)).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)))
  intro orig idx prev
  let r := fun t : Index n => t.1
  have f := x.bind r orig
  have i := Bounded.mk idx ((z.small.pull r).mono (fun t => t.2.isLt.le))
  have v := f.frob (size.small.pull r) (fun t => hd _) i
  apply (((prev.add v.mulFee).add ((v.mul v).remFee f)).add (.const 1)).eq
  intro u
  rw [BitSparseSeedClock.frobenius]
  simp only [mul_value,frobenius_value,r]

theorem Vec.testFee (x : Vec e w a) (size : Bounded e w d)
    (hw : ∀ s, (a s).length ≤ d s+1) (hd : ∀ s, SparseBitGcd.degree? (a s) = some (d s))
    (z : Bounded e w n) :
    Num e w (fun s => (test (a s) (n s)).2) := by
  have i := z.add (.const 1)
  have v := x.frob size.small hd i
  have second := v.add (.const Xword)
  have r := x.gcd second
  have l := minimum v.length.num (.const Xword.length)
  have y := ((x.fee size hw hd i).add l).add (x.length.num.add (.const 1))
  have g := euclid x second x.length
  apply (((y.add g).add (r.length.num.add (.const 1))).add (.const 1)).eq
  intro s
  simp only [test,degree_run,add_run,frobenius_value,gcd_value,SparseBitGcd.gcd]

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.Vec.testFee
