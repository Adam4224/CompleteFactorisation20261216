module

public import BitYBinaryGcd

@[expose] public section

namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSeed SparseBitGcd SparseBitSeed
open SparseBitPolynomial (Word)
set_option maxHeartbeats 2900000

def good (f : Word) (i : ℕ) := decide
  (SparseBitGcd.natDegree (SparseBitGcd.gcd f
    (SparseBitPolynomial.add (frobenius f (i+1)) Xword)) = 0)
def passed (f : Word) (i : ℕ) := if (List.range i).all (good f) then 1 else 0

theorem passed_step (f : Word) (i : ℕ) :
    passed f (i+1) = if SparseBitGcd.natDegree (SparseBitGcd.gcd f
      (SparseBitPolynomial.add (frobenius f (i+1)) Xword)) ≤ 0 then passed f i else 0 := by
  rw [passed,List.range_succ,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
  unfold passed
  by_cases t : good f i = true
  · have h := of_decide_eq_true t
    simp only [t,h,Bool.and_true,le_refl,ite_true]
  · have h := mt decide_eq_true t
    simp only [Bool.eq_false_iff.mpr t,Bool.and_false,Bool.false_eq_true,ite_false,
      Nat.le_zero,h]

variable {S : Type} {e : S → T} {w k : S → ℕ} {a : S → Word}

theorem Vec.natDegree (x : Vec e w a) :
    Num e w (fun s => SparseBitGcd.natDegree (a s)) := by
  apply (x.depth.num.sub (.const 1)).eq
  intro s
  rw [depth_eq,SparseBitGcd.natDegree]
  cases degree? (a s) <;> rfl

theorem Vec.check (x : Vec e w a) (size : Bounded e w k)
    (hd : ∀ s, degree? (a s) = some (k s)) :
    Num e w (fun s => if SparseBitSeed.check (a s) (k s) then 1 else 0) := by
  let l := fun s => k s/2
  have b := size.div (.const 2)
  refine Num.recursion (x:=fun s => passed (a s)) b.num b.small (Small.const 1)
    (fun s i _ => by unfold passed; split <;> decide) (.const 1) ?_
  intro orig ix prev
  let r := fun t : Index l => t.1
  have f := x.bind r orig
  have count : Bounded _ _ _ :=
    Bounded.mk ix ((b.small.pull r).mono (fun t => t.2.isLt.le))
  have fr := f.frob (size.small.pull r) (fun t => hd t.1) (count.add (.const 1))
  have n := (f.gcd (fr.add (.const Xword))).natDegree
  exact (n.branch (.const 0) prev (.const 0)).eq (fun t => (passed_step _ _).symm)

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.Vec.check
