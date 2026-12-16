module

public import BitYBinaryDegree
public import BitOrderedBinarySeed

@[expose] public section

/-! The state retains both Euclidean arguments and stops modifying them
on the first zero. A bounded loop counts even the remaining idle tests. -/
namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSeed SparseBitGcd SparseBitSeed
open SparseBitField (isZero)
open SparseBitPolynomial (Word)
set_option maxHeartbeats 2900000

def turn (v : Word × Word) : Word × Word :=
  if depth v.1 ≤ 0 then v else (SparseBitGcd.rem v.2 v.1,v.1)

theorem limit (a b : Word) (i : ℕ) :
    (turn^[i] (a,b)).1.length ≤ max a.length b.length ∧
    (turn^[i] (a,b)).2.length ≤ max a.length b.length := by
  induction i with
  | zero => exact ⟨le_max_left _ _,le_max_right _ _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    unfold turn
    split
    · exact ih
    · exact ⟨(rem_le _ _).trans (max_le ih.2 ih.1),ih.1⟩

theorem result (a b : Word) (i : ℕ) : (turn^[i] (a,b)).2 = gcdLoop i a b := by
  induction i generalizing a b with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,gcdLoop]
    by_cases h : isZero a = true
    · have fix : turn (a,b) = (a,b) := ite_eq_left ((zero_eq a).mpr h)
      rw [ite_eq_left h,fix,Function.iterate_fixed fix]
    · rw [ite_eq_right h,show turn (a,b) = _ from ite_eq_right (mt (zero_eq a).mp h)]
      exact ih _ _

variable {S : Type} {e : S → T} {w k n : S → ℕ} {a b : S → Word}

theorem Vec.gcd (x : Vec e w a) (y : Vec e w b) :
    Vec e w (fun s => SparseBitGcd.gcd (a s) (b s)) := by
  let l := fun s => (a s).length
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
  have all := Fast.iterate (x:=t) x.length.num x.len (x.fast.pair y.fast) next
  have eq (s : S) : (p s (l s)).2 = SparseBitGcd.gcd (a s) (b s) := result _ _ _
  refine ⟨m.mono (fun s => by rw [← eq]; exact (limit _ _ _).2),?_⟩
  exact equal (Fast.right (x:=fun s => enc (p s (l s)).1)
    (y:=fun s => enc (p s (l s)).2) all) (fun s => congrArg enc (eq s))

theorem Vec.frob (x : Vec e w a) (bound : Small w k) (h : ∀ s, degree? (a s) = some (k s))
    (count : Bounded e w n) :
    Vec e w (fun s => frobenius (a s) (n s)) := by
  let t := fun s i => enc (frobenius (a s) i)
  let v := inputs e n t
  let r := fun u : Index n => u.1
  have prev : Vec v (w ∘ r) (fun u => frobenius (a u.1) u.2.val) :=
    ⟨(bound.pull r).mono (fun u => BitSparsePrimitives.frobenius_width (h _) _),state _ _ _ _⟩
  have next := (prev.mul prev).rem (x.bind r (base e w n t))
  exact ⟨bound.mono fun s => BitSparsePrimitives.frobenius_width (h _) _,
    Fast.iterate (x:=t) count.num count.small ((Vec.const Xword).rem x).fast next.fast⟩

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.Vec.gcd
set_option linter.hashCommand false in
#print axioms BitYBinary.Vec.frob
