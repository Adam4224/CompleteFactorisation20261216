module

public import BitYLinearWords
public import BitYBinaryVerify

@[expose] public section

/-! Search the entire ordered list. Even on a hit the body may evaluate
the tail, but it returns the exact source fee up to the first hit. -/
namespace BitYSparseSeed
open BitXCode BitYFeasible BitYCost BitYList BitYSeed BitYBinary BitSparseSeedClock
open SparseBitSeed (candidates candidate_length)
open SparseBitPolynomial (Word)
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

def option : Option Word → T
  | none => .nil
  | some v => .pair (enc v) .nil

def output (x : Option Word × ℕ) := T.pair (option x.1) (num x.2)

def selectPair (d : ℕ) (x : Word) (t : Option Word × ℕ) : Option Word × ℕ :=
  let q := check x d
  if q.1 then (some x,q.2+1) else (t.1,q.2+t.2+1)

theorem selected (d : ℕ) (l : List Word) :
    l.foldr (selectPair d) (none,1) = search d l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,ih]; rfl

theorem bound {S : Type} {w : S → ℕ} {l : S → List Word}
    (h : ∀ s, l s <:+ candidates (w s)) :
    Small w (fun s => (search (w s) (l s)).2.size) := by
  have cnt : Small w (fun s => (2^(w s):ℕ).size) :=
    (Small.scale.add (.const 1)).mono (fun s => Nat.size_pow.le)
  have k := ((Small.const 600).mul ((Small.scale (w:=w)).add (.const 1) |>.pow 4)).bits
  apply (((Small.const 1).bits.max (cnt.add k)).add (.const 1)).mono
  intro s
  have hlen := (h s).length_le.trans (candidate_length _).le
  have charge := (search_slots _ _ (fun x hx => (h s).mem hx)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 1)
  exact (Nat.size_le_size charge).trans ((BitYArithmetic.size_add _ _).trans
    (Nat.add_le_add_right (max_le_max le_rfl (BitYArithmetic.size_mul _ _)) _))

theorem scan : Linear num id (fun d => output (search d (candidates d))) := by
  let r := fun u : Node candidates => u.s
  let v := ctx (f:=candidates) num enc (fun _ => output) selectPair (fun _ => (none,1))
  let q := fun u : Node candidates => u.xs.foldr (selectPair u.s) (none,1)
  apply Linear.equal (x:=fun d => output ((candidates d).foldr (selectPair d) (none,1)))
    _ (fun d => congrArg output (selected d _))
  apply Linear.fold (val:=fun _ => output) (step:=selectPair) (start:=fun _ => (none,1))
    (fun s => (candidate_length _).le) monics (lift (Fast.const _))
  have d : Bounded v r r := ⟨Num.of_small Small.scale (original (e:=num) (w:=id) (pack:=enc) (f:=candidates) (val:=fun _ => output) (step:=selectPair) (start:=fun _ => (none,1))),Small.scale⟩
  have good (u : Node candidates) := candidate (d:=u.s) (x:=u.x) (u.mem.mem List.mem_cons_self)
  have x : Vec v r (fun u => u.x) :=
    ⟨(d.small.add (.const 1)).mono (fun u => (good u).1.le),(front (e:=num) (w:=id) (pack:=enc) (f:=candidates) (val:=fun _ => output) (step:=selectPair) (start:=fun _ => (none,1)))⟩
  have old : Fast v r (fun u => T.pair (option (q u).1) (num (q u).2)) := (previous (e:=num) (w:=id) (pack:=enc) (f:=candidates) (val:=fun _ => output) (step:=selectPair) (start:=fun _ => (none,1)))
  have lim : Small r (fun u => (q u).2.size) := by
    simp only [q,selected]
    exact bound (w:=r) (l:=fun u => u.xs) (fun u => (List.suffix_cons _ _).trans u.mem)
  have oldFee : Num v r (fun u => (q u).2) := ⟨lim,old.right⟩
  have t := x.checkFee d (fun u => (good u).1.le) (fun u => (good u).2)
  have yes := (x.fast.pair (.const .nil)).pair (t.add (.const 1)).fast
  have no := old.left.pair ((t.add oldFee).add (.const 1)).fast
  apply equal (zeroBranch (x.check d (fun u => (good u).2)) no yes)
  intro u
  simp only [selectPair,check_value,r,q,output]
  cases SparseBitSeed.check u.x u.s <;> rfl

end BitYSparseSeed
set_option linter.hashCommand false in
#print axioms BitYSparseSeed.scan
