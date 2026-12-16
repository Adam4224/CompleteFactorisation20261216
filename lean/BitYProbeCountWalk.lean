module

public import BitYProbeCountNode
public import BitYProbeCountPush

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open NativeProbeLazyRoots (ScalarNode ScalarTree)
open BitProbeDenseNode (Fits)
open BitProbeDenseForest (walk Ready stepFee push_ready)
open BitProbeDenseTree (State push)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

namespace Walk
variable {S : Type} {e : S → T} {w : S → ℕ}

theorem load (r : S → Walk) (sm : Small w (fun u => (r u).scale))
    (src : Fast e w (fun u => (r u).input)) :
    Modulus e w (fun u => (r u).p) ∧ Num e w (fun u => (r u).d) ∧
    Num e w (fun u => (r u).b) ∧ Num e w (fun u => (r u).n) ∧
    Num e w (fun u => (r u).k) ∧ Fast e w (fun u => stateTree (r u).s) ∧
    Fast e w (fun u => forestTree (r u).t) := by
  unfold input at src
  exact ⟨⟨fun u => (r u).large,(width.pull r).rescale sm,src.left⟩,
    Num.of_small ((ds.pull r).rescale sm) src.right.left,
    Num.of_small ((bs.pull r).rescale sm) src.right.right.left,
    Num.of_small ((ns.pull r).rescale sm) src.right.right.right.left,
    Num.of_small ((fuel.pull r).rescale sm) src.right.right.right.right.left,
    src.right.right.right.right.right.left,src.right.right.right.right.right.right⟩

theorem test : Fast input scale (fun s => .bit s.live) := by
  obtain ⟨_,_,_,_,k,t,_⟩ := load id (w:=scale) .scale (.input (e:=input))
  unfold stateTree at t
  have z := chooseBit (eqBit k (.const 0)) (.const (.bit false))
    (chooseBit (empty_test t.left) (.const (.bit false)) (.const (.bit true)))
  refine z.output_eq fun s => ?_
  simp only [id_eq,live]
  by_cases hk : s.k=0 <;> by_cases h : s.s.pending=[] <;> simp [hk,h]

theorem stop : Fast (fun u : Done => u.val.input) (fun u => u.val.scale)
    (fun u => u.val.output) := by
  obtain ⟨_,_,_,_,_,t,_⟩ := load (fun u : Done => u.val) .scale .input
  unfold stateTree at t
  have out := chooseBit (empty_test t.left) (t.right.pair (.const .nil)) (.const .nil)
  refine (out.pair (Fast.const (num 1))).output_eq (fun u => ?_)
  rw [output,terminal]
  cases u.val.s.pending.isEmpty <;> rfl

def arg (u : Active) := u.val.input
def price (u : Active) := u.val.scale
def prev (u : Active) := T.pair (arg u) (child u).output

theorem source : Modulus arg price (fun u => u.val.p) ∧
    Fast arg price (fun u => stateTree (rest u)) ∧ Fast arg price (fun u => (node u).input) := by
  obtain ⟨m,d,b,n,_,s,t⟩ := load (fun u : Active => u.val) .scale .input
  unfold stateTree at s
  have old := s.left.output_eq showPending
  have data := (t.output_eq view).left
  exact ⟨m,old.right.pair s.right,
    m.num.fast.pair (d.fast.pair (b.fast.pair (n.fast.pair (b.fast.pair (old.left.pair data)))))⟩

theorem nodeRun : Fast arg price (fun u => (node u).output) :=
  Fast.bind node source.2.2 Node.run

theorem success : Fast arg price (fun u => .bit (node u).result.1.isSome) := by
  have run := nodeRun
  unfold Node.output cutTree at run
  exact tagFast run.left

abbrev Good := {u : Active // (node u).result.1.isSome=true}
def qr (u : Good) := (node u.val).result.1.get u.property
theorem hit (u : Good) : (node u.val).result.1 = some ((qr u).1,(qr u).2) :=
  (Option.some_get u.property).symm

theorem pushGood : Fast (fun u : Good => arg u.val) (fun u => price u.val)
    (fun u => stateTree (nextState u.val)) := by
  let r := fun u : Good => u.val
  let hp := fun u : Good => u.val.val.prime
  have m := source.1.pull r
  have run := nodeRun
  unfold Node.output cutTree at run
  have pair : Fast (fun u : Good => arg u.val) (fun u => price u.val)
      (fun u => .pair (denseTree (qr u).1) (denseTree (qr u).2)) := by
    refine (fstFast (run.left.pull r)).output_eq fun u => ?_
    simp only [Function.comp_apply,r,hit]
    rfl
  have bound := ns.pull (fun u : Good => u.val.val)
  have l : DW (arg ∘ r) (price ∘ r) (fun u => u.val.val.p) (fun u => (qr u).1) :=
    ⟨bound.mono (fun u => (children u.val (hit u)).1.2),pair.left⟩
  have a : DW (arg ∘ r) (price ∘ r) (fun u => u.val.val.p) (fun u => (qr u).2) :=
    ⟨bound.mono (fun u => (children u.val (hit u)).2.2),pair.right⟩
  have result := push_run hp m l (push_run hp m a (source.2.1.pull r))
  refine result.output_eq fun u => ?_
  rw [nextState,hit]

theorem go : Fast arg price (fun u => (child u).input) := by
  obtain ⟨m,d,b,n,k,_,t⟩ := load (fun u : Active => u.val) .scale .input
  have state : Fast arg price (fun u => stateTree (nextState u)) := by
    apply Fast.split success
    · exact pushGood
    refine (Fast.const (.pair .nil .nil)).output_eq fun u => ?_
    have z : (node u.val).result.1 = none := by simpa using u.property
    rw [nextState,z]
    rfl
  exact m.num.fast.pair (d.fast.pair (b.fast.pair (n.fast.pair
    ((k.sub (.const 1)).fast.pair (state.pair (t.output_eq view).right)))))

theorem back : Fast prev price (fun u => u.val.output) := by
  have src : Fast prev price (fun u => .pair (arg u) (child u).output) := .input
  obtain ⟨_,_,_,n,_,_,_⟩ := load (fun u : Active => u.val) .scale src.left
  have run := Fast.bind id src.left nodeRun
  unfold Node.output cutTree at run
  have fee' := Num.of_small (Node.fee.pull node) run.right
  have work := fee'.add ((Num.const 64).mul (n.add (.const 1)))
  have tail := src.right
  unfold output leafTree at tail
  have amount := Num.of_small (fee.pull child) tail.right
  have verdict : Fast prev price (fun u => .bit (node u).result.1.isSome) :=
    Fast.bind id src.left success
  have out := chooseBit verdict
    (tail.left.pair (amount.add work).fast) ((Fast.const .nil).pair work.fast)
  refine out.output_eq fun u => ?_
  rw [output,advance]
  simp only [id_eq,stepFee]
  split <;> rfl

theorem run : Fast input scale output :=
  Fast.descend live child k fuel
    (by intro u; change u.val.k-1 < u.val.k; have := (valid u).1; omega)
    (fun _ => le_rfl) test stop go back

end Walk
end BitYProbeCount
#print axioms BitYProbeCount.Walk.run
