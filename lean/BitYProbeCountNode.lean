module

public import BitYProbeCountFactor
public import BitYProbeCountNodePlan

@[expose] public section

/-! Meter every node from its materialized scalar list. The implementation
folds the finite list from its last member. Returned fees count precisely
the source prefix, stopping at the first failed scalar or successful cut. -/
namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open NativeProbeLazyRoots (ScalarNode Rank)
open BitProbeDenseNode (Fits attemptCap sample access)
open BitProbeDenseFactor (cut cutCap cut_bound)
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace Node
variable {S : Type} {e : S → T} {w : S → ℕ}

def output (s : Node) := cutTree s.result

theorem load (r : S → Node) (sm : Small w (fun u => (r u).scale))
    (src : Fast e w (fun u => (r u).input)) :
    Modulus e w (fun u => (r u).p) ∧ Num e w (fun u => (r u).d) ∧
    Num e w (fun u => (r u).b) ∧ Num e w (fun u => (r u).n) ∧
    Num e w (fun u => (r u).k) ∧ DW e w (fun u => (r u).p) (fun u => (r u).g) ∧
    Fast e w (fun u => nodeTree (r u).t) := by
  unfold input at src
  exact ⟨⟨fun u => (r u).large,(width.pull r).rescale sm,src.left⟩,
    Num.of_small ((ds.pull r).rescale sm) src.right.left,
    Num.of_small ((bs.pull r).rescale sm) src.right.right.left,
    Num.of_small ((ns.pull r).rescale sm) src.right.right.right.left,
    Num.of_small ((fuel.pull r).rescale sm) src.right.right.right.right.left,
    ⟨((ns.pull r).rescale sm).mono (fun u => (r u).hg.2),src.right.right.right.right.right.left⟩,
    src.right.right.right.right.right.right⟩

theorem test : Fast input scale (fun s => .bit s.live) := by
  obtain ⟨_,_,_,_,k,_⟩ := load id (w:=scale) .scale (.input (e:=input))
  have t := chooseBit (eqBit k (.const 0)) (.const (.bit false)) (.const (.bit true))
  refine t.output_eq fun s => ?_
  simp only [id_eq,live]
  by_cases hk : s.k=0 <;> simp [hk]

theorem stop : Fast (fun u : Done => u.val.input) (fun u => u.val.scale)
    (fun u => u.val.output) := by
  refine (Fast.const (.pair .nil (num 1))).output_eq (fun u => ?_)
  rw [output,terminal]
  rfl

theorem go : Fast (fun u : Active => u.val.input) (fun u => u.val.scale)
    (fun u => (child u).input) := by
  obtain ⟨m,d,b,n,k,g,t⟩ := load (fun u : Active => u.val) .scale (.input)
  have old := t.output_eq view
  exact m.num.fast.pair (d.fast.pair (b.fast.pair (n.fast.pair
    ((k.sub (.const 1)).fast.pair (g.fast.pair old.right)))))

def prev (u : Active) := T.pair u.val.input (child u).output
def price (u : Active) := u.val.scale
def work (u : Active) := access u.val.d u.val.b u.val.n

theorem prepare : Fast prev price (fun u => maybe denseTree (trial u)) ∧ Num prev price work := by
  have src : Fast prev price (fun u => .pair u.val.input (child u).output) := .input
  obtain ⟨m,d,b,n,_,g,t⟩ := load (fun u : Active => u.val) .scale src.left
  have old := t.output_eq view
  have z := sample_run (fun u : Active => u.val.prime) (fun u => u.val.g) first
    (g.deg m) d (ds.pull (fun u : Active => u.val)) old.left
  exact ⟨z,(((Num.const 64).mul (d.add (.const 2))).mul (b.add (.const 1))).mul
    ((d.add n).add (.const 2))⟩

abbrev Good := {u : Active // (trial u).isSome=true}
def good (u : Good) := (trial u.val).get u.property
def pair (u : Good) := @cut u.val.val.p u.val.val.prime u.val.val.g (good u)

theorem hit (u : Good) : trial u.val = some (good u) := (Option.some_get u.property).symm

theorem length (u : Good) : (good u).length ≤ u.val.val.n :=
  (@BitProbeDenseNode.sample_length u.val.val.p u.val.val.prime u.val.val.g u.val.val.d
    (first u.val) (good u) (hit u)).trans u.val.val.hd

theorem cost_fit : Small (fun u : Good => price u.val) (fun u => (pair u).2) := by
  apply ((attempt_small ds bs ns width).pull (fun u : Good => u.val.val)).mono
  intro u
  let _ := u.val.val.prime
  have h := u.val.val.hd
  exact (@cut_bound u.val.val.p u.val.val.prime u.val.val.g (good u) u.val.val.n
    u.val.val.p.size u.val.val.hg.1.monic u.val.val.hg.2 (length u) (by omega) le_rfl).trans
      (Nat.le_add_left _ _)

theorem backGood : Fast (fun u : Good => prev u.val) (fun u => price u.val)
    (fun u => u.val.val.output) := by
  let r := fun u : Good => u.val
  let src : Fast (fun u : Good => prev u.val) (fun u => price u.val)
      (fun u => .pair u.val.val.input (child u.val).output) := .input
  obtain ⟨m,_,_,_,_,g,_⟩ := load (fun u : Good => u.val.val) .scale src.left
  have a : DW (fun u : Good => prev u.val) (fun u => price u.val)
      (fun u => u.val.val.p) good := by
    refine ⟨(ns.pull (fun u : Good => u.val.val)).mono length,?_⟩
    exact (fstFast (prepare.1.pull r)).output_eq (fun u => by
      simp only [Function.comp_apply,r,hit]; rfl)
  have act := cut_run (fun u : Good => u.val.val.prime) m g a
    (fun u => by let _ := u.val.val.prime; exact u.val.val.hg.1.monic)
  have tail := src.right
  unfold output cutTree at tail
  change Fast _ _ (fun u : Good => cutTree (pair u)) at act
  unfold cutTree at act
  have bill := Num.of_small cost_fit act.right
  have tailFee := Num.of_small (fee.pull (fun u : Good => child u.val)) tail.right
  have pay := (prepare.2.bind r Fast.input).add bill
  have t := chooseBit (tagFast act.left) (act.left.pair pay.fast)
    (tail.left.pair (tailFee.add pay).fast)
  refine t.output_eq fun u => ?_
  rw [output,advance,hit]
  dsimp only [r,work,pair]
  rcases Option.eq_none_or_eq_some (@cut u.val.val.p u.val.val.prime u.val.val.g (good u)).1 with z | ⟨l,z⟩ <;>
    simp only [z,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true] <;> rfl

theorem back : Fast prev price (fun u => u.val.output) := by
  apply Fast.split (tagFast prepare.1)
  · exact backGood
  let r := fun u : {u : Active // (trial u).isSome=false} => u.val
  refine ((Fast.const .nil |>.pair prepare.2.fast).pull r).output_eq (fun u => ?_)
  have h : trial u.val = none := by simpa using u.property
  rw [output,advance,h]
  rfl

theorem run : Fast input scale output :=
  Fast.descend live child k fuel
    (by intro u; change u.val.k-1 < u.val.k; have := valid u; omega)
    (fun _ => le_rfl) test stop go back

end Node
end BitYProbeCount
#print axioms BitYProbeCount.Node.run
