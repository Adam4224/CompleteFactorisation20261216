module

public import BitYProbeCountWord

@[expose] public section

namespace BitYProbeCount.Division
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open BitCantorDenseDegree (degree zero lc lc_eq)
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
variable {U : Type} {e : U → T} {w : U → ℕ}

theorem load (r : U → Division) (sm : Small w (fun u => (r u).scale))
    (src : Fast e w (fun u => (r u).input)) :
    Modulus e w (fun u => (r u).p) ∧ Num e w (fun u => (r u).k) ∧
    DW e w (fun u => (r u).p) (fun u => (r u).a) ∧
    DW e w (fun u => (r u).p) (fun u => (r u).b) := by
  unfold input at src
  have lengths := (len.pull r).rescale sm
  exact ⟨⟨fun u => (r u).large,(width.pull r).rescale sm,src.left⟩,
    Num.of_small ((fuel.pull r).rescale sm) src.right.left,
    ⟨lengths.mono (fun u => (r u).ha),src.right.right.left⟩,
    ⟨lengths.mono (fun u => (r u).hb),src.right.right.right⟩⟩

theorem test : Fast input scale (fun s => .bit s.live) := by
  obtain ⟨m,k,a,b⟩ := load id (w:=scale) .scale (.input (e:=input))
  have t := chooseBit (eqBit k (.const 0)) (.const (.bit false))
    (chooseBit (a.isZero m) (.const (.bit false)) (leBit (b.deg m) (a.deg m)))
  refine t.output_eq fun s => ?_
  simp only [id_eq,live]
  by_cases hk : s.k=0 <;> cases hz : zero s.a <;> simp [hk,hz]

theorem stop : Fast (fun u : Done => u.val.input) (fun u => u.val.scale)
    (fun u => u.val.output) := by
  obtain ⟨_,k,a,b⟩ := load (fun u : Done => u.val) .scale (.input)
  have bill := k.onEqual (.const 0) (.const 4) (guard_num a.length b.length)
  exact ((Fast.const .nil |>.pair a.fast).pair bill.fast).output_eq (fun u => (terminal u).symm)

theorem go : Fast (fun u : Active => u.val.input) (fun u => u.val.scale)
    (fun u => (child u).input) := by
  obtain ⟨m,k,a,b⟩ := load (fun u : Active => u.val) .scale (.input)
  have z := a.mono m b
  have t := (a.minus m (b.times m z)).clean m
  exact m.num.fast.pair ((k.sub (.const 1)).fast.pair (t.fast.pair b.fast))

def prev (u : Active) := T.pair u.val.input (child u).output

theorem back : Fast prev (fun u => u.val.scale) (fun u => u.val.output) := by
  have src : Fast prev (fun u => u.val.scale) (fun u => .pair u.val.input (child u).output) := .input
  obtain ⟨m,_,a,b⟩ := load (fun u : Active => u.val) .scale src.left
  have tail := src.right
  unfold output at tail
  have q : DW prev (fun u => u.val.scale) (fun u => u.val.p)
      (fun u => (child u).result.1.1) :=
    ⟨(len.pull child).mono (fun u => (child u).results.1),tail.left.left⟩
  have cost := Num.of_small (fee.pull child) tail.right
  have z := a.mono m b
  have bill := (step_num a.length b.length z.length q.length).add cost
  exact (((z.plus m q).fast.pair tail.left.right).pair bill.fast).output_eq (fun u => (advance u).symm)

theorem run : Fast input scale output :=
  Fast.descend live child k fuel
    (by intro u; change u.val.k-1 < u.val.k; have := (valid u).1; omega)
    (fun _ => le_rfl) test stop go back

end BitYProbeCount.Division
#print axioms BitYProbeCount.Division.run
