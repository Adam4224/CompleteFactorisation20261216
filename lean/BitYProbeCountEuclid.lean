module

public import BitYProbeCountEuclidPlan
public import BitYProbeCountNormalize

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open BitCantorDenseDegree (degree zero lc trim)
open BitProbeDenseClock (euclid)
set_option maxHeartbeats 3400000
set_option maxRecDepth 17000
variable {S U : Type} {e : S → T} {w n k : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))}

namespace Euclid

theorem load (r : S → Euclid) (sm : Small w (fun u => (r u).scale))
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
  obtain ⟨m,k,a,_⟩ := load id (w:=scale) .scale (.input (e:=input))
  have t := chooseBit (eqBit k (.const 0)) (.const (.bit false))
    (chooseBit (a.isZero m) (.const (.bit false)) (.const (.bit true)))
  refine t.output_eq fun s => ?_
  simp only [id_eq,live]
  by_cases hk : s.k=0 <;> rcases Bool.eq_false_or_eq_true (zero s.a) with hz|hz <;> simp [hk,hz]

theorem stop : Fast (fun u : Done => u.val.input) (fun u => u.val.scale)
    (fun u => u.val.output) := by
  obtain ⟨_,k,a,b⟩ := load (fun u : Done => u.val) .scale (.input)
  have c := k.onEqual (.const 0) (.const 1)
    ((Num.const 32).mul ((a.length.add b.length).add (.const 1)))
  exact (b.fast.pair c.fast).output_eq (fun u => (terminal u).symm)

theorem go : Fast (fun u : Active => u.val.input) (fun u => u.val.scale)
    (fun u => (child u).input) := by
  obtain ⟨m,k,a,b⟩ := load (fun u : Active => u.val) .scale (.input)
  let hp := fun u : Active => u.val.prime
  have d := normalized hp m a
  obtain ⟨_,r,_⟩ := divideWord hp m b d.word
  exact m.num.fast.pair ((k.sub (.const 1)).fast.pair ((r.clean m).fast.pair a.fast))

def prev (u : Active) := T.pair u.val.input (child u).output

theorem back : Fast prev (fun u => u.val.scale) (fun u => u.val.output) := by
  have src : Fast prev (fun u => u.val.scale) (fun u => .pair u.val.input (child u).output) := .input
  obtain ⟨m,_,a,b⟩ := load (fun u : Active => u.val) .scale src.left
  let hp := fun u : Active => u.val.prime
  have d := normalized hp m a
  obtain ⟨_,_,r⟩ := divideWord hp m b d.word
  have t := src.right
  unfold output at t
  have cost := Num.of_small (fee.pull child) t.right
  have scan := (Num.const 32).mul ((a.length.add b.length).add (.const 1))
  have bill := cost.add ((scan.add d.bill).add r)
  exact (t.left.pair bill.fast).output_eq (fun u => (advance u).symm)

theorem run : Fast input scale output :=
  Fast.descend live child k fuel
    (by intro u; change u.val.k-1 < u.val.k; have := (valid u).1; omega)
    (fun _ => le_rfl) test stop go back

end Euclid

theorem euclid_run (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n a) (y : DW e w n b) (fuel : Num e w k) (bk : Small w k) :
    Paid e w n (fun s => @euclid (n s) (hp s) (k s) (a s) (b s)) := by
  let row : S → Euclid := fun s => ⟨n s,hp s,a s,b s,k s,(a s).length+(b s).length+k s,
    by omega,by omega,by omega⟩
  exact paid_adapt (n:=Euclid.p) (r:=Euclid.result) Euclid.run Euclid.outlen Euclid.fee row
    (m.num.width.add ((x.len.add y.len).add bk))
    (m.num.fast.pair (fuel.fast.pair (x.fast.pair y.fast)))

end BitYProbeCount
#print axioms BitYProbeCount.euclid_run
