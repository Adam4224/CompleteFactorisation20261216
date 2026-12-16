module

public import BitYProbeCountPowerPlan
public import BitYProbeCountNormalize

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open BitProbeDenseClock (powRun)
set_option maxHeartbeats 3400000
set_option maxRecDepth 17000
variable {S : Type} {e : S → T} {w n k : S → ℕ} {a g : ∀ s, Dense (ZMod (n s))}

namespace Power

theorem load (r : S → Power) (sm : Small w (fun u => (r u).scale))
    (src : Fast e w (fun u => (r u).input)) :
    Modulus e w (fun u => (r u).p) ∧ Num e w (fun u => (r u).k) ∧
    DW e w (fun u => (r u).p) (fun u => (r u).g) ∧
    DW e w (fun u => (r u).p) (fun u => (r u).a) := by
  unfold input at src
  have lengths := (len.pull r).rescale sm
  exact ⟨⟨fun u => (r u).large,(width.pull r).rescale sm,src.left⟩,
    ⟨(fuel.pull r).rescale sm,src.right.left⟩,
    ⟨lengths.mono (fun u => (r u).hg),src.right.right.left⟩,
    ⟨lengths.mono (fun u => (r u).ha),src.right.right.right⟩⟩

theorem test : Fast input scale (fun s => .bit s.live) := by
  obtain ⟨_,k,_⟩ := load id (w:=scale) .scale (.input (e:=input))
  have t := chooseBit (eqBit k (.const 0)) (.const (.bit false)) (.const (.bit true))
  refine t.output_eq fun s => ?_
  simp only [id_eq,live]
  by_cases hk : s.k=0 <;> simp [hk]

theorem stop : Fast (fun u : Done => u.val.input) (fun u => u.val.scale)
    (fun u => u.val.output) := by
  obtain ⟨m,_,g,_⟩ := load (fun u : Done => u.val) .scale (.input)
  have one := DW.cons (Coeff.one m) DW.empty
  exact (reduced (fun u => u.val.prime) m one g).exec.output_eq (fun u => (terminal u).symm)

theorem go : Fast (fun u : Active => u.val.input) (fun u => u.val.scale)
    (fun u => (child u).input) := by
  obtain ⟨m,k,g,a⟩ := load (fun u : Active => u.val) .scale (.input)
  exact m.num.fast.pair ((k.div (.const 2)).fast.pair (g.fast.pair a.fast))

def prev (u : Active) := T.pair u.val.input (child u).output

theorem back : Fast prev (fun u => u.val.scale) (fun u => u.val.output) := by
  have src : Fast prev (fun u => u.val.scale) (fun u => .pair u.val.input (child u).output) := .input
  obtain ⟨m,k,g,a⟩ := load (fun u : Active => u.val) .scale src.left
  let hp := fun u : Active => u.val.prime
  have t := src.right
  unfold output at t
  have h : DW prev (fun u => u.val.scale) (fun u => u.val.p)
      (fun u => (child u).result.1) := ⟨outlen.pull child,t.left⟩
  have cost := Num.of_small (fee.pull child) t.right
  have sq := h.times m h
  have extra := (cost.add (product_num h.length h.length)).add (.const 16)
  have even := reduced hp m sq g
  have odd := reduced hp m (sq.times m a) g
  have evenfee := extra.add even.bill
  have oddfee := (extra.add (product_num sq.length a.length)).add odd.bill
  have both := chooseBit (eqBit (k.remainder (.const 2)) (.const 0))
    (even.word.fast.pair evenfee.fast) (odd.word.fast.pair oddfee.fast)
  refine both.output_eq fun u => ?_
  rw [advance]
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem run : Fast input scale output :=
  Fast.descend live child (fun s => s.k.size) fuel
    (fun u => NativeJacobiClock.shorter_div2 (Nat.pos_of_ne_zero (valid u)))
    (fun _ => le_rfl) test stop go back

end Power

theorem power_run (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n g) (y : DW e w n a) (exp : Num e w k)
    (mon : ∀ s, (poly (g s)).Monic) :
    Paid e w n (fun s => @powRun (n s) (hp s) (g s) (a s) (k s)) := by
  let row : S → Power := fun s => ⟨n s,hp s,g s,a s,k s,(g s).length+(a s).length+(k s).size+1,
    by omega,by omega,by omega,by omega,mon s⟩
  exact paid_adapt (n:=Power.p) (r:=Power.result) Power.run Power.outlen Power.fee row
    (m.num.width.add (((x.len.add y.len).add exp.width).add (.const 1)))
    (m.num.fast.pair (exp.fast.pair (x.fast.pair y.fast)))

end BitYProbeCount
#print axioms BitYProbeCount.power_run
