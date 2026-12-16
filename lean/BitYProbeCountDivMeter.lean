module

public import BitYProbeCountDivSteps
public import BitYPreCoeff
import all BitProbeDenseDivisionPrice

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open BitCantorDenseDegree (degree zero lc lc_eq)
open BitProbeDenseDivisionPrice (meter)
open private steps_bound from BitProbeDenseDivisionPrice
open BitProbeDenseDivisionPrice (scan steps)
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
variable {S : Type} {e : S → T} {w n : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))}

def chargePair {p : ℕ} (z : (Dense (ZMod p) × Dense (ZMod p)) × ℕ) :=
  T.pair (.pair (denseTree z.1.1) (denseTree z.1.2)) (num z.2)

theorem monic_meter (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n a) (y : DW e w n b) (mon : ∀ s, lc (b s)=1) :
    Fast e w (fun s => chargePair (@meter (n s) (hp s) (a s) (b s))) := by
  let bound := fun s => max (a s).length (b s).length
  have sm : Small w bound := x.len.max y.len
  let row : S → Division := fun s =>
    ⟨n s,hp s,a s,b s,(lc_eq (b s)).symm.trans (mon s),degree (a s)+1,bound s,
      le_max_left _ _,le_max_right _ _,Nat.succ_le_succ ((degree_length _).trans (le_max_left _ _))⟩
  have v := Division.run.adapt row (m.num.width.add sm)
    (m.num.fast.pair (((x.deg m).add (.const 1)).fast.pair (x.fast.pair y.fast)))
  simp only [Division.output] at v
  have bill := Num.of_small ((Division.fee.pull row).rescale (m.num.width.add sm)) v.right
  have total := (((Num.const 8).add (scan_num y.length)).add (scan_num x.length)).add bill
  refine (v.left.pair total.fast).output_eq (fun s => ?_)
  let _ : Fact (n s).Prime := hp s
  rw [meter,ite_eq_left (mon s)]
  rfl

theorem dense_meter (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n a) (y : DW e w n b) :
    Fast e w (fun s => chargePair (@meter (n s) (hp s) (a s) (b s))) := by
  apply Fast.split (Coeff.eq m (y.leading m) (.one m))
  · let r := fun u : {s // decide (lc (b s)=1)=true} => u.val
    exact monic_meter (fun u => hp (r u)) (m.pull r) (x.pull r) (y.pull r)
      (fun u => of_decide_eq_true u.property)
  · let r := fun u : {s // decide (lc (b s)=1)=false} => u.val
    have h := ((Fast.const .nil |>.pair x.fast).pair
      ((Num.const 8).add (scan_num y.length)).fast).pull r
    refine h.output_eq (fun u => ?_)
    let _ : Fact (n u.val).Prime := hp u.val
    rw [meter,ite_eq_right (of_decide_eq_false u.property)]
    rfl

theorem divideWord (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n a) (y : DW e w n b) :
    DW e w n (fun s => (@meter (n s) (hp s) (a s) (b s)).1.1) ∧
    DW e w n (fun s => (@meter (n s) (hp s) (a s) (b s)).1.2) ∧
    Num e w (fun s => (@meter (n s) (hp s) (a s) (b s)).2) := by
  have k := dense_meter hp m x y
  unfold chargePair at k
  have fit (s : S) : (@meter (n s) (hp s) (a s) (b s)).1.1.length ≤ (a s).length ∧
      (@meter (n s) (hp s) (a s) (b s)).1.2.length ≤ (a s).length := by
    let _ := hp s
    rw [BitProbeDenseDivisionPrice.value]
    exact dense_division_length (m.large s) le_rfl (b s)
  have budget := (Small.const (w:=w) 1000).mul (((x.len.max y.len).add (.const 2)).pow 3)
  refine ⟨⟨x.len.mono (fun s => (fit s).1),k.left.left⟩,
    ⟨x.len.mono (fun s => (fit s).2),k.left.right⟩,Num.of_small (budget.mono ?_) k.right⟩
  intro s
  let _ := hp s
  exact BitProbeDenseDivisionPrice.bound (a s) (b s) _ (le_max_left _ _) (le_max_right _ _)

end BitYProbeCount
#print axioms BitYProbeCount.divideWord
