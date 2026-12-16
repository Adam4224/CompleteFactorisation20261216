module

public import BitYProbeCountDivMeter
public import BitProbeDenseFactor

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open BitCantorDenseDegree (degree zero lc trim)
open BitProbeDenseClock (normalizeRun reduceRun productCost)
open BitScreenArithmetic (inverseMeter inverse_value)
open BitProbeDenseDivisionPrice (meter)
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
variable {S U : Type} {e : S → T} {w n : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))}

def wordCharge {p : ℕ} (r : Dense (ZMod p) × ℕ) := T.pair (denseTree r.1) (num r.2)

structure Paid (e : S → T) (w n : S → ℕ) (r : ∀ s, Dense (ZMod (n s)) × ℕ) : Prop where
  word : DW e w n (fun s => (r s).1)
  bill : Num e w (fun s => (r s).2)

theorem Paid.exec {r : ∀ s, Dense (ZMod (n s)) × ℕ} (h : Paid e w n r) :
    Fast e w (fun s => wordCharge (r s)) := h.word.fast.pair h.bill.fast

theorem normalized (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n a) :
    Paid e w n (fun s => @normalizeRun (n s) (hp s) (a s)) := by
  have y := x.leading m
  have z : Coeff e w n (fun s => (inverseMeter (lc (a s))).1) := by
    refine ⟨(Coeff.inv m y).fast.output_eq (fun s => ?_)⟩
    rw [inverse_value (m.pos s)]
  have c := (gcd_fee (Coeff.val m y) m.num).add (.const 1)
  exact ⟨(x.scaled m z).clean m,(Num.const 32).mul ((x.length.add c).add (.const 1))⟩

theorem reduced (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n a) (y : DW e w n b) :
    Paid e w n (fun s => @reduceRun (n s) (hp s) (a s) (b s)) := by
  obtain ⟨_,r,c⟩ := divideWord hp m x y
  exact ⟨r.clean m,c.add ((Num.const 32).mul ((x.length.add y.length).add (.const 1)))⟩

theorem product_num {i j : S → ℕ} (x : Num e w i) (y : Num e w j) :
    Num e w (fun s => productCost (i s) (j s)) :=
  (Num.const 32).mul (((x.add y).add (.const 1)).power 2)

theorem paid_adapt {o : U → T} {g : U → ℕ} {r : ∀ s, Dense (ZMod (n s)) × ℕ}
    (run : Fast e w (fun s => wordCharge (r s)))
    (len : Small w (fun s => (r s).1.length))
    (fee : Small w (fun s => (r s).2)) (v : U → S)
    (b : Small g (fun u => w (v u))) (h : Fast o g (fun u => e (v u))) :
    Paid o g (fun u => n (v u)) (fun u => r (v u)) := by
  have t := run.adapt v b h
  simp only [wordCharge] at t
  exact ⟨⟨(len.pull v).rescale b,t.left⟩,Num.of_small ((fee.pull v).rescale b) t.right⟩

end BitYProbeCount
#print axioms BitYProbeCount.normalized
