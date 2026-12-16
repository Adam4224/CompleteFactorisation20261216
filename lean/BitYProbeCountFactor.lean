module

public import BitYProbeCountOptions
public import BitYProbeCountPower
public import BitYProbeCountEuclid

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitCantorDenseCoefficients
open BitCantorDenseDegree (degree trim)
open BitProbeDenseFactor (factor initial cut)
open BitProbeDenseDivisionPrice (meter)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {S : Type} {e : S → T} {w n k : S → ℕ} {a b g : ∀ s, Dense (ZMod (n s))}

theorem factor_run (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n g) (y : DW e w n a) (z : DW e w n b)
    (exp : Num e w k) (mon : ∀ s, (poly (g s)).Monic) :
    Paid e w n (fun s => @factor (n s) (hp s) (g s) (a s) (b s) (k s)) := by
  have q := power_run hp m x y exp mon
  have r := euclid_run hp m x (q.word.minus m z) x.length x.len
  have t := normalized hp m r.word
  have last := (Num.const 32).mul (((x.length.add q.word.length).add z.length).add (.const 1))
  exact ⟨t.word,((q.bill.add r.bill).add t.bill).add last⟩

theorem initial_run (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n g) (mon : ∀ s, (poly (g s)).Monic) :
    Paid e w n (fun s => @initial (n s) (hp s) (g s)) := by
  have v := DW.cons (Coeff.zero m) (DW.cons (Coeff.one m) DW.empty)
  exact factor_run hp m x v v m.num mon

def splitTree {p : ℕ} (r : Dense (ZMod p) × Dense (ZMod p)) :=
  T.pair (denseTree r.1) (denseTree r.2)

def cutTree {p : ℕ} (r : Option (Dense (ZMod p) × Dense (ZMod p)) × ℕ) :=
  T.pair (maybe splitTree r.1) (num r.2)

theorem cut_run (hp : ∀ s, Fact (n s).Prime)
    (m : Modulus e w n) (x : DW e w n g) (y : DW e w n a)
    (mon : ∀ s, (poly (g s)).Monic) :
    Fast e w (fun s => cutTree (@cut (n s) (hp s) (g s) (a s))) := by
  have f := factor_run hp m x y (DW.cons (Coeff.one m) DW.empty)
    ((m.num.sub (.const 1)).div (.const 2)) mon
  have work := f.bill.add ((Num.const 32).mul ((x.length.add f.word.length).add (.const 1)))
  have d := f.word.deg m
  have pos := leBit (.const 1) d
  have small := leBit (d.add (.const 1)) (x.deg m)
  obtain ⟨q,_,fee⟩ := divideWord hp m x f.word
  have yes := ((f.word.fast.pair (q.clean m).fast).pair (.const .nil)).pair (work.add fee).fast
  have no := (Fast.const .nil).pair work.fast
  refine (chooseBit pos (chooseBit small yes no) no).output_eq fun s => ?_
  let _ := hp s
  simp only [cut,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

end BitYProbeCount
#print axioms BitYProbeCount.cut_run
