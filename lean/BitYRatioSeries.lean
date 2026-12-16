module

public import BitYRatioSum
public import DyadicCoefficientDraw

@[expose] public section

/-! Exact rational prefixes used for the dyadic approximation.
Each finite sum uses a common denominator. -/
namespace BitYRatio
open BitXCode BitYFeasible BitYMetadata
open DyadicCoefficientDraw
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

variable {S : Type} {e : S → T} {w n : S → ℕ} {v : S → ℚ}

theorem arctan (q : ℚ) (len : Num e w n) (dim : Small w n) :
    R e w (fun s => arctanPrefix q (n s)) := by
  apply R.sum (f:=fun _ i => arctanTerm q i) len dim
  have idx := elemI e dim
  have si : Small (fun a : Index n => w a.1) (fun a => a.2.val) :=
    (dim.pull (fun a : Index n => a.1)).mono (fun a => a.2.isLt.le)
  have j := ((Num.const 2).mul idx).add (.const 1)
  have sj := ((Small.const 2).mul si).add (.const 1)
  exact (((R.const (-1)).pow idx si).mul ((R.const q).pow j sj)).div j
    (fun _ => Nat.succ_pos _)

theorem grid (len : Num e w n) (dim : Small w n) : R e w (fun s => mesh (n s)) :=
  (R.const (1/2)).pow len dim

theorem pi (len : Num e w n) (dim : Small w n) : R e w (fun s => piUpper (n s)) :=
  (((R.const 16).mul (arctan (1/5) len dim)).sub
    ((R.const 4).mul (arctan (1/239) len dim))).add ((R.const 40).mul (grid len dim))

theorem series (arg : R e w v) (len : Num e w n) (dim : Small w n) :
    R e w (fun s => expPrefix (v s) (n s)) := by
  apply R.sum (f:=fun s i => (-v s)^i/(i.factorial:ℚ)) len dim
  have idx := elemI e dim
  have si : Small (fun a : Index n => w a.1) (fun a => a.2.val) :=
    (dim.pull (fun a : Index n => a.1)).mono (fun a => a.2.isLt.le)
  have x := arg.neg.bind (fun a : Index n => a.1) (elemBase e n w)
  exact (x.pow idx si).div (idx.factorial si) (fun _ => Nat.factorial_pos _)

theorem lower (arg : R e w v) (len : Num e w n) (dim : Small w n) :
    R e w (fun s => lowerExp (v s) (n s)) :=
  ((series arg len dim).sub ((R.const 2).mul (grid len dim))).clip

end BitYRatio
#print axioms BitYRatio.pi
#print axioms BitYRatio.lower
