module

public import BitYMetadataSylvester
public import BitXStruct

@[expose] public section

/-! Composition of both determinant calculations with the full probe
metadata arithmetic. -/
namespace BitYMetadata
open BitXCode BitYCost BitYFeasible BitIntegerProbeCursor
open RoughReachedSetupData (ProbeNumbers)

def output (p : ProbeNumbers) : T :=
  .pair (integer p.bad) (.pair (num p.discriminant) (.pair (num p.height)
    (.pair (num p.precision) (.pair (num p.count) (.pair (num p.cap) .nil)))))

def result (s : Source) := numbers s.N s.n s.F s.w

structure Ready : Prop where
  bad : Signed input weight (fun s => (result s).bad)
  discriminant : Num input weight (fun s => (result s).discriminant)
  height : Num input weight (fun s => (result s).height)
  precision : Num input weight (fun s => (result s).precision)
  count : Num input weight (fun s => (result s).count)
  cap : Num input weight (fun s => (result s).cap)

theorem bits_num {x : Source → ℕ} (h : Num input weight x) :
    Num input weight (fun s => bits (x s)) :=
  ((Num.const 2).log h).add (.const 1)

theorem root_num {x : Source → ℕ} (h : Num input weight x) :
    Num input weight (fun s => if x s=0 then 0 else (x s-1).sqrt+1) := by
  apply (Num.branch h (.const 0) (.const 0) (((h.sub (.const 1)).sqrt).add (.const 1))).eq
  intro s
  simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem ready : Ready := by
  have d := arg_n.add (.const 2)
  have sd := small_n.add (.const 2)
  have sd' : Small weight (fun s => s.n+2-1) := sd.mono (fun _ => Nat.sub_le _ _)
  have exponent := (d.mul (d.sub (.const 1))).div (.const 2)
  have sign := (Signed.const (-1)).pow exponent
    ((sd.mul sd').mono (fun _ => Nat.div_le_self _ _))
  have bad := leading.mul (sign.mul sylvester_det)
  have D := bad.abs
  have G := (sign.mul order).abs
  have v := ((((Num.const 1).add leading.abs).pow d sd).mul
    ((Num.const 1).add coeff_sum)).mul (((Num.const 1).add arg_w).pow d sd)
  have root := root_num G
  have h := ((((Num.const 2).pow d sd).mul (D.pow d sd)).mul root).mul
    (((Num.const 1).add (bits_num root)).pow (d.sub (.const 1)) sd')
  have delta := ((G.power 2).mul ((Num.const 8).pow d sd)).mul (D.pow d sd)
  have hh := bits_num ((Num.const 2).mul h)
  have ns := arg_N.size.add (.const 1)
  have c1 := (((Num.const 10).add arg_N.size).add d).add hh
  have c2 := (c1.add (bits_num ((Num.const 2).mul delta))).add (bits_num ((Num.const 2).mul D))
  have c3 := (c2.add (bits_num ((Num.const 2).mul G))).add (bits_num ((Num.const 2).mul v))
  have prec := c3.add (bits_num ((Num.const 2).mul ns))
  have count := ((Num.const 20).mul d).mul
    ((hh.add ((Num.const 2).clog ((Num.const 64).mul ns))).add (.const 1))
  have cap := ((((arg_N.size.power 2).mul d).mul (d.factorial sd)).mul (prec.power 8)).mul
    ((Num.const 1).add (bits_num ((Num.const 64).mul count)))
  exact ⟨bad,G,v,prec,count,cap⟩

theorem fast : Fast input weight (fun s => output (result s)) :=
  ready.bad.fast.pair (ready.discriminant.fast.pair (ready.height.fast.pair
    (ready.precision.fast.pair (ready.count.fast.pair (ready.cap.fast.pair (.const .nil))))))

end BitYMetadata

set_option linter.hashCommand false in
#print axioms BitYMetadata.fast
