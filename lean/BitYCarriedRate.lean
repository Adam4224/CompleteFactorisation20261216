module

public import BitYCarriedFactors
public import BitYCarriedJoin
public import BitYCarriedWeight
public import BitYCarriedTable
public import BitYBackendRate

@[expose] public section

/-! Width and uniform time bounds from the three carried product bounds.
No dyadic rectangle hypothesis is needed for the loose bound. -/
noncomputable section
namespace BitYCarried
open BitYBackend (Cost Rate)
open BitYArithmetic (intMulCost intDivCost coeffLimit xgcdCost powStepCost)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2600000
variable {d u v : List ℕ} {k : ℕ}
variable {X : ℕ → Type} {W U : Cost X}

def span (k : ℕ) := 4*(k+2)

theorem loose (hd : d.prod ≤ 2^(k+1)) (hu : u.prod ≤ 2^(k+1)) (hv : v.prod ≤ 2^(k+1)) :
    (d++d++u++v).prod.size ≤ span k := by
  apply Nat.size_le.mpr
  rw [List.prod_append,List.prod_append,List.prod_append]
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd hd) hu) hv)
  rw [←pow_add,←pow_add,←pow_add]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by unfold span; omega)

theorem span_rate (w : Rate 0 W) : Rate 0 (fun N x=>span (W N x)) :=
  (Rate.c 4).left (w.add (Rate.c 2))

theorem factors_rate (w : Rate 0 W) : Rate 0 (fun N x=>factorsFee (W N x)) := by
  have c := Rate.c (X:=X)
  have a := (w.left (((c 100).left w).add (c 600))).add (c 250)
  have b := (w.left (a.add (c 400))).add (c 240)
  exact (b.add ((c 100).left w)).add (c 300)

theorem twos_rate (w : Rate 0 W) : Rate 0 (fun N x=>twosFee (W N x)) := by
  have c := Rate.c (X:=X)
  exact ((((c 15).left w).left w).add ((c 40).left w)).add (c 20)

theorem power_rate (w : Rate 0 W) : Rate 0 (fun N x=>powerFee (W N x)) := by
  have c := Rate.c (X:=X)
  have u := w.add (c 1)
  have s := ((c 2).left (u.left (((c 64).left u).add (c 60)))).add (c 77)
  exact (w.left s).add (c 500)

theorem product_rate (w : Rate 0 W) : Rate 0 (fun N x=>productFee (W N x)) := by
  have c := Rate.c (X:=X)
  exact (w.left (((c 64).left w).add (c 60))).add (c 420)

theorem total_rate (w : Rate 0 W) : Rate 0 (fun N x=>totalFee (W N x)) := by
  have c := Rate.c (X:=X)
  have d := (c 2).left w
  have u := ((c 64).left d).add (c 60)
  have v := (((c 300).left w).add (w.left u)).add (c 1050)
  exact (((w.left v).add (c 230)).add (d.left u)).add (c 400)

theorem times_rate (w : Rate 0 W) (u : Rate 0 U) :
    Rate 0 (fun N x=>intMulCost (W N x) (U N x)) := by
  have c := Rate.c (X:=X)
  exact ((w.left (((c 64).left u).add (c 60))).add ((c 30).left (w.add u))).add (c 96)

theorem coeff_rate (w : Rate 0 W) : Rate 0 (fun N x=>coeffLimit (W N x)) :=
  (Rate.c 1).add (((w.add w).add (Rate.c 1)).left (w.add (Rate.c 1)))

theorem gcd_rate (w : Rate 0 W) : Rate 0 (fun N x=>xgcdCost (W N x)) := by
  have c := Rate.c (X:=X)
  have l := coeff_rate w
  have a := (times_rate w l).add ((c 136).left (l.add (w.add l)))
  have b := (c 3).left (w.left (((c 159).left w).add (c 192)))
  exact (((w.add w).add (c 1)).left ((b.add ((c 2).left a)).add (c 500))).add (c 35)

theorem crt_rate (w : Rate 0 W) : Rate 0 (fun N x=>crtFee (W N x)) := by
  have c := Rate.c (X:=X)
  have l := coeff_rate w
  have m := (w.add l).add w
  have f := ((times_rate w l).add (times_rate (w.add l) w)).add (c 4)
  have s := (((c 2).left f).add ((c 121).left (m.add m))).add (c 170)
  have b := m.add (c 1)
  have a := w.add w
  have d := ((b.left (((c 159).left a).add (c 192))).add ((c 136).left (b.add a))).add (c 186)
  have p := (c 2).left (w.left (((c 64).left w).add (c 60)))
  exact (((p.add (gcd_rate w)).add s).add d).add (c 330)

theorem join_rate (w : Rate 0 W) : Rate 0 (fun N x=>joinFee (W N x)) :=
  ((crt_rate w).add (w.left (product_rate w))).add (Rate.c 750)

end BitYCarried
#print axioms BitYCarried.join_rate
#print axioms BitYCarried.loose
