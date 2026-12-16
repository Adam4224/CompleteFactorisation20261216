module

public import BitYFilterBool
public import BitYRetainGaussScalar

@[expose] public section

noncomputable section
namespace BitYFilter
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYSeedBuild (put curry)
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000
variable {x y ρ : T} {i j : ℕ}
open BitYArithmetic (gcdCost gcdStepCost powCost powStepCost intDivCost intMulCost)
open BitYRetainGauss (mul_limit times_run)

def fee (w : ℕ) :=
  2*powStepCost w+intDivCost w w+intMulCost w w+
    ((w+w+1)*gcdStepCost w+20)+5000*w+6000

variable {w a b : ℕ} {r d : ℤ}

theorem gcd_le (ha : a.size ≤ w) (hb : b.size ≤ w) :
    gcdCost a b ≤ fee w := by
  have h : gcdCost a b ≤ (w+w+1)*gcdStepCost w+20 := by
    unfold gcdCost gcdStepCost
    gcongr <;> omega
  unfold fee
  omega

theorem square_le (hr : r.natAbs.size+r.natAbs.size ≤ w) :
    (r^2).natAbs.size ≤ w := by
  rw [pow_two]
  exact (mul_limit le_rfl le_rfl).trans hr

theorem pow_le (hr : r.natAbs.size+r.natAbs.size ≤ w) (hw : 1 ≤ w) :
    powCost r.natAbs 2 ≤ fee w := by
  have h := square_le hr
  rw [Int.natAbs_pow] at h
  have p : powStepCost (max 1 (r.natAbs^2).size) ≤ powStepCost w := by
    unfold powStepCost
    gcongr <;> omega
  unfold powCost fee
  rw [show Nat.size 2=2 by decide]
  omega

theorem div_le (hr : r.natAbs.size ≤ w) (ha : a.size ≤ w) :
    intDivCost r.natAbs.size (a:ℤ).natAbs.size ≤ fee w := by
  rw [Int.natAbs_natCast]
  have h : intDivCost r.natAbs.size a.size ≤ intDivCost w w := by
    unfold intDivCost
    gcongr
  unfold fee
  omega

theorem two_le (hw : 2 ≤ w) : (2:ℤ).natAbs.size ≤ w := hw

theorem fee_rate {X : ℕ → Type} {f : (N : ℕ) → X N → ℕ}
    (u : BitYBackend.Rate 0 f) : BitYBackend.Rate 0 (fun N x => fee (f N x)) := by
  have c := BitYBackend.Rate.c (X:=X)
  have t := u.left (((c 159).left u).add (c 192))
  have m := u.left (((c 64).left u).add (c 60))
  have po := ((c 2).left m).add (c 77)
  have di := (t.add ((c 136).left (u.add u))).add (c 186)
  have mu := (m.add ((c 30).left (u.add u))).add (c 96)
  have gc := (((u.add u).add (c 1)).left (t.add (c 48))).add (c 20)
  exact ((((((c 2).left po).add di).add mu).add gc).add ((c 5000).left u)).add (c 6000)
end BitYFilter
#print axioms BitYFilter.fee_rate
