module

public import BitYFlagGateNeedCode

@[expose] public section

/-! Uniform child-filter price on bounded factor lists. -/
noncomputable section
namespace BitYFlagGates
open BitXCode BitYCost BitYPre BitYPrivate
open BitXCode (index)
open BitPrivateChildrenInput (needed)
open MainInternalRecognizedSearch (ledgerExponent)
open SmallPart (Factors)
open BitYBackend (Rate Cost)
open BitYSparse (GoodReport FactorRoom)
open FifthPrintedGateWiring (Report)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {N i j k b q : ℕ} {fs : Factors} {ρ x y z t : T} {bad : ℤ}

open BitYArithmetic (intDivCost divCost divCost_le)

def needPrice (N : ℕ) :=
  let b := 3*N.size+1
  intDivCost (N.size^3+1) b +
    (5+b*(91*b+64*(b*b)+180)) + (b*b)*(159*2+192) + 406

theorem needPrice_rate (X : ℕ→Type) : Rate 0 (fun N (_ : X N)=>needPrice N) := by
  let c := Rate.c (X:=X)
  have b := ((c 3).left Rate.bits).add (c 1)
  have a := (Rate.bits.pow 3).add (c 1)
  have d := ((a.left (((c 159).left b).add (c 192))).add ((c 136).left (a.add b))).add (c 186)
  have s := b.left b
  have e := (c 5).add (b.left ((((c 91).left b).add ((c 64).left s)).add (c 180)))
  exact ((d.add e).add (s.left (c (159*2+192)))).add (c 406)

theorem price_filter (good : FactorRoom (3*N.size+1) fs)
    (hb : bad.natAbs.size≤N.size^3+1) (hq : q.size≤3*N.size+1) :
    needWork bad fs q+6≤needPrice N := by
  let b := 3*N.size+1
  obtain ⟨a,c⟩ := ledger_bound q good
  have d : intDivCost bad.natAbs.size q.size ≤ intDivCost (N.size^3+1) b := by
    unfold intDivCost
    unfold b
    gcongr
  have r : (ledgerExponent q fs).size ≤ b*b :=
    (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=ledgerExponent q fs))).trans
      (a.trans (Nat.mul_le_mul_right _ good.length))
  have div := divCost_le (d:=2) (v:=2) r le_rfl
  have w := c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ good.length) 5)
  change needWork bad fs q+6 ≤ intDivCost (N.size^3+1) b +
    (5+b*(91*b+64*(b*b)+180)) + (b*b)*(159*2+192) + 406
  unfold needWork
  unfold b at *
  omega

theorem needed_run {s : Report} (good : GoodReport (3*N.size+1) s)
    (hb : bad.natAbs.size≤N.size^3+1) (hq : q.size≤3*N.size+1) (rep : RFactors s.factors t)
    (a : Within x ρ (integer bad) i) (b : Within y ρ t j) (c : Within z ρ (num q) k) :
    Within (.app (.app (.app needCode x) y) z) ρ (.bit (needed bad s.factors q)) (i+j+k+needPrice N) := by
  rw [BitYFlagAccept.repr rep] at b
  have h := price_filter good hb hq
  exact (Within.app (.app (.app .lam a .lam) b .lam) c
    (need_body ρ bad s.factors q)).mono (by omega)

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.needed_run
