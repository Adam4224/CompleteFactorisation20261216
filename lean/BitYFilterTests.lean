module

public import BitYFilterSize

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
noncomputable def twice := (intMulCode.app (ofNatCode.app (num 2).literal)).app (index 2)
noncomputable def coef (a : T) := (ofNatCode.app (index 0)).lam.app a
noncomputable def minus (r d : T) := (intSubCode.app ((intPowCode.app r).app (num 2).literal)).app d
noncomputable def rhs := (intLeCode.app (ofNatCode.app (num 0).literal)).app (index 3)
noncomputable def tests := andT ((intLtCode.app (intNegCode.app (coef (index 3)))).app twice)
  (andT ((intLeCode.app twice).app (coef (index 3)))
  (andT ((intEqCode.app ((intMulCode.app (coef (index 3))).app (index 0))).app (minus (index 2) (index 4)))
  (andT ((intLeCode.app (coef (index 3))).app (index 0))
  (andT (impT ((intEqCode.app (coef (index 3))).app (index 0)) rhs)
    ((YPrograms.code.Nat.instDecidableCoprime.app
    ((gcdCode.app (index 3)).app (absCode.app twice))).app (absCode.app (index 0)))))))

open BitYRetainGauss (mul_limit times_run)

variable {a w : ℕ} {r d c : ℤ}

theorem tests_run (ha : a.size ≤ w) (hr : r.natAbs.size+r.natAbs.size ≤ w)
    (hd : d.natAbs.size ≤ w) (hc : c.natAbs.size ≤ w) (hw : 2 ≤ w) (hp : 0<a)
    (vv : Within (index 3) (push .nil rhs ρ) (integer r) 8) (hw2 : 2+r.natAbs.size ≤ w)
    (u : Within (index 3) ρ (num a) 8) (v : Within (index 2) ρ (integer r) 6)
    (g : Within (index 0) ρ (integer c) 2) (l : Within (index 4) ρ (integer d) 10) :
    ∃ b, Within tests ρ (.bit b) (20*fee w) := by
  have az := wrap u
  have aa : (a:ℤ).natAbs.size ≤ w := by simpa using ha
  have rr : r.natAbs.size ≤ w := by omega
  have t := times_run (two_le hw) rr (cast (Within.literal (y:=num 2))) v
  have one := lt_run (neg az) t
  have two := le_run t az
  have three := eq_run (times_run aa hc az g) (sub (square v) l)
  have four := le_run az g
  have zeroI := cast (Within.literal (y:=num 0) (ρ:=push .nil rhs ρ))
  have five := imp_run (y:=rhs) (eq_run az g) (le_run zeroI vv)
  have six := BitYGuarded.coprime (BitYGuarded.gcd u (abs_run t)) (abs_run g)
  have all := and_run one (and_run two (and_run three (and_run four (and_run five six))))
  have tw := mul_limit (two_le hw) rr
  have ac := mul_limit aa hc
  have sq := square_le hr
  have df := diff_size (r^2) d
  have na : (-(a:ℤ)).natAbs.size ≤ w := by simpa using ha
  have po := pow_le hr (by omega)
  have g1 := gcd_le ha (show ((2:ℤ)*r).natAbs.size ≤ w from (mul_limit (show (2:ℤ).natAbs.size ≤ 2 by decide) (le_refl r.natAbs.size)).trans hw2)
  have g2 := gcd_le ((Nat.size_le_size (Nat.gcd_le_left ((2:ℤ)*r).natAbs hp)).trans ha) hc
  have z : (↑(0:ℕ):ℤ).natAbs.size = 0 := by decide
  exact ⟨_,all.mono (by unfold cmpFee; unfold fee at *; omega)⟩
end BitYFilter
#print axioms BitYFilter.tests_run
