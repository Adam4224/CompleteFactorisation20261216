module

public import BitCMKummer
public import BitCMSmooth

@[expose] public section

/-! Simultaneous scaled Kummer identities away from the first three lattice multiples. -/
noncomputable section
namespace BitCMScaled
open scoped PeriodPair
set_option maxHeartbeats 1200000

private theorem cubic (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice)
    (hh : 2*z ∉ L.lattice) :
    (℘[L] z)^3 + (-L.g₂/4)*℘[L] z + (-L.g₃/4) ≠ 0 := by
  intro root
  have simple := BitCMSmooth.simple L (℘[L] z) (by linear_combination 4 * root)
  apply pow_ne_zero 2 simple
  linear_combination -16 * BitCMKummer.double L z hz hh +
    (64 * ℘[L] (2*z) + 128 * ℘[L] z) * root

private theorem sum (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice)
    (hh : 2*z ∉ L.lattice) (ht : 3*z ∉ L.lattice) :
    (℘[L] (2*z) - ℘[L] z)^2 * (℘[L] (3*z) + ℘[L] z) =
      2 * (℘[L] (2*z) + ℘[L] z) * (℘[L] (2*z) * ℘[L] z + (-L.g₂/4)) + 4*(-L.g₃/4) := by
  have hp : 2*z + z = 3*z := by ring
  have hm : 2*z + -z = z := by ring
  have hn : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  have plus := BitCMWeierstrass.addition L (2*z) z hh hz (by rwa [hp])
  have minus := BitCMWeierstrass.addition L (2*z) (-z) hh hn (by rwa [hm])
  rw [hp] at plus
  rw [hm,L.weierstrassP_neg,L.derivWeierstrassP_neg] at minus
  linear_combination (1/4 : ℂ) * plus + (1/4 : ℂ) * minus

theorem laws (L : PeriodPair) (u z : ℂ) (un : u ≠ 0) (hz : z ∉ L.lattice)
    (hh : 2*z ∉ L.lattice) (ht : 3*z ∉ L.lattice) :
    let a := (-L.g₂/4)*u^2
    let b := (-L.g₃/4)*u^3
    let x := u*℘[L] z
    let y := u*℘[L] (2*z)
    let v := u*℘[L] (3*z)
    4*(x^3+a*x+b)*y = (x^2-a)^2-8*b*x ∧
    (y-x)^2*(v+x) = 2*(y+x)*(y*x+a)+4*b ∧
    (y-x)^2*x*v = (y*x-a)^2-4*b*(y+x) ∧
    x^3+a*x+b ≠ 0 ∧ y ≠ x := by
  have nz := cubic L z hz hh
  have plus := sum L z hz hh ht
  have ne : ℘[L] (2*z) ≠ ℘[L] z := by
    intro eq
    rw [eq] at plus
    apply nz
    linear_combination (-1/4 : ℂ) * plus
  dsimp only
  refine ⟨?_,?_,?_,?_,mul_left_cancel₀ un |>.mt ne⟩
  · linear_combination u^4 * BitCMKummer.double L z hz hh
  · linear_combination u^3 * plus
  · linear_combination u^4 * BitCMKummer.triple L z hz hh ht ne
  · convert mul_ne_zero (pow_ne_zero 3 un) nz using 1
    ring

end BitCMScaled
#print axioms BitCMScaled.laws
