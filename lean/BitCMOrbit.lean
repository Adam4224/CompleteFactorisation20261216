module

public import BitCMReduce
public import BitCMGenericMaps
public import BitCMScaled
public import BitCMHalf

@[expose] public section

/-! Four related abscissas in the complex uniformization and after specialization. -/
noncomputable section
namespace BitCMOrbit
open PeriodPair Filter BitGenusCM BitCMReduce BitCMGenericMaps
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

structure Moves (a b s x y z h : ℂ) : Prop where
  dbl : 4*(x^3+a*x+b)*y = (x^2-a)^2-8*b*x
  sum : (y-x)^2*(z+x) = 2*(y+x)*(y*x+a)+4*b
  prod : (y-x)^2*x*z = (y*x-a)^2-4*b*(y+x)
  shift : (h-s)*(x-s) = 3*s^2+a
  nz : x^3+a*x+b ≠ 0

def X (L : PeriodPair) (u z : ℂ) := u * ℘[L] z
def A (L : PeriodPair) (u : ℂ) := (-L.g₂/4)*u^2
def B (L : PeriodPair) (u : ℂ) := (-L.g₃/4)*u^3

theorem root (L : PeriodPair) (u w : ℂ) (hw : w ∉ L.lattice) (hy : ℘'[L] w = 0) :
    (X L u w)^3 + A L u * X L u w + B L u = 0 := by
  have e := L.derivWeierstrassP_sq w hw
  rw [hy] at e
  unfold X A B
  linear_combination -(u^3/4)*e

theorem moves (L : PeriodPair) {u w z : ℂ} (un : u ≠ 0)
    (hw : w ∉ L.lattice) (hy : ℘'[L] w = 0)
    (hz : z ∉ L.lattice) (hh : 2*z ∉ L.lattice) (ht : 3*z ∉ L.lattice)
    (hs : z+w ∉ L.lattice) :
    Moves (A L u) (B L u) (X L u w) (X L u z) (X L u (2*z)) (X L u (3*z)) (X L u (z+w)) := by
  obtain ⟨dbl,sum,prod,n,_⟩ := BitCMScaled.laws L u z un hz hh ht
  refine ⟨dbl,sum,prod,BitCMHalf.shift L u z w hz hw hs hy ?_,n⟩
  intro e
  apply n
  rw [e]
  exact root L u w hw hy

variable {O : ValuationSubring ℂ}
variable {a b s x y z h : ℂ} {a' b' s' x' : κ O}

def J {k : Type} [Field k] (a s x : k) := s+(3*s^2+a)/(x-s)

theorem Moves.reduce (m : Moves a b s x y z h)
    (ha : Red O a a') (hb : Red O b b') (hs : Red O s s') (hx : Red O x x')
    (four : (4:κ O) ≠ 0) (nz : x' ≠ 0) (ne : x' ≠ s') (pos : x'^3+a'*x'+b' ≠ 0)
    (diff : D a' b' x' ≠ x') :
    Red O y (D a' b' x') ∧ Red O z (T a' b' x') ∧ Red O h (J a' s' x') := by
  have cy := (Red.four O).mul (((hx.pow 3).add (ha.mul hx)).add hb)
  have yn := mul_ne_zero four pos
  have dy : Red O y (D a' b' x') := by
    have r := ((((hx.pow 2).sub ha).pow 2).sub (((Red.eight O).mul hb).mul hx)).div cy yn
    rwa [← m.dbl,mul_div_cancel_left₀ _ (cy.ne yn)] at r
  refine ⟨dy,?_,?_⟩
  · have cd := (((dy.sub hx).pow 2).mul hx)
    have dn := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr diff) : (D a' b' x' - x')^2 ≠ 0) nz
    have r := ((((dy.mul hx).sub ha).pow 2).sub (((Red.four O).mul hb).mul (dy.add hx))).div cd dn
    rwa [← m.prod,mul_div_cancel_left₀ _ (cd.ne dn)] at r
  · have r := hs.add ((((Red.three O).mul (hs.pow 2)).add ha).div (hx.sub hs) (sub_ne_zero.mpr ne))
    rwa [← m.shift,mul_div_cancel_right₀ _ ((hx.sub hs).ne (sub_ne_zero.mpr ne)),
      add_sub_cancel] at r

private theorem periodic (L : PeriodPair) {u z w : ℂ} (h : z+w ∈ L.lattice) :
    X L u z = X L u w := by
  have e := L.weierstrassP_add_coe (-w) (⟨z+w,h⟩ : L.lattice)
  change ℘[L] (-w+(z+w)) = _ at e
  rw [show -w+(z+w)=z by ring,L.weierstrassP_neg] at e
  exact congrArg (u * ·) e

private theorem double_off (L : PeriodPair) {z : ℂ}
    (ne : ℘'[L] z ≠ 0) : 2*z ∉ L.lattice := by
  intro h
  have e := L.derivWeierstrassP_add_coe (-z) (⟨2*z,h⟩ : L.lattice)
  change ℘'[L] (-z+2*z) = _ at e
  rw [show -z+2*z=z by ring,L.derivWeierstrassP_neg] at e
  apply ne
  linear_combination e / 2

theorem source (L : PeriodPair) {u w z : ℂ} (un : u ≠ 0)
    (hw : w ∉ L.lattice) (hy : ℘'[L] w = 0)
    (ha : Red O (A L u) a') (hb : Red O (B L u) b') (hs : Red O (X L u w) s')
    (hx : Red O (X L u z) x') (four : (4:κ O) ≠ 0) (nz : x' ≠ 0)
    (ne : x' ≠ s') (pos : x'^3+a'*x'+b' ≠ 0) (diff : D a' b' x' ≠ x') :
    z ∉ L.lattice ∧ 2*z ∉ L.lattice ∧ 3*z ∉ L.lattice ∧ z+w ∉ L.lattice ∧
    Red O (X L u (2*z)) (D a' b' x') ∧ Red O (X L u (3*z)) (T a' b' x') ∧
    Red O (X L u (z+w)) (J a' s' x') := by
  have hz : z ∉ L.lattice := by
    intro e
    apply hx.ne nz
    lift z to L.lattice using e
    simp [X]
  have hwz : z+w ∉ L.lattice := fun e => ne ((periodic L (u := u) e ▸ hx : Red O (X L u w) x').unique hs)
  have c := ((hx.pow 3).add (ha.mul hx)).add hb
  have hh : 2*z ∉ L.lattice :=
    double_off L fun e => c.ne pos (root L u z hz e)
  have ht : 3*z ∉ L.lattice := by
    intro h
    have eq := periodic L (u := u) (z := 2*z) (w := z) (by rwa [show 2*z+z=3*z by ring])
    have dbl := BitCMKummer.double L z hz hh
    have d : 4*(X L u z ^ 3 + A L u * X L u z + B L u) * X L u (2*z) =
        (X L u z ^ 2 - A L u)^2 - 8 * B L u * X L u z := by
      unfold X A B
      linear_combination u^4 * dbl
    have r := ((((hx.pow 2).sub ha).pow 2).sub (((Red.eight O).mul hb).mul hx)).div
      ((Red.four O).mul c) (mul_ne_zero four pos)
    rw [← d,mul_div_cancel_left₀ _ (((Red.four O).mul c).ne (mul_ne_zero four pos)),eq] at r
    exact diff (r.unique hx)
  exact ⟨hz,hh,ht,hwz,(moves L un hw hy hz hh ht hwz).reduce ha hb hs hx four nz ne pos diff⟩
end BitCMOrbit
