module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Doubling-precision square-root reconstruction in a monogenic order. -/
open Polynomial
open scoped Classical
namespace HenselCertificate

variable {R : Type*} [CommRing R]

def improve (linear target y inverse : R) := y+(target-y^2-linear*y)*inverse

def improveInverse (linear y inverse : R) := inverse*(2-(2*y+linear)*inverse)

/-- Simultaneous Newton lifting. The tracked integral root enters the
invariant only; the iteration uses the public target and the current pair. -/
theorem doublePrecision (q linear target s y b : R) (square : s^2+linear*s=target)
    (close : q ∣ s-y) (inverse : q ∣ 1-(2*y+linear)*b) :
    q^2 ∣ s-improve linear target y b ∧ q^2 ∣ 1-(2*(improve linear target y b)+linear)*(improveInverse linear (improve linear target y b) b) := by
  obtain ⟨u,hu⟩ := close
  obtain ⟨v,hv⟩ := inverse
  let y' := improve linear target y b
  have e : s-y' = q^2 * (u*(v-u*b)) := by
    dsimp only [y',improve]
    calc
      _ = (s-y)*((1-(2*y+linear)*b)-(s-y)*b) := by rw [← square]; ring
      _ = _ := by rw [hu,hv]; ring
  have c : 1-(2*y'+linear)*b = q*(v-2*(s+y+linear)*u*b^2) := by
    dsimp only [y',improve]
    calc
      _ = (1-(2*y+linear)*b)-2*(s+y+linear)*(s-y)*b^2 := by rw [← square]; ring
      _ = _ := by rw [hu,hv]; ring
  refine ⟨⟨_,e⟩,⟨(v-2*(s+y+linear)*u*b^2)^2,?_⟩⟩
  change 1-(2*y'+linear)*(improveInverse linear y' b)=_
  calc
    _ = (1-(2*y'+linear)*b)^2 := by dsimp only [improveInverse]; ring
    _ = _ := by rw [c,mul_pow]

/-- Replacing an approximation by any congruent representative, at each
round, preserves both Newton invariants. -/
theorem reducePair (q linear s y b y' b' : R) (close : q ∣ s-y) (inverse : q ∣ 1-(2*y+linear)*b)
    (ry : q ∣ y-y') (rb : q ∣ b-b') : q ∣ s-y' ∧ q ∣ 1-(2*y'+linear)*b' := by
  constructor
  · simpa only [sub_add_sub_cancel] using dvd_add close ry
  · have h := dvd_add inverse (dvd_add (dvd_mul_of_dvd_right ry (2*b)) (dvd_mul_of_dvd_right rb (2*y'+linear)))
    convert h using 1
    ring

/-- A finite precision-doubling loop, permitting coefficient reduction
after every operation. -/
def run {M : Type*} [CommMonoid M] (linear target : R) (reduce : M → R → R) : ℕ → M × R × R → M × R × R
  | 0, state => state
  | k+1, (q,y,b) =>
    let y' := improve linear target y b
    let b' := improveInverse linear y' b
    run linear target reduce k (q^2,reduce (q^2) y',reduce (q^2) b')

theorem tracks {M : Type*} [CommMonoid M] (cast : M →* R) (linear target s : R) (square : s^2+linear*s=target) (reduce : M → R → R)
    (reduces : ∀ q x, cast q ∣ x-reduce q x) (k : ℕ) (q : M) (y b : R)
    (close : cast q ∣ s-y) (inverse : cast q ∣ 1-(2*y+linear)*b) :
    let out := run linear target reduce k (q,y,b)
    out.1=q^(2^k) ∧ cast out.1 ∣ s-out.2.1 ∧ cast out.1 ∣ 1-(2*out.2.1+linear)*out.2.2 := by
  induction k generalizing q y b with
  | zero => simpa only [run,pow_zero,pow_one] using (show q=q ∧ _ from ⟨rfl,close,inverse⟩)
  | succ k ih =>
    obtain ⟨c,h⟩ := doublePrecision (cast q) linear target s y b square close inverse
    let ny := improve linear target y b
    let nb := improveInverse linear ny b
    obtain ⟨c',h'⟩ := reducePair (cast (q^2)) linear s ny nb _ _ (by simpa only [map_pow] using c) (by simpa only [map_pow] using h) (reduces _ _) (reduces _ _)
    obtain ⟨size,x1,x2⟩ := ih _ _ _ c' h'
    refine ⟨?_,x1,x2⟩
    rw [run,size,← pow_mul,pow_succ]
    rw [Nat.mul_comm 2]


def center (q x : ℤ) : ℤ := (x+q/2)%q-q/2

theorem centerCongruence (q x : ℤ) : q ∣ x-center q x := by
  refine ⟨(x+q/2)/q,?_⟩
  have h := Int.emod_add_mul_ediv (x+q/2) q
  dsimp only [center]
  omega

theorem centerExact {q x s : ℤ} (_hq : 0<q) (small : 2*|s|<q) (close : q ∣ s-x) :
    center q x=s := by
  have h := Int.ModEq.add_right (q/2) (Int.modEq_iff_dvd.mpr close)
  change (x+q/2)%q=(s+q/2)%q at h
  obtain ⟨lo,hi⟩ := abs_le.mp (le_refl |s|)
  dsimp only [center]
  rw [h,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

noncomputable def reduceOrder {g : ℤ[X]} (hg : g.Monic) (q : ℤ) (x : AdjoinRoot g) : AdjoinRoot g :=
  let c := (AdjoinRoot.powerBasisAux' hg).equivFun
  c.symm (fun i => center q (c x i))

theorem coordinateDivisibility {g : ℤ[X]} (hg : g.Monic) (q : ℤ) (x : AdjoinRoot g) :
    (q:AdjoinRoot g) ∣ x ↔ ∀ i, q ∣ (AdjoinRoot.powerBasisAux' hg).equivFun x i := by
  let c := (AdjoinRoot.powerBasisAux' hg).equivFun
  constructor
  · rintro ⟨z,rfl⟩ i
    refine ⟨c z i,?_⟩
    rw [← zsmul_eq_mul,map_smul]
    rfl
  · intro h
    choose a ha using h
    refine ⟨c.symm a,?_⟩
    apply c.injective
    rw [← zsmul_eq_mul,map_smul,LinearEquiv.apply_symm_apply]
    funext i
    exact ha i

theorem reduceOrderCongruence {g : ℤ[X]} (hg : g.Monic) (q : ℤ) (x : AdjoinRoot g) :
    (q:AdjoinRoot g) ∣ x-reduceOrder hg q x := by
  apply (coordinateDivisibility hg _ _).mpr
  intro i
  simp only [reduceOrder,map_sub,Pi.sub_apply,LinearEquiv.apply_symm_apply]
  exact centerCongruence _ _

theorem recoverOrder {g : ℤ[X]} (hg : g.Monic) (q : ℤ) (x s : AdjoinRoot g)
    (hq : 0<q) (close : (q:AdjoinRoot g) ∣ s-x)
    (small : ∀ i,2*|((AdjoinRoot.powerBasisAux' hg).equivFun s) i|<q) :
    reduceOrder hg q x=s := by
  let c := (AdjoinRoot.powerBasisAux' hg).equivFun
  apply c.injective
  change c (c.symm _) = c s
  rw [LinearEquiv.apply_symm_apply]
  funext i
  apply centerExact hq (small i)
  simpa only [map_sub,Pi.sub_apply] using (coordinateDivisibility hg _ _).mp close i

/-- Public reconstruction succeeds on the branch whose initial residue
equals the true root. All computations take place in the integer power
order; the auxiliary modulus may have no inverse modulo the input N. -/
theorem reconstruct {g : ℤ[X]} (hg : g.Monic) (linear target s : AdjoinRoot g)
    (sq : s^2+linear*s=target) (p : ℤ) (hp : 0<p) (y b : AdjoinRoot g)
    (close : (p:AdjoinRoot g) ∣ s-y) (inv : (p:AdjoinRoot g) ∣ 1-(2*y+linear)*b)
    (k : ℕ) (small : ∀ i,2*|((AdjoinRoot.powerBasisAux' hg).equivFun s) i| < p^(2^k)) :
    let out := run linear target (reduceOrder hg) k (p,y,b)
    reduceOrder hg out.1 out.2.1=s := by
  let cast := (Int.castRingHom (AdjoinRoot g)).toMonoidHom
  obtain ⟨size,acc,_⟩ := tracks cast linear target s sq (reduceOrder hg)
    (reduceOrderCongruence hg) k p y b close inv
  apply recoverOrder hg
  · rw [size]; exact pow_pos hp _
  · exact acc
  · rw [size]; exact small

#print axioms reconstruct

#print axioms tracks
end HenselCertificate
