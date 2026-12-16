module

public import AuxiliaryTwentyReferences

@[expose] public section

/-! Astra 6.2. The raw tagged rational numerator and its actual search
point use the same lattice height and slope as the algebraic radius. -/
noncomputable section
namespace AuxiliaryTaggedPoints
open Finset AuxiliaryPrintedProfile AuxiliaryPrintedScales Filter Real IntegerInputScales
open FifthIncoming FifthOwnRationalPopulation AuxiliaryTaggedPopulation
open AuxiliaryTwentyReferences
open scoped Topology Classical

def points (q p y M V Q r : ℕ) (s : ZMod q) :=
  RationalPointInverse.raw q Q r p V s (tagNumerators q y M V p) (keptDen V q p)

theorem physical {q p y M V Q r : ℕ} (s : ZMod q) (pp : 0<p)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) {v : ℕ×ℕ}
    (hv : v∈points q p y M V Q r s) :
    v∈childBox q (M*V) M V Q r s := by
  obtain ⟨a,b⟩ := v
  obtain ⟨ab,mem,eqn,slope⟩ := mem_filter.mp hv
  let k := PhysicalRationalHistogram.numerator Q r p (a,b)
  have eqn' : Q*a+p*k=r*b := eqn
  have kd := tagData pp mem
  have hk : (r*b-Q*a)=p*k := by rw [←eqn',Nat.add_sub_cancel_left]
  have kp := Nat.mul_pos pp kd.1
  have hb := mem_of_mem_erase (mem_of_mem_erase (mem_product.mp ab).2)
  change b∈childDenominators V at hb
  have raw : (a,b)∈RationalPointInverse.raw q Q r 1 V s {p*k} (childDenominators V) := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp ab).1,hb⟩,?_,?_,slope⟩
    · simp [PhysicalRationalHistogram.numerator,hk]
    · simpa [PhysicalRationalHistogram.numerator,hk] using eqn'
  obtain ⟨_,a_lt,cp,_⟩ := rawPointRange s hQ hr {p*k} (childDenominators V) (subset_refl _)
    (fun z hz=>mem_singleton.mp hz ▸ ⟨kd.2.1,kd.2.2.1⟩) raw
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (a_lt.trans_le (denominatorLe hb)),hb⟩,?_⟩
  change Q*a<r*b ∧ M*V≤16*(r*b-Q*a) ∧ 8*(r*b-Q*a)≤M*V ∧ _ ∧ _ ∧ _
  rw [hk]
  refine ⟨(lt_add_of_pos_right (Q*a) kp).trans_eq eqn',kd.2.1,kd.2.2.1,?_,cp,slope⟩
  apply Nat.mem_smoothNumbers'.mpr
  intro l _ ld
  have lpk := Nat.le_of_dvd kp ld
  exact Nat.lt_succ_of_le (lpk.trans ((Nat.le_mul_of_pos_left (p*k) (by decide : 0<8)).trans kd.2.2.1))

/-- A tagged point only requires roughness through its tag and smooth cofactor cutoff. -/
theorem physicalWithTag {q p y M V Q r : ℕ} (s : ZMod q) (pp : 0<p)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) {v : ℕ×ℕ}
    (hv : v∈points q p y M V Q r s) :
    v∈childBox q (max y p) M V Q r s := by
  obtain ⟨box,lo,hlo,hhi,_,cp,slope⟩ := mem_filter.mp (physical s pp hQ hr hv)
  refine mem_filter.mpr ⟨box,lo,hlo,hhi,?_,cp,slope⟩
  obtain ⟨_,mem,eqn,_⟩ := mem_filter.mp hv
  let k := PhysicalRationalHistogram.numerator Q r p v
  have eqn' : Q*v.1+p*k=r*v.2 := eqn
  have hk : r*v.2-Q*v.1=p*k := by rw [←eqn',Nat.add_sub_cancel_left]
  have kd := tagData pp mem
  change SmoothIntervals.smooth (max y p) (r*v.2-Q*v.1)
  rw [hk]
  apply Nat.mem_smoothNumbers'.mpr
  intro l lp ld
  rcases lp.dvd_mul.mp ld with tag|cofactor
  · exact Nat.lt_succ_of_le ((Nat.le_of_dvd pp tag).trans (le_max_right y p))
  · have small := Nat.mem_smoothNumbers'.mp kd.2.2.2.1 l lp cofactor
    exact Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp small).trans (le_max_left y p))

/-- A unit tag can exceed the preprocessing cutoff. Its gcd is tested directly. -/
theorem coprimeHeight {q p y M V Q r N : ℕ} (s : ZMod q) (pp : 0<p) (tag : N.Coprime p)
    (rough : ∀l : ℕ,l.Prime → l≤y → ¬l∣N) {v : ℕ×ℕ}
    (hv : v∈points q p y M V Q r s) : N.Coprime (FifthSourceIdealPair.rationalHeight Q r v) := by
  obtain ⟨_,mem,eqn,_⟩ := mem_filter.mp hv
  let k := PhysicalRationalHistogram.numerator Q r p v
  have eqn' : Q*v.1+p*k=r*v.2 := eqn
  have hk : FifthSourceIdealPair.rationalHeight Q r v=p*k := by
    change r*v.2-Q*v.1=p*k
    rw [←eqn',Nat.add_sub_cancel_left]
  have kd := tagData pp mem
  rw [hk]
  apply tag.mul_right
  by_contra h
  obtain ⟨l,lp,lN,lk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact rough l lp (Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp kd.2.2.2.1 l lp lk)) lN

theorem actual (rh : RiemannHypothesis) {R : Row} (row : R∈table) (C : ℝ) (cp : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀q p k Q r : ℕ,0<p → 0<k → k≤alphabet mainD 2048 N →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    Q∈fieldPrimes (height d N) → r∈offsets (height d N) → ∀s : ZMod q,∀v∈
    points q p (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q r s,∀l : ℝ,
    let y := childCap R N
    let X := AuxiliaryPointDensity.radius d N q Q r v/(k:ℝ)
    X/(2*(y:ℝ)^C)≤l → l≤X → 0<⌊l⌋₊ ∧ exp ((1/10^9:ℝ)*H N)≤
      ref R N q p*(SmoothRatios.Ψ y ⌊l⌋₊/(⌊l⌋₊:ℕ)) := by
  filter_upwards [combined rh row C cp] with N law
  intro q p k Q r pp kp cap cond req hQ hr s v hv l y X bot top
  exact law q p k _ Q r pp kp cap cond req hQ hr s v (physical s pp hQ hr hv) l bot top

end AuxiliaryTaggedPoints
#print axioms AuxiliaryTaggedPoints.actual
