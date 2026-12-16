module

public import NativeProbeRootsAlgebra
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-! Astra 6.2. The native split step uses binary modular powering, monic
normalization, a gcd and its exact quotient. A successful step preserves
the actual multiset of simple linear roots. -/
noncomputable section
namespace NativeProbeSplitCore

open Polynomial NativeProbeRootsAlgebra
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

section Generic
variable {E : Type*} [Field E] [DecidableEq E]

theorem normalized_gcd_congr (g a b : E[X])
    (h : AdjoinRoot.mk g a = AdjoinRoot.mk g b) :
    normalize (EuclideanDomain.gcd g a) = normalize (EuclideanDomain.gcd g b) := by
  apply normalize_eq_normalize
  · apply EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
    have ha := EuclideanDomain.gcd_dvd_right g a
    have hab := (EuclideanDomain.gcd_dvd_left g a).trans (AdjoinRoot.mk_eq_mk.mp h)
    convert dvd_sub ha hab using 1
    ring
  · apply EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
    have hb := EuclideanDomain.gcd_dvd_right g b
    have hba := (EuclideanDomain.gcd_dvd_left g b).trans (AdjoinRoot.mk_eq_mk.mp h.symm)
    convert dvd_sub hb hba using 1
    ring

theorem gcd_nonzero_left {g a : E[X]} (gn : g≠0) : EuclideanDomain.gcd g a≠0 := by
  intro z
  have div := EuclideanDomain.gcd_dvd_left g a
  rw [z,zero_dvd_iff] at div
  exact gn div
end Generic

variable {p : ℕ} [Fact p.Prime]
abbrev R := (ZMod p)[X]

structure Linear (g : R (p:=p)) : Prop where
  monic : g.Monic
  splits : g.Splits
  separable : g.Separable

def linearStart (g : R (p:=p)) : R (p:=p) :=
  normalize (EuclideanDomain.gcd g (binaryPower g X p-X))

theorem start_formula (g : R (p:=p)) (gm : g.Monic) :
    linearStart g = normalize (linearPart g) := by
  unfold linearStart linearPart
  apply normalized_gcd_congr (E:=ZMod p)
  rw [map_sub,map_sub,map_pow,binaryPower_quotient g X gm]

theorem start_roots (g : R (p:=p)) (gm : g.Monic) (r : ZMod p) :
    IsRoot (linearStart g) r ↔ IsRoot g r := by
  rw [start_formula g gm,← dvd_iff_isRoot,dvd_normalize_iff,dvd_iff_isRoot]
  exact linearPart_roots g r

theorem start_linear (g : R (p:=p)) (gm : g.Monic) : Linear (linearStart g) := by
  have hn : linearPart g≠0 := by
    unfold linearPart
    exact gcd_nonzero_left (E:=ZMod p) gm.ne_zero
  rw [start_formula g gm]
  have frob := GaloisField.splits_zmod_X_pow_sub_X p
  have frobN : (Frob (p:=p))≠0 := X_pow_sub_X_ne_zero
    (show 1<p from (Fact.out : p.Prime).one_lt)
  have hd : normalize (linearPart g) ∣ linearPart g := normalize_dvd_iff.mpr dvd_rfl
  refine ⟨monic_normalize hn,?_,?_⟩
  · exact frob.of_dvd frobN (hd.trans (EuclideanDomain.gcd_dvd_right _ _))
  · exact (linearPart_separable g).of_dvd hd

theorem start_degree (g : R (p:=p)) (gm : g.Monic) :
    (linearStart g).natDegree≤g.natDegree := by
  rw [start_formula g gm]
  apply natDegree_le_of_dvd _ gm.ne_zero
  rw [normalize_dvd_iff]
  exact EuclideanDomain.gcd_dvd_left _ _

def firstFactor (g a : R (p:=p)) : R (p:=p) :=
  normalize (EuclideanDomain.gcd g (binaryPower g a ((p-1)/2)-1))

theorem factor_formula (g a : R (p:=p)) (gm : g.Monic) :
    firstFactor g a=normalize (splitFactor g a) := by
  unfold firstFactor splitFactor
  apply normalized_gcd_congr (E:=ZMod p)
  rw [map_sub,map_sub,map_pow,binaryPower_quotient g a gm]

def step (g a : R (p:=p)) : Option (R (p:=p) × R (p:=p)) :=
  let l := firstFactor g a
  if 0<l.natDegree ∧ l.natDegree<g.natDegree then some (l,g /ₘ l) else none

theorem step_properties (g a : R (p:=p)) (hgood : Linear g) (q r : R (p:=p))
    (done : step g a=some (q,r)) :
    Linear q ∧ Linear r ∧ q*r=g ∧ 0<q.natDegree ∧ 0<r.natDegree ∧
      q.natDegree+r.natDegree=g.natDegree := by
  let l := firstFactor g a
  change (if 0<l.natDegree ∧ l.natDegree<g.natDegree then some (l,g /ₘ l) else none)=some (q,r) at done
  split at done
  next room =>
    have eql := Option.some.inj done
    obtain ⟨hq,hr⟩ := Prod.mk.inj eql
    subst q r
    have lm : l.Monic := by
      rw [show l=normalize (splitFactor g a) from factor_formula g a hgood.monic]
      unfold splitFactor
      exact monic_normalize (gcd_nonzero_left (E:=ZMod p) hgood.monic.ne_zero)
    have ld : l∣g := by
      rw [show l=normalize (splitFactor g a) from factor_formula g a hgood.monic,normalize_dvd_iff]
      exact EuclideanDomain.gcd_dvd_left _ _
    have relation : l*(g /ₘ l)=g := by
      have h := modByMonic_add_div g l
      rwa [(modByMonic_eq_zero_iff_dvd lm).mpr ld,zero_add] at h
    have rm : (g /ₘ l).Monic := by
      have h := congrArg leadingCoeff relation
      rw [leadingCoeff_mul,lm.leadingCoeff,one_mul,hgood.monic.leadingCoeff] at h
      exact h
    have rd : g /ₘ l ∣ g := ⟨l,relation.symm.trans (mul_comm _ _)⟩
    have dr : l.natDegree+(g /ₘ l).natDegree=g.natDegree := by
      have h := congrArg natDegree relation
      rwa [lm.natDegree_mul rm] at h
    exact ⟨⟨lm,hgood.splits.of_dvd hgood.monic.ne_zero ld,hgood.separable.of_dvd ld⟩,
      ⟨rm,hgood.splits.of_dvd hgood.monic.ne_zero rd,hgood.separable.of_dvd rd⟩,
      relation,room.1,by omega,dr⟩
  next _ => cases done

theorem step_exists (g a : R (p:=p)) (gm : g.Monic)
    (proper : ¬IsUnit (splitFactor g a) ∧ ¬g∣splitFactor g a) :
    ∃ q r, step g a=some (q,r) := by
  let l := firstFactor g a
  have lm : l.Monic := by
    rw [show l=normalize (splitFactor g a) from factor_formula g a gm]
    unfold splitFactor
    exact monic_normalize (gcd_nonzero_left (E:=ZMod p) gm.ne_zero)
  have ld : l∣g := by
    rw [show l=normalize (splitFactor g a) from factor_formula g a gm,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_left _ _
  have nU : ¬IsUnit l := by
    intro u
    apply proper.1
    have u' : IsUnit (normalize (splitFactor g a)) := by
      rw [←factor_formula g a gm]
      exact u
    exact isUnit_of_dvd_unit (dvd_normalize_iff.mpr dvd_rfl) u'
  have pos : 0<l.natDegree := natDegree_pos_of_not_isUnit_of_dvd_monic gm nU ld
  have strict : l.natDegree<g.natDegree := by
    by_contra! cmp
    have same := eq_of_monic_of_dvd_of_natDegree_le lm gm ld cmp
    apply proper.2
    have gl : g ∣ l := ⟨1,by simpa using same.symm⟩
    exact gl.trans (by
      rw [show l=normalize (splitFactor g a) from factor_formula g a gm]
      exact normalize_dvd_iff.mpr (dvd_rfl : splitFactor g a ∣ splitFactor g a))
  exact ⟨l,g /ₘ l,if_pos ⟨pos,strict⟩⟩

end NativeProbeSplitCore
