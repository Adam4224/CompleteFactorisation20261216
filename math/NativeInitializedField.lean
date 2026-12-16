module

public import NativeAdjoinedField
public import GuardedPublicDependency
public import ProbePrintedWindow

@[expose] public section

/-! Astra 6.2. Instantiate the guarded public field from the printed sampled
form and its actual prime/offset data. -/
noncomputable section
namespace NativeInitializedField

open Polynomial NativeSampledPolynomial
open MainParentChildIncidences (tapeForm)
open FifthIncoming (fieldPrimes offsets)
open FifthIncomingNormalization (M)
open scoped NumberField Classical
set_option maxHeartbeats 1200000

structure Proposal (N n : ℕ) where
  Q : ℕ
  r : ℕ
  base : FieldIncidences.Form (n+2)
  tape : List (Option ℤ)
  anchor : FieldIncidences.evaluation base (r,Q) = (N:ℤ)
  binary : Irreducible (FifthWindowCase.baseForm 2 base)
  binaryMonic : (FifthWindowCase.baseForm 2 base).Monic
  binaryDegree : (FifthWindowCase.baseForm 2 base).natDegree = n+2

namespace Proposal
variable {N n : ℕ} (P : Proposal N n)

def ofMain (B : OriginalMainLocalCount.BaseFamily N n) {Q r : ℕ}
    (hQ : Q ∈ fieldPrimes (M N)) (hr : r ∈ offsets (M N)) (xs : List (Option ℤ)) : Proposal N n where
  Q := Q
  r := r
  base := OriginalMainLocalCount.fieldForm B Q r
  tape := xs
  anchor := by rw [OriginalMainLocalCount.fieldForm_at B hQ hr]; exact (B Q hQ r hr).evaluation
  binary := by rw [OriginalMainLocalCount.fieldForm_at B hQ hr]; exact (B Q hQ r hr).binary
  binaryMonic := by rw [OriginalMainLocalCount.fieldForm_at B hQ hr]; exact (B Q hQ r hr).monic
  binaryDegree := by rw [OriginalMainLocalCount.fieldForm_at B hQ hr]; exact (B Q hQ r hr).degree

abbrev form := tapeForm P.Q P.r P.base P.tape
abbrev f := ofForm P.form
abbrev A := P.form (Fin.last (n+2))

theorem odd : (P.A : ZMod 2) = 1 :=
  oddLeading _ _ _ _ rfl P.binaryMonic P.binaryDegree

theorem leading_ne_zero : P.A ≠ 0 := by
  intro z
  have h := P.odd
  change ((P.A : ℤ) : ZMod 2) = 1 at h
  rw [z, Int.cast_zero] at h
  exact zero_ne_one h

theorem leading : P.f.leadingCoeff = P.A :=
  NativeSampledPolynomial.leading _ P.leading_ne_zero

theorem degree : P.f.natDegree = n+2 :=
  natDegree_eq _ P.leading_ne_zero

def input : NativeAdjoinedField.Input where
  f := P.f
  base := ofForm P.base
  G := rational P.Q P.r
  c := free P.tape
  odd := by rw [P.leading]; exact P.odd
  binary := by change Irreducible ((ofForm P.base).map (Int.castRingHom (ZMod 2)))
               rw [map_ofForm]; exact P.binary
  perturb := perturb _ _ _ _

abbrev K := P.input.K
abbrev beta : 𝓞 P.K := P.input.beta
abbrev g := P.input.g

theorem minpoly_beta : minpoly ℤ P.beta = P.g := P.input.minpoly_beta

theorem scaled : P.f.scaleRoots P.A = C P.A * P.g := by
  rw [← P.leading]
  exact P.input.scale

theorem signedNorm (v : FieldIncidences.Point) :
    (P.f.scaleRoots (v.2:ℤ)).eval (v.1:ℤ) = FieldIncidences.evaluation P.form v :=
  homogeneousEval P.form _ _ P.degree

theorem anchorEval : (P.f.scaleRoots (P.Q:ℤ)).eval (P.r:ℤ) = (N:ℤ) :=
  (P.signedNorm (P.r,P.Q)).trans ((physicalAnchor _ _ _ _).trans P.anchor)

abbrev m := PublicAnchorGuards.point N (P.r:ℤ) (P.Q:ℤ)

theorem modularRoot (hq : IsUnit (P.Q : ZMod N)) (ha : IsUnit (P.A : ZMod N)) :
    aeval ((P.A : ZMod N) * P.m) P.g = 0 :=
  PublicAnchorGuards.scaled_anchor_root _ _ _ P.scaled P.anchorEval (by exact_mod_cast hq) ha

theorem modularDerivative (ha : IsUnit (P.A : ZMod N))
    (hd : IsUnit (aeval P.m (derivative P.f))) :
    IsUnit (aeval ((P.A : ZMod N) * P.m) (derivative P.g)) :=
  PublicAnchorGuards.scaled_derivative_unit _ _ P.scaled ha hd

theorem probe_norm_nonzero (v : FieldIncidences.Point) (q : SignedCertificates.Probe P.f)
    (hv : 0 < FieldIncidences.norm P.form v) (below : FieldIncidences.norm P.form v < q.p) :
    (((P.f.scaleRoots (v.2:ℤ)).eval (v.1:ℤ) : ℤ) : ZMod q.p) ≠ 0 := by
  rw [P.signedNorm v]
  apply PublicAnchorGuards.residue_ne_zero_of_small
  · exact Int.natAbs_pos.mp hv
  · exact below

theorem probe_atom_nonzero (v : FieldIncidences.Point) (q : SignedCertificates.Probe P.f)
    (hv : 0 < FieldIncidences.norm P.form v) (below : FieldIncidences.norm P.form v < q.p) :
    (v.1 : ZMod q.p) - (v.2 : ZMod q.p) * q.r ≠ 0 := by
  intro zero
  exact P.probe_norm_nonzero v q hv below
    (PublicAnchorGuards.atom_zero_forces_norm_zero P.f q.r (v.1:ℤ) (v.2:ℤ) q.root
      (by exact_mod_cast zero))

theorem probe_leading_nonzero (q : SignedCertificates.Probe P.f)
    (below : P.A.natAbs < q.p) : (P.A : ZMod q.p) ≠ 0 :=
  PublicAnchorGuards.residue_ne_zero_of_small _ P.leading_ne_zero below

theorem printed_probe_bounds (v : FieldIncidences.Point) {T V : ℕ} (t : 10 ≤ T)
    (height : ProbeClassAllowance.bits (2*V) ≤ T) (positive : 0 < FieldIncidences.norm P.form v)
    (normBound : FieldIncidences.norm P.form v ≤ V) (leadingBound : P.A.natAbs ≤ V)
    (q : SignedCertificates.Probe P.f) (large : ProbePrintedWindow.xNat T / 2 < q.p) :
    (P.A : ZMod q.p) ≠ 0 ∧ (v.1 : ZMod q.p) - (v.2 : ZMod q.p) * q.r ≠ 0 := by
  have bigger := (ProbePrintedWindow.smaller_than_window t height).trans large
  exact ⟨P.probe_leading_nonzero q (leadingBound.trans_lt bigger),
    P.probe_atom_nonzero v q positive (normBound.trans_lt bigger)⟩

end Proposal
end NativeInitializedField
