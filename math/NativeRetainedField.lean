module

public import NativeInitializedField
public import PrivateWordProduct
public import MainReturnedNormFactors

@[expose] public section

/-! Astra 6.2. Guarded public problems assembled from verified physical source
atoms, with positions and multiplicities kept in their numerical records. -/
noncomputable section
namespace NativeRetainedField

open Polynomial MainInternalRequestLoop MainReturnedNormFactors
open GuardedPublicDependency
open NativeInitializedField
open scoped NumberField Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {N n : ℕ} (P : Proposal N n)

def raw {I J : Type*} (atoms : Finset I) (atom : I → Atom) (keep : ℕ → Prop)
    (probes : J → SignedCertificates.Probe P.f) : RawField N P.K I J where
  atoms := atoms
  beta := P.beta
  f := P.f
  base := P.input.base
  G := P.input.G
  c := P.input.c
  A := P.A
  a := fun i => (atom i).point.1
  b := fun i => (atom i).point.2
  r := P.r
  Q := P.Q
  keep := keep
  probes := probes

theorem norm {I J : Type*} (atoms : Finset I) (atom : I → Atom) (keep : ℕ → Prop)
    (probes : J → SignedCertificates.Probe P.f) (i : I) :
    (raw P atoms atom keep probes).norm i = FieldIncidences.evaluation P.form (atom i).point :=
  P.signedNorm (atom i).point

theorem eval_atom {I J : Type*} (atoms : Finset I) (atom : I → Atom) (keep : ℕ → Prop)
    (probes : J → SignedCertificates.Probe P.f) (i : I) :
    (raw P atoms atom keep probes).atom i = FifthRationalLedger.evalAtom N P.Q P.r (atom i) := by
  simp only [raw, RawField.atom, RawField.m, FifthRationalLedger.evalAtom, Int.cast_natCast]

theorem norm_pos {a : Atom} (h : ValidNorm P.form a) : 0 < FieldIncidences.norm P.form a.point := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.1

theorem norm_record {I J : Type*} (atoms : Finset I) (atom : I → Atom) (keep : ℕ → Prop)
    (probes : J → SignedCertificates.Probe P.f) (i : I) (h : ValidNorm P.form (atom i)) :
    SmallPart.value (atom i).algebraic = ((raw P atoms atom keep probes).norm i).natAbs := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  rw [norm P]
  exact h

theorem shape {I J : Type*} (atoms : Finset I) (atom : I → Atom) (keep : ℕ → Prop)
    (probes : J → SignedCertificates.Probe P.f)
    (found : ∀ i ∈ atoms, ValidNorm P.form (atom i))
    (bigA : ∀ j, P.A.natAbs < (probes j).p)
    (bigNorm : ∀ j i, i ∈ atoms → FieldIncidences.norm P.form (atom i).point < (probes j).p) :
    (raw P atoms atom keep probes).Shape := by
  let R := raw P atoms atom keep probes
  have G : R.g = P.g := P.minpoly_beta
  have dG : R.g.natDegree = n+2 := by
    rw [G, NativeAdjoinedField.sameDegree]
    exact P.degree
  refine ⟨P.anchorEval, P.odd, P.input.generator, P.degree.trans dG.symm,
    (by rw [dG]; omega), P.input.perturb, P.leading, P.input.binary, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change R.f.scaleRoots R.A = C R.A * R.g
    rw [G]
    exact P.scaled
  · intro i hi
    exact (found i hi).1.isCoprime
  · intro i hi
    exact Int.ofNat_ne_zero.mpr (found i hi).2.1.ne'
  · intro i hi
    rw [norm P]
    exact Int.natAbs_pos.mp (norm_pos P (found i hi))
  · intro j
    exact P.probe_leading_nonzero (probes j) (bigA j)
  · intro j i hi
    exact P.probe_norm_nonzero _ (probes j) (norm_pos P (found i hi)) (bigNorm j i hi)

def problem [NeZero N] {I J : Type*} (atoms : Finset I) (atom : I → Atom) (keep : ℕ → Prop)
    (probes : J → SignedCertificates.Probe P.f) : PublicComplete.Problem N P.K I J :=
  (raw P atoms atom keep probes).problem

theorem prepared [NeZero N] {I J : Type*} (atoms : Finset I) (atom : I → Atom)
    (keep : ℕ → Prop) (probes : J → SignedCertificates.Probe P.f)
    (hq : IsUnit (P.Q : ZMod N)) (ha : IsUnit (P.A : ZMod N)) (hd : IsUnit (aeval P.m (derivative P.f)))
    (found : ∀ i ∈ atoms, ValidNorm P.form (atom i))
    (units : ∀ i ∈ atoms, IsUnit (FifthRationalLedger.evalAtom N P.Q P.r (atom i)))
    (bigA : ∀ j, P.A.natAbs < (probes j).p)
    (bigNorm : ∀ j i, i ∈ atoms → FieldIncidences.norm P.form (atom i).point < (probes j).p) :
    SelectedFieldColumns.Prepared (problem P atoms atom keep probes) := by
  let R := raw P atoms atom keep probes
  have H := shape P atoms atom keep probes found bigA bigNorm
  have hg : R.g = P.g := P.minpoly_beta
  refine ⟨H.odd, unitOrOne_spec ha, ?_, H.gen, H.degrees, H.degree, H.perturbed, H.leading,
    H.binary, H.scaled, H.primitive, H.denom, H.nonzero, ?_, ?_, H.probeA, ?_⟩
  · intro i hi
    exact unitOrOne_spec (by rw [eval_atom P]; exact units i hi)
  · change aeval ((P.A : ZMod N)*P.m) R.g = 0
    rw [hg]
    exact P.modularRoot hq ha
  · change IsUnit (aeval ((P.A : ZMod N)*P.m) (derivative R.g))
    rw [hg]
    exact P.modularDerivative ha hd
  · intro j i hi
    change (((atom i).point.1 : ℤ) : ZMod (probes j).p) -
      (((atom i).point.2 : ℤ) : ZMod (probes j).p) * (probes j).r ≠ 0
    simpa only [Int.cast_natCast] using!
      P.probe_atom_nonzero (atom i).point (probes j) (norm_pos P (found i hi)) (bigNorm j i hi)

abbrev RecordIndex (ws : PrivateWordProduct.Records) := Σ w : Fin ws.length, Fin (ws.get w).2.length

def recordAtom (ws : PrivateWordProduct.Records) (i : RecordIndex ws) : Atom := (ws.get i.1).2.get i.2

def recordMultiplicity (ws : PrivateWordProduct.Records) (i : RecordIndex ws) : ℕ := (ws.get i.1).1.2

theorem from_returned [NeZero N] {J : Type*} (ws : PrivateWordProduct.Records) (keep : ℕ → Prop)
    (probes : J → SignedCertificates.Probe P.f)
    (hq : IsUnit (P.Q : ZMod N)) (ha : IsUnit (P.A : ZMod N)) (hd : IsUnit (aeval P.m (derivative P.f)))
    (found : ∀ w ∈ ws, ∀ a ∈ w.2, ValidNorm P.form a)
    (units : PrivateWordProduct.units N P.Q P.r ws)
    (bigA : ∀ j, P.A.natAbs < (probes j).p)
    (bigNorm : ∀ j w, w ∈ ws → ∀ a ∈ w.2, FieldIncidences.norm P.form a.point < (probes j).p) :
    SelectedFieldColumns.Prepared (problem P Finset.univ (recordAtom ws) keep probes) := by
  refine prepared P Finset.univ (recordAtom ws) keep probes hq ha hd ?_ ?_ bigA ?_
  · intro i _
    exact found _ (List.get_mem _ ⟨_,i.1.isLt⟩) _ (List.get_mem _ ⟨_,i.2.isLt⟩)
  · intro i _
    exact units _ (List.get_mem _ ⟨_,i.1.isLt⟩) _ (List.get_mem _ ⟨_,i.2.isLt⟩)
  · intro j i _
    exact bigNorm j _ (List.get_mem _ ⟨_,i.1.isLt⟩) _ (List.get_mem _ ⟨_,i.2.isLt⟩)

end NativeRetainedField
