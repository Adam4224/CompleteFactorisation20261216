module

public import NativeSylvesterNonzero
public import NativePrintedProbeBook
public import ProbePrintedSupply

@[expose] public section

/-! Astra 6.2. Exact printed arithmetic parameters of a continued, sampled
primitive form, and the fixed support consumed by the certificate checker. -/
noncomputable section
namespace NativeProbeParameters

open NativeInitializedField NativeMixedLedger PublicFieldSquares IsDedekindDomain
open scoped NumberField Classical

variable {N n : ℕ} (P : Proposal N n)

def bad : ℤ := NativeSylvester.bad n P.f 1

def D : ℕ := (bad P).natAbs

def G : ℕ := (ProbeGlobalDiscriminant.orderDiscriminant P.beta).natAbs

def X0 : ℕ := ⌈Real.sqrt |(ProbeGlobalDiscriminant.orderDiscriminant P.beta : ℝ)|⌉₊

def H : ℕ := 2^(n+2) * (D P)^(n+2) * X0 P * (1+ProbeClassAllowance.bits (X0 P))^(n+1)

def Delta : ℕ := (G P)^2 * 8^(n+2) * (D P)^(n+2)

def V (w : ℕ) : ℕ := NativeProbeHeight.printedNormHeight P w

def precision (w : ℕ) : ℕ := ProbePrintedWindow.precision N.size (n+2) (H P) (Delta P)
  (D P) (G P) (V P w)

def keep : ℕ → Prop := NativePhysicalPrepared.keep (bad P)

abbrev Supported := @selmerGroup (𝓞 P.K) _ _ P.K _ _ _
  (ProbeMinkowskiAllowance.support (K:=P.K) (D P)) 2

abbrev Kept := @selmerGroup (𝓞 P.K) _ _ P.K _ _ _
  (PublicIdealParity.badPlaces P.K (minpoly ℤ P.beta) P.A (keep P)) 2

theorem Dpos : 0 < D P := NativeSylvesterNonzero.bad_natAbs_pos P one_ne_zero

theorem Gne : ProbeGlobalDiscriminant.orderDiscriminant P.beta ≠ 0 :=
  ProbePolynomialDiscriminant.order_discr_nonzero P.beta P.input.generator

theorem Abound (w : ℕ) : P.A.natAbs ≤ V P w := NativeProbeHeight.leading_le P w

theorem supports {c : SquareClass P.K} (hc : c ∈ Kept P) : c ∈ Supported P :=
  selmerGroup.monotone (NativeSylvesterGood.supported_bad_places P 1) hc

theorem class_count : Nat.card (Supported P) < H P := by
  have h := ProbeGlobalDiscriminant.printed_class_bound_strict P.beta (Gne P)
    (D P) (Dpos P).ne' (by rw [NativePrintedProbeBook.degreeK]; omega)
  rw [NativePrintedProbeBook.degreeK] at h
  unfold H X0
  simpa only [show n+2-1=n+1 by omega] using h

def exactBad {k : ℕ} (F : Family N k) : Family N k :=
  { F with bad := fun j => bad (F.proposal j) }

theorem family_precision {k : ℕ} (F : Family N k) (j : FieldSlot k) :
    NativePrintedProbeBook.precise (exactBad F) (fun i=>H (F.proposal i)) (fun i=>Delta (F.proposal i)) j =
      precision (F.proposal j) (NativeMixedPrepared.Family.width (N:=N) j) := rfl

theorem roots (w : ℕ) :
    let T := precision P w
    let out := ProbeRootEnumeration.roots P.f
    (∀ q : SignedCertificates.Probe P.f,
      q.p ∈ Finset.Ioc (ProbePrintedWindow.xNat T/2) (ProbePrintedWindow.xNat T) → q∈out q.p) ∧
    (∀ p, (out p).length ≤ n+2) ∧ (∀ p, (out p).Nodup) ∧ (∀ p q, q∈out p → q.p=p) := by
  intro T _out
  exact ProbeRootEnumeration.printed_root_contract P.f P.A N.size (n+2) (H P) (Delta P)
    (D P) (G P) (V P w) T rfl P.leading P.degree.le P.leading_ne_zero (Abound P w)

end NativeProbeParameters
