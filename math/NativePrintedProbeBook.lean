module

public import NativeMixedPrepared
public import ProbeRootEnumeration

@[expose] public section

/-! Astra 6.2. The actual initialized fields, their order discriminants and
the pre-row norm height feed the printed probe precision and finite root list. -/
noncomputable section
namespace NativePrintedProbeBook

open NativeMixedLedger NativeMixedPrepared NativeInitializedField
open Polynomial Finset
open scoped NumberField Classical

theorem degreeK {N n : ℕ} (P : Proposal N n) :
    Module.finrank ℚ P.K = n+2 := by
  exact (AdjoinRoot.powerBasis P.input.irreducibleRat.ne_zero).finrank.trans
    ((P.input.monic.natDegree_map _).trans ((NativeAdjoinedField.sameDegree _).trans P.degree))

variable {N k : ℕ} (F : Family N k)

def discriminant (j : FieldSlot k) :=
  (ProbeGlobalDiscriminant.orderDiscriminant (F.proposal j).beta).natAbs

def precise (H Dlt : FieldSlot k → ℕ) (j : FieldSlot k) :=
  ProbePrintedWindow.precision N.size (F.level j+2) (H j) (Dlt j) (F.bad j).natAbs
    (discriminant F j) (NativeMixedPrepared.Family.height F j)

def book (H Dlt : FieldSlot k → ℕ)
    (actual : ∀ j q, ∃ s ∈ ProbePopulation.trials (ProbePrintedWindow.xNat (precise F H Dlt j)) (F.level j+2),
      ProbePopulation.proposal (ProbeRootEnumeration.roots (F.proposal j).f) s = some (F.probes j q)) :
    NativeMixedPrepared.Family.ProbeBook F where
  precision := precise F H Dlt
  minimum j := (ProbePrintedWindow.precision_ge N.size (F.level j+2) (H j) (Dlt j)
    (F.bad j).natAbs (discriminant F j) (NativeMixedPrepared.Family.height F j)).1
  large j := (ProbePrintedWindow.precision_ge N.size (F.level j+2) (H j) (Dlt j)
    (F.bad j).natAbs (discriminant F j) (NativeMixedPrepared.Family.height F j)).2.2.2.2.2.2.2
  returned := actual

theorem exact_roots (H Dlt : FieldSlot k → ℕ) (j : FieldSlot k) :
    let P := F.proposal j
    let T := precise F H Dlt j
    let roots := ProbeRootEnumeration.roots P.f
    (∀ q : SignedCertificates.Probe P.f, q.p ∈ Ioc (ProbePrintedWindow.xNat T/2) (ProbePrintedWindow.xNat T) →
      q∈roots q.p) ∧ (∀ p, (roots p).length ≤ Module.finrank ℚ P.K) ∧
      (∀ p, (roots p).Nodup) ∧ (∀ p q, q∈roots p → q.p=p) := by
  intro P T roots
  rw [degreeK]
  exact ProbeRootEnumeration.printed_root_contract P.f P.A N.size (F.level j+2) (H j) (Dlt j)
    (F.bad j).natAbs (discriminant F j) (NativeMixedPrepared.Family.height F j) T rfl P.leading
    P.degree.le P.leading_ne_zero (NativeProbeHeight.leading_le P _)

end NativePrintedProbeBook
