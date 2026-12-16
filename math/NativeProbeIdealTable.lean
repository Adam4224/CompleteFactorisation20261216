module

public import NativeProbeIdealField
public import PhysicalOpenedEpoch

@[expose] public section

/-! Astra 6.2. Returned ideal capped probes for the actual ordered opened
fields. Every value names its physical prime/root address, so the table
feeds the checked continuation without a new setup hypothesis. -/
noncomputable section
namespace NativeProbeIdealTable

open PrivateVirtualUniform NativeProbeRejectionTable NativeProbeCheckedFamily
open PhysicalNativeSetup NativeInitializedField NativeMixedLedger NativeMixedPrepared
open NativeActualMixedArchive PrivateAddressedSlots SignedCertificates
open Finset
open scoped NumberField Classical BigOperators
set_option maxHeartbeats 290000
set_option maxRecDepth 17000

private theorem price_each {J : Type*} [Fintype J] {A S : J→Type*}
    [∀j,Fintype (A j)] [∀j,Nonempty (A j)]
    (draw : ∀j,A j→Option (S j)) (good : ∀j,S j→Prop)
    (debit : J→ℝ) (bound : ∀j,prob (fun a=>Bad (good j) (draw j a))≤debit j) :
    prob (fun t : ∀j,A j=>Bad (fun out=>∀j,good j (out j)) (assemble (fun j=>draw j (t j))))≤∑j,debit j :=
  (field_union draw good).trans (sum_le_sum (fun j _=>bound j))

variable {N : ℕ} (P : Pool N) (X : Context N) (xm : PhysicalRetainedLedger.admissible X)

abbrev level := NativeActualMixedArchive.level X.level P.m P.k
abbrev width (j : FieldSlot P.k) := Family.width (N:=N) j

def proposal (j : FieldSlot P.k) : Proposal N (level P X j) :=
  combinedProposal (main X xm) (Pool.aux (initializedPool P)) j

abbrev count (j : FieldSlot P.k) := NativeProbeIdealField.count (proposal P X xm j)
abbrev x (j : FieldSlot P.k) := NativeProbeIdealField.window (proposal P X xm j) (width (N:=N) P j)
abbrev cap (j : FieldSlot P.k) := NativeProbeIdealField.cap (proposal P X xm j) (width (N:=N) P j)
abbrev FieldTuple (j : FieldSlot P.k) := NativeProbeIdealField.Tuple (proposal P X xm j) (width (N:=N) P j)
abbrev FieldTape (j : FieldSlot P.k) := NativeProbeIdealField.Tape (proposal P X xm j) (width (N:=N) P j)

abbrev Tuple := ∀j : FieldSlot P.k, FieldTuple P X xm j
abbrev Tape := ∀j : FieldSlot P.k, FieldTape P X xm j

def run (t : Tape P X xm) : Option (Tuple P X xm) :=
  assemble (fun j=>NativeProbeIdealField.run (proposal P X xm j) (width (N:=N) P j) (t j))

def probes (out : Tuple P X xm) : Probes (initializedPool P) X xm where
  count := count P X xm
  draws j i := (out j i).val

def Good (out : Tuple P X xm) : Prop :=
  ∀j,NativeProbeIdealField.Good (proposal P X xm j) (width (N:=N) P j) (out j)

theorem drawn (out : Tuple P X xm) :
    PhysicalOpenedEpoch.Drawn (family (initializedPool P) X xm (probes P X xm out)) := by
  change ∀ (j : FieldSlot P.k) (i : Fin (count P X xm j)),
    ∃ s ∈ ProbePopulation.trials (x P X xm j) (level P X j+2),
      ProbePopulation.proposal (NativeProbeIdealField.roots (proposal P X xm j)) s=some (out j i).val
  intro j i
  exact NativeProbeIdealField.accepted (proposal P X xm j) (width (N:=N) P j) (out j i)

theorem separates (out : Tuple P X xm) :
    Good P X xm out ↔ PhysicalOpenedEpoch.Separates (family (initializedPool P) X xm (probes P X xm out)) :=
  Iff.rfl

def Analytic (c : ℝ) (β : FieldSlot P.k → Option ProbeExceptionalMass.Zero) : Prop :=
  ∀j,NativeProbeIdealField.Analytic (proposal P X xm j) (width (N:=N) P j) c (β j)

theorem fail_sum {c : ℝ} (hc : 0<c) {β : FieldSlot P.k → Option ProbeExceptionalMass.Zero}
    (a : Analytic P X xm c β) :
    prob (fun tape : Tape P X xm=>Bad (Good P X xm) (run P X xm tape)) ≤
      ∑ j : FieldSlot P.k, (1/(128*(N.size+1):ℝ)+(count P X xm j:ℝ)*Real.exp (-(15/32)*(N.size:ℝ)^2)) := by
  let A := FieldTape P X xm
  let S := FieldTuple P X xm
  let exec (j : FieldSlot P.k) := NativeProbeIdealField.run (proposal P X xm j) (width (N:=N) P j)
  let ok (j : FieldSlot P.k) := NativeProbeIdealField.Good (proposal P X xm j) (width (N:=N) P j)
  haveI (j : FieldSlot P.k) : Nonempty (A j) := by
    letI : Nonempty (NativeProbeIdealField.Block (proposal P X xm j) (width (N:=N) P j)) :=
      NativeProbeIdealField.blocks_live _ _
    exact inferInstance
  have first := price_each (J:=FieldSlot P.k) (A:=A) (S:=S) exec ok
    (fun j=>1/(128*(N.size+1):ℝ)+(count P X xm j:ℝ)*Real.exp (-(15/32)*(N.size:ℝ)^2))
    (fun j=>NativeProbeIdealField.bad_price (proposal P X xm j) (width (N:=N) P j) hc (a j))
  have join :
      prob (fun tape : Tape P X xm=>Bad (Good P X xm) (run P X xm tape)) =
        @prob (∀j,A j) (@Pi.instFintype (FieldSlot P.k) A
            (fun i j=>Classical.propDecidable (i=j)) _ (fun _=>inferInstance))
          (fun tape=>Bad (fun out : ∀j,S j=>∀j,ok j (out j))
            (assemble (fun j=>exec j (tape j)))) :=
    NativeProbeFiniteCoupling.sameProb _ _ _ _ (fun _=>Iff.rfl)
  rw [join]
  exact first

theorem bad_price {c : ℝ} (hc : 0<c) {β : FieldSlot P.k → Option ProbeExceptionalMass.Zero}
    (a : Analytic P X xm c β) (slots : P.k≤N.size)
    (counts : ∀ j, count P X xm j≤N.size^8) :
    prob (fun tape : Tape P X xm=>Bad (Good P X xm) (run P X xm tape)) ≤
      1/128+((N.size:ℝ)+1)*(N.size:ℝ)^8*Real.exp (-(15/32)*(N.size:ℝ)^2) := by
  let b : ℝ := N.size
  let e := Real.exp (-(15/32)*b^2)
  have epos : 0<e := Real.exp_pos _
  apply (fail_sum P X xm hc a).trans
  calc
    _ ≤ ∑ _ : FieldSlot P.k, (1/(128*(b+1))+b^8*e) := by
      apply sum_le_sum
      intro j _
      have h : (count P X xm j:ℝ)≤b^8 := by
        change _≤(N.size:ℝ)^8
        exact_mod_cast counts j
      exact add_le_add_right (mul_le_mul_of_nonneg_right h epos.le) _
    _ = ((P.k:ℝ)+1)*(1/(128*(b+1))+b^8*e) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    _ ≤ (b+1)*(1/(128*(b+1))+b^8*e) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have cs : (P.k:ℝ)≤b := by
        change _≤(N.size:ℝ)
        exact_mod_cast slots
      exact add_le_add_left cs _
    _ = _ := by
      change (b+1)*(1/(128*(b+1))+b^8*e)=1/128+(b+1)*b^8*e
      have bp : 0<b+1 := by positivity
      field_simp [bp.ne'] <;> ring

end NativeProbeIdealTable
