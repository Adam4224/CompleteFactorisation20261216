module

public import BitPrivateNumberSchedule
public import BitIntegerProbeCursor
public import ReachedEveryProbeTable
public import Batteries.Tactic.OpenPrivate
import all BitSeedSelection

@[expose] public section

/-! Mount the private slot from the actual initialized field and cached
probe metadata, using the same marker as the public family. -/
namespace BitPrivateInitializedSlot

open RoughReachedSetupData (ProbeNumbers)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open LateOpenedProbePayoff (Data)
open FifthIncomingNormalization (M)
open BitSeedSelection.IntegerSchedule (mainTime)
open private mainTime_eq auxiliaryDigit_eq from BitSeedSelection
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

def cache (N : ℕ) {s : ℕ} {n : FieldSlot s → ℕ}
    (F : (i : FieldSlot s) → FieldIncidences.Form (n i+2)) (w : ℕ) : FieldSlot s → ProbeNumbers :=
  let main := BitIntegerProbeCursor.numbers N (n none) (F none) w
  let extra := List.ofFn fun j : Fin s => BitIntegerProbeCursor.numbers N (n (some j)) (F (some j)) w
  fun i => match i with
    | none => main
    | some j => extra[j.val]?.getD main

theorem cache_eq {N s : ℕ} {n : FieldSlot s → ℕ} (P : (i : FieldSlot s) → Proposal N (n i))
    (F : (i : FieldSlot s) → FieldIncidences.Form (n i+2)) (same : ∀ i, F i = (P i).form)
    (w : ℕ) (i : FieldSlot s) : cache N F w i = RoughReachedSetupData.numbers (P i) w := by
  cases i with
  | none => simpa only [cache, same] using BitIntegerProbeCursor.numbers_value (P none) w
  | some j =>
    simpa only [cache, List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some, same] using
      BitIntegerProbeCursor.numbers_value (P (some j)) w

def units (N : ℕ) (x : ℚ) : ℕ := 2^⌈x*(mainTime N:ℚ)/(83/100)⌉₊

theorem units_eq {N : ℕ} (pos : 0 < N) (x : ℚ) : units N x = LatePrivateCutoffs.units x N := by
  simp only [units, LatePrivateCutoffs.units, mainTime_eq pos]

private theorem base_rat (k : ℕ) : BitPrivateNumberSchedule.baseRat k = LatePrivateCutoffs.baseQ k := by
  rw [BitPrivateNumberSchedule.baseRat, LatePrivateCutoffs.baseQ, auxiliaryDigit_eq, LatePrivateCutoffs.digit_eq]
  rfl

def raw (k N : ℕ) : ℕ :=
  units N (BitPrivateNumberSchedule.baseRat k + BitPrivateNumberSchedule.reserve k/4 + 1077/1375)

theorem raw_eq {N : ℕ} (pos : 0 < N) (k : ℕ) : raw k N = LatePrivateCutoffs.raw k N := by
  simp only [raw, units_eq pos, base_rat, BitPrivateNumberSchedule.reserve, LateInternalCounterQuotas.reserveQ,
    LatePrivateCutoffs.raw, LatePrivateCutoffs.rawQ, LatePrivateCutoffs.zetaQ]

def counter (k N : ℕ) (i : Fin 6) : ℕ :=
  units N (BitPrivateNumberSchedule.baseRat k + BitPrivateNumberSchedule.reserve k/2 +
    (5-(i.val:ℚ))*(1077/6875))

def caps (k N columns : ℕ) : MainPrivateScreenScan.Caps :=
  ⟨fun j => counter k N ⟨j.val,by omega⟩, counter k N 5, 2^Nat.clog 2 (8*columns)⟩

theorem caps_eq {N : ℕ} (pos : 0 < N) (k columns : ℕ) :
    caps k N columns = LatePrivateCutoffs.caps k N columns := by
  simp only [caps, counter, units_eq pos, base_rat, BitPrivateNumberSchedule.reserve,
    LateInternalCounterQuotas.reserveQ, LatePrivateCutoffs.caps, LatePrivateCutoffs.counter,
    LatePrivateCutoffs.counterQ, LatePrivateCutoffs.zetaQ]

def columns (k N n m : ℕ) (a : FieldSlot N.size → ProbeNumbers) : ℕ :=
  let base := 2^BitPrivateNumberSchedule.baseBits k N
  let entry := fun j : FieldSlot N.size => (LateOpenedFamilyBudget.levels n m j+2)*base+2+
    (a j).count+(a j).bad.natAbs.size
  1+2*base+2 + (entry none+(List.ofFn fun j : Fin N.size => entry (some j)).sum)

theorem columns_eq {k N n m : ℕ} [NeZero N] (pos : 0 < N) (D : Data k N n m) (out : D.Probes)
    (a : FieldSlot N.size → ProbeNumbers) (same : ∀ i,
      a i = RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N)) :
    columns k N n m a = ReachedEveryProbeTable.pages D out := by
  have baseEq : 2^BitPrivateNumberSchedule.baseBits k N = LateAuxiliarySchedule.baseCut k N := by
    rw [BitPrivateNumberSchedule.base_bits pos, NativeLateMainSchedule.terminal]
  let F := ReachedEveryProbeTable.family D out
  have entry (i : FieldSlot N.size) : (LateOpenedFamilyBudget.levels n m i+2)*LateAuxiliarySchedule.baseCut k N+2+
      (a i).count+(a i).bad.natAbs.size =
      (F.proposal i).f.natDegree*LateAuxiliarySchedule.baseCut k N+2+F.probeCount i+(F.bad i).natAbs.size := by
    have metadata := RoughReachedSetupData.numbers_exact (D.P i) (LateUniformProbeFamily.width N)
    rw [same i, metadata.1, metadata.2.2.2.2.1]
    change _ = (D.P i).f.natDegree*LateAuxiliarySchedule.baseCut k N+2+
      LateOpenedFieldColumns.count (D.P i)+(NativeProbeParameters.bad (D.P i)).natAbs.size
    rw [(D.P i).degree]
    rfl
  simp only [columns, baseEq, List.sum_ofFn, ←Fintype.sum_option]
  change _ = LatePrivateColumnBudget.pages F k
  simp only [LatePrivateColumnBudget.pages, entry, Fintype.sum_option]

theorem bad_eq {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
    (a : FieldSlot N.size → ProbeNumbers) (same : ∀ i,
      a i = RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N)) :
    (a none).bad = (ReachedEveryProbeTable.family D out).bad none := by
  rw [same none]
  exact (RoughReachedSetupData.numbers_exact (D.P none) (LateUniformProbeFamily.width N)).1

theorem field_ready {k N n m : ℕ} [NeZero N] (D : Data k N n m) (large : 16 ≤ M N) :
    BitPrivateRecursiveInput.FieldReady k N D.z.val.1.1 D.z.val.1.2 := by
  have supported := Finset.mem_product.mp (Finset.mem_sigma.mp D.z.property).1
  exact BitPrivateRecursiveInput.field_ready supported.1 supported.2 large

open FairStoppedSuffix FairStoppedSuffix.Reader
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
open PrivateWordProduct (Records)

def mount {k N n m : ℕ} [NeZero N] (D : Data k N n m) (a : FieldSlot N.size → ProbeNumbers)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0 < N)
    (genus : BitScreenArithmeticGenusPrefix.Trial) :
    Counts → ℕ → SmallFactorStreamedTrials.Input (SlotReply N Records) :=
  let columns := columns k N n m a
  let limits := caps k N columns
  let Q := D.z.val.1.1
  let r := D.z.val.1.2
  let f := FifthSourcePairCase.fixed n Q r (D.main.base.c Q r) (D.main.base.e Q r)
  let xs := D.z.val.2
  let bad := (a none).bad
  let single := BitPrivateSinglePrime.single rh grh genus N Q r (BitPrivateNumberSchedule.top k N)
    (BitPrivateNumberSchedule.schedule k N) f xs bad
  BitPrivateSlotInput.run (k:=k) rh grh pos Q r limits genus single

theorem mount_eq {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
    (a : FieldSlot N.size → ProbeNumbers) (same : ∀i,
      a i = RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0 < N) (big : 16 ≤ M N)
    (genus : BitScreenArithmeticGenusPrefix.Trial) (law : BitScreenArithmeticGenusPrefix.ExactTrial genus)
    (C d b : ℕ) (used : Counts) (norm : ℕ) :
    mount D a rh grh pos genus used norm =
      (ReachedEveryProbeTable.slot D out rh grh C d b used norm).read := by
  have checked := BitPrivateNumberSchedule.run_eq (k:=k) rh grh pos genus law
    (D.main.base.form D.z.val.1.1 D.z.val.1.2) D.z.val.2 ((ReachedEveryProbeTable.family D out).bad none)
    C d (ReachedEveryProbeTable.caps D out) used norm b (field_ready D big)
  simpa only [mount, caps_eq pos, columns_eq pos D out a same, bad_eq D out a same,
    BitPrivateNumberSchedule.run] using! checked

end BitPrivateInitializedSlot

set_option linter.hashCommand false in
#print axioms BitPrivateInitializedSlot.mount_eq
