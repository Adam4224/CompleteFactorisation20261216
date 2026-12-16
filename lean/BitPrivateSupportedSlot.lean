module

public import BitPrivateSinglePrime
public import BitPrivateSlotInput

@[expose] public section

/-! The launched factor list has positive prime labels. The slot therefore
uses the floor-rank proof exactly on its supported input range. -/
namespace BitPrivateSupportedSlot

open FairStoppedSuffix FairStoppedSuffix.Reader
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open PrivateFactorSearchLoop (slot)
open BitDirectPrivateSlots (Input Trial)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

private theorem primes_congr {N : ℕ} (f g : Trial N) (fs : SmallPart.Factors)
    (valid : ∀ pe ∈ fs, 0 < pe.1) (same : ∀ p, 0 < p → f p = g p) (bits : List Bool) :
    BitDirectPrivateSlots.primes f fs bits = BitDirectPrivateSlots.primes g fs bits := by
  induction fs generalizing bits with
  | nil => rfl
  | cons pe ps ih =>
    have hp := valid pe (List.mem_cons_self ..)
    have tailValid : ∀ a ∈ ps, 0 < a.1 := fun a ha => valid a (List.mem_cons_of_mem _ ha)
    simp only [BitDirectPrivateSlots.primes, same pe.1 hp]
    cases z : g pe.1 bits with
    | none => rfl
    | some pair =>
      rcases pair with ⟨out, rest⟩
      cases out with
      | failed => rfl
      | factor d proper => rfl
      | row w => simp only [Option.bind_some, ih tailValid rest]

theorem source_on {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ) (single : Trial N)
    (same : ∀ p, 0 < p → ∀ w, single p w =
      ((ReachedInternalDescentDraft.source rh grh k N (slot N p) n p Q r f xs bad).read w).map
        (fun z => (z.1.2,z.2)))
    (a : ℕ) (fs : SmallPart.Factors) (c : Counts) (valid : ∀ pe ∈ fs, 0 < pe.1) :
    BitPrivateSlotInput.sourceInput Q r single a fs c =
      (ReachedChargedPrivateSlot.readSource rh grh k N n Q r f xs bad C d a fs c).read := by
  let patched : Trial N := fun p w => if 0 < p then single p w else
    ((ReachedInternalDescentDraft.source rh grh k N (slot N p) n p Q r f xs bad).read w).map
      (fun z => (z.1.2,z.2))
  have all (p : ℕ) (w : List Bool) : patched p w =
      ((ReachedInternalDescentDraft.source rh grh k N (slot N p) n p Q r f xs bad).read w).map
        (fun z => (z.1.2,z.2)) := by
    by_cases hp : 0 < p
    · simpa only [patched, if_pos hp] using same p hp w
    · simp only [patched, if_neg hp]
  have here (p : ℕ) (hp : 0 < p) : single p = patched p := by
    funext w
    simp only [patched, if_pos hp]
  rw [BitPrivateSlotInput.source_input, ←BitDirectPrivateSlots.source_exact rh grh f xs bad C d patched all]
  funext w
  simp only [BitDirectPrivateSlots.visitPrimes, primes_congr single patched fs valid here w]

theorem slot_on {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (posN : 0 < N)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) (genus : BitScreenArithmeticGenusPrefix.Trial)
    (goodGenus : BitScreenArithmeticGenusPrefix.ExactTrial genus) (single : Trial N)
    (same : ∀ p, 0 < p → ∀ w, single p w =
      ((ReachedInternalDescentDraft.source rh grh k N (slot N p) n p Q r f xs bad).read w).map
        (fun z => (z.1.2,z.2))) (b : ℕ) (used : Counts) (a : ℕ) :
    BitPrivateSlotInput.run (k:=k) rh grh posN Q r caps genus single used a =
      (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps b used a).read := by
  let g := ReachedNativeFiveScreens.gate rh grh k N
  let native : BitDirectPrivateSlots.Gates N := fun j p pos =>
    BitScreenArithmeticNativeGate.runWithTrial rh grh k N j p pos genus
  have gates (j : Fin 5) (p : ℕ) (hp : 0 < p) : native j p hp = (g j p hp).read :=
    BitScreenArithmeticNativeGate.run_with_trial_agrees rh grh k N posN j p hp genus goodGenus
  change BitPrivateSlotInput.slotInput posN caps native (BitPrivateSlotInput.sourceInput Q r single) used a =
    (ReachedNumericalSlot.run caps g (ReachedChargedPrivateSlot.readSource rh grh k N n Q r f xs bad C d) used a).read
  rw [BitPrivateSlotInput.slot_input]
  funext w
  by_cases cop : a.Coprime N
  · by_cases pos : 0<a
    · simp only [BitDirectPrivateSlots.slotInput, ReachedNumericalSlot.run, if_pos cop, dif_pos pos,
        Reader.execute_bind, BitDirectPrivateSlots.screens_exact _ _ _ gates]
      cases (ReachedFiveScreenScan.reached caps g printedOrder used (initial a pos)).read w with
      | none => rfl
      | some pair =>
        rcases pair with ⟨out, tail⟩
        cases out with
        | discarded _ => rfl
        | stopped _ => rfl
        | launch next st done =>
          have source := source_on rh grh f xs bad C d single same a st.factors next
            (fun pe hpe => (st.valid pe hpe).1.pos)
          by_cases fit : a ≤ N <;> simp [ReachedNumericalSlot.after, fit, source, Reader.read]
    · simp only [BitDirectPrivateSlots.slotInput, ReachedNumericalSlot.run, if_pos cop, dif_neg pos, Reader.read]
  · simp only [BitDirectPrivateSlots.slotInput, ReachedNumericalSlot.run, if_neg cop, Reader.read]

theorem run_eq {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (posN : 0 < N)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) (genus : BitScreenArithmeticGenusPrefix.Trial)
    (goodGenus : BitScreenArithmeticGenusPrefix.ExactTrial genus)
    (ready : BitPrivateRecursiveInput.FieldReady k N Q r) (b : ℕ) (used : Counts) (a : ℕ) :
    BitPrivateSlotInput.run (k:=k) rh grh posN Q r caps genus
      (BitPrivateSinglePrime.single rh grh genus N Q r (BitPrivateTopInput.reference k N)
        (BitPrivateRecursiveInput.reference k N) f xs bad) used a =
      (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps b used a).read :=
  slot_on rh grh posN f xs bad C d caps genus goodGenus _
    (BitPrivateSinglePrime.single_eq rh grh genus goodGenus k N n Q r f xs bad ready posN) b used a

end BitPrivateSupportedSlot

set_option linter.hashCommand false in
#print axioms BitPrivateSupportedSlot.run_eq
