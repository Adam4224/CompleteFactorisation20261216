module

public import BitPrivateRowVerify
public import BitLiteralWindowScan
public import BitScreenArithmeticNativeGate

@[expose] public section

/-! Astra 6.2. Wire the numeric screen and row checks to the sequential
private slot. The deterministic genus trial and one reached prime descent
are the arithmetic callbacks of this layer. -/
namespace BitPrivateSlotInput
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
open PrivateWordProduct (Records)
open PrivateFactorSearchLoop (slot)
open BitDirectPrivateSlots (Input Gates Sources Trial)
set_option maxHeartbeats 650000
set_option maxRecDepth 5200

def normFailure (N a : ℕ) : Halt N :=
  let d := a.gcd N
  if h : 1<d ∧ d<N then .factor ⟨d,⟨h.1,h.2,Nat.gcd_dvd_right a N⟩⟩
  else .invalidNorm

theorem norm_failure (N a : ℕ) : normFailure N a=checkNorm N a := by
  unfold normFailure checkNorm
  have same : KalaiCompositeHalving.proper N (a.gcd N) ↔
      1<a.gcd N ∧ a.gcd N<N :=
    ⟨fun good=>⟨good.1,good.2.1⟩,fun good=>⟨good.1,good.2,Nat.gcd_dvd_right a N⟩⟩
  by_cases good : 1<a.gcd N ∧ a.gcd N<N
  · simp only [dif_pos good,dif_pos (same.mpr good)]
  · simp only [dif_neg good,dif_neg (fun yes=>good (same.mp yes))]

def slotInput {N : ℕ} (posN : 0<N) (caps : Caps) (gate : Gates N)
    (source : Sources N) (used : Counts) (a : ℕ) : Input (SlotReply N Records) := fun w=>
  if a.Coprime N then
    if pos : 0<a then
      (BitLiteralWindowScan.run posN caps gate printedOrder used (initial a pos) w).bind fun pair=>
        match pair.1 with
        | .discarded count => some (.discarded count,pair.2)
        | .stopped reason => some (.halted (.exhaustion reason),pair.2)
        | .launch count state _ =>
          if a≤N then source a state.factors count pair.2 else some (.discarded count,pair.2)
    else some (.halted .invalidNorm,w)
  else some (.halted (normFailure N a),w)

theorem slot_input {N : ℕ} (posN : 0<N) (caps : Caps) (gate : Gates N)
    (source : Sources N) (used : Counts) (a : ℕ) :
    slotInput posN caps gate source used a=BitDirectPrivateSlots.slotInput caps gate source used a := by
  funext w
  by_cases cop : a.Coprime N
  · by_cases pos : 0<a
    · simp only [slotInput,BitDirectPrivateSlots.slotInput,if_pos cop,dif_pos pos,
        BitLiteralWindowScan.run_eq]
      cases BitDirectPrivateSlots.screens caps gate printedOrder used (initial a pos) w with
      | none => rfl
      | some pair => obtain ⟨z,rest⟩ := pair; cases z <;> rfl
    · simp only [slotInput,BitDirectPrivateSlots.slotInput,if_pos cop,dif_neg pos]
  · simp only [slotInput,BitDirectPrivateSlots.slotInput,if_neg cop,norm_failure]

def sourceInput {N : ℕ} (Q r : ℕ) (single : Trial N) : Sources N := fun a fs count w=>
  (BitDirectPrivateSlots.primes single fs w).map (fun reached=>
    (BitPrivateRowVerify.verify N Q r a fs count reached.1,reached.2))

theorem source_input {N : ℕ} (Q r : ℕ) (single : Trial N) :
    sourceInput Q r single=BitDirectPrivateSlots.visitPrimes Q r single := by
  funext a fs count w
  unfold sourceInput BitDirectPrivateSlots.visitPrimes
  cases BitDirectPrivateSlots.primes single fs w with
  | none => rfl
  | some reached => simp only [Option.map_some,BitPrivateRowVerify.verify_eq]

def run {k N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (posN : 0<N)
    (Q r : ℕ) (caps : Caps) (genus : BitScreenArithmeticGenusPrefix.Trial)
    (single : Trial N) (used : Counts) (a : ℕ) : Input (SlotReply N Records) :=
  slotInput posN caps (fun j p pos=>BitScreenArithmeticNativeGate.runWithTrial rh grh k N j p pos genus)
    (sourceInput Q r single) used a

theorem run_eq {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (posN : 0<N)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) (genus : BitScreenArithmeticGenusPrefix.Trial)
    (goodGenus : BitScreenArithmeticGenusPrefix.ExactTrial genus) (single : Trial N)
    (same : ∀p w,single p w=((ReachedInternalDescentDraft.source rh grh k N (slot N p) n p Q r f xs bad).read w).map
      (fun z=>(z.1.2,z.2))) (b : ℕ) (used : Counts) (a : ℕ) :
    run (k:=k) rh grh posN Q r caps genus single used a=
      (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps b used a).read := by
  rw [run,slot_input,source_input]
  exact BitDirectPrivateSlots.slot_exact _ _ _ _ _
    (fun j p pos=>BitScreenArithmeticNativeGate.run_with_trial_agrees rh grh k N posN j p pos genus goodGenus)
    (BitDirectPrivateSlots.source_exact rh grh f xs bad C d single same) _ _

end BitPrivateSlotInput

set_option linter.hashCommand false in
#print axioms BitPrivateSlotInput.run_eq
