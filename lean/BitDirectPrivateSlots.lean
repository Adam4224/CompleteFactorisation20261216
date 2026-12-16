module

public import BitPrivateScreenEpoch
public import BitScreenArithmeticGate

@[expose] public section

/-! Astra 6.2. Demand-driven control for the private screens and the
list of prime descents. No branching fair tree occurs in the executable
definitions. The agreement theorems use the trees as specifications. -/
namespace BitDirectPrivateSlots
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver PrivateWordProduct
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateFactorSearchLoop (slot consReturned)
open BitPrivateScreenEpoch
open scoped Classical

abbrev Input (A : Type) := List Bool → Option (A×List Bool)
abbrev Gates (N : ℕ) := ∀ j a, 0<a → Input (Report N j a)
abbrev Sources (N : ℕ) := ℕ → SmallPart.Factors → Counts → Input (SlotReply N Records)

noncomputable section
def screens {N a : ℕ} (caps : Caps) (gate : Gates N) :
    List (Fin 5) → Counts → State a → Input (ScanResult N a)
  | [],used,state,w => some (ReachedFiveScreenScan.finish caps used state,w)
  | j::js,used,state,w =>
    if used.visits j<caps.visits j then
      (gate j state.remaining state.remaining_pos w).bind fun pair=>
        let next := advance state pair.1
        let count := bumpVisit used j
        if passes N j next then screens caps gate js count next pair.2 else some (.discarded count,pair.2)
    else some (.stopped (.visit j),w)

theorem screens_exact {N a : ℕ} (caps : Caps) (gate : Gates N) (ref : ReachedFiveScreenScan.Gate N)
    (same : ∀j a p,gate j a p=(ref j a p).read) (js : List (Fin 5)) (c : Counts) (s : State a) :
    screens caps gate js c s=(ReachedFiveScreenScan.reached caps ref js c s).read := by
  induction js generalizing c s with
  | nil => rfl
  | cons j js ih =>
    funext w
    by_cases room : c.visits j<caps.visits j
    · simp only [screens,ReachedFiveScreenScan.reached,if_pos room,Reader.execute_bind,same]
      cases (ref j s.remaining s.remaining_pos).read w with
      | none => rfl
      | some pair =>
        obtain ⟨report,tail⟩ := pair
        simp only [Option.bind_some]
        split
        · exact congrFun (ih _ _) tail
        · rfl
    · simp only [screens,ReachedFiveScreenScan.reached,if_neg room,Reader.read]

def slotInput {N : ℕ} (caps : Caps) (gate : Gates N) (source : Sources N) (used : Counts) (a : ℕ) :
    Input (SlotReply N Records) := fun w=>
  if a.Coprime N then
    if pos : 0<a then
      (screens caps gate printedOrder used (initial a pos) w).bind fun pair=>
        match pair.1 with
        | .discarded c => some (.discarded c,pair.2)
        | .stopped r => some (.halted (.exhaustion r),pair.2)
        | .launch c st _ => if a≤N then source a st.factors c pair.2 else some (.discarded c,pair.2)
    else some (.halted .invalidNorm,w)
  else some (.halted (checkNorm N a),w)

theorem slot_exact {N : ℕ} (caps : Caps) (gate : Gates N) (source : Sources N)
    (g : ReachedFiveScreenScan.Gate N) (t : ReachedNumericalSlot.SourceReader N)
    (gs : ∀j a p,gate j a p=(g j a p).read) (ts : ∀a fs c,source a fs c=(t a fs c).read)
    (c : Counts) (a : ℕ) :
    slotInput caps gate source c a=(ReachedNumericalSlot.run caps g t c a).read := by
  funext w
  by_cases cop : a.Coprime N
  · by_cases pos : 0<a
    · simp only [slotInput,ReachedNumericalSlot.run,if_pos cop,dif_pos pos,Reader.execute_bind,screens_exact _ _ _ gs]
      cases (ReachedFiveScreenScan.reached caps g printedOrder c (initial a pos)).read w with
      | none => rfl
      | some pair =>
        obtain ⟨out,tail⟩ := pair
        cases out with
        | discarded _ => rfl
        | stopped _ => rfl
        | launch next st ready =>
          by_cases fit : a≤N <;> simp [ReachedNumericalSlot.after,fit,ts,Reader.read]
    · simp only [slotInput,ReachedNumericalSlot.run,if_pos cop,dif_neg pos,Reader.read]
  · simp only [slotInput,ReachedNumericalSlot.run,if_neg cop,Reader.read]

abbrev Trial (N : ℕ) := ℕ → Input (Outcome N Word)

def primes {N : ℕ} (single : Trial N) : SmallPart.Factors → Input (Outcome N Records)
  | [],w => some (.row [],w)
  | pe::ps,w =>
    (single pe.1 w).bind fun pair=>
      match pair.1 with
      | .failed => some (.failed,pair.2)
      | .factor d ok => some (.factor d ok,pair.2)
      | .row word => (primes single ps pair.2).map (fun out=>(consReturned pe word out.1,out.2))

def forget {A : Type} (out : Option ((ℝ×A)×List Bool)) := out.map (fun z=>(z.1.2,z.2))

theorem primes_exact {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ) (single : Trial N)
    (same : ∀p w,single p w=((ReachedInternalDescentDraft.source rh grh k N (slot N p) n p Q r f xs bad).read w).map
      (fun z=>(z.1.2,z.2))) (fs : SmallPart.Factors) (w : List Bool) :
    primes single fs w=forget ((ReachedPrivateMeterDraft.execute rh grh k N n Q r f xs bad C d fs).read w) := by
  induction fs generalizing w with
  | nil => rfl
  | cons pe ps ih =>
    simp only [primes,ReachedPrivateMeterDraft.execute,Reader.execute_bind,same]
    cases (ReachedInternalDescentDraft.source rh grh k N (slot N pe.1) n pe.1 Q r f xs bad).read w with
    | none => rfl
    | some val =>
      obtain ⟨⟨paid,result⟩,tail⟩ := val
      cases result with
      | failed => rfl
      | factor _ _ => rfl
      | row word =>
        simp only [Option.map_some,Option.bind_some,Reader.execute_bind,ih]
        cases h : (ReachedPrivateMeterDraft.execute rh grh k N n Q r f xs bad C d ps).read tail with
        | none => simp only [Option.map,Option.bind,h,forget]
        | some v =>
          obtain ⟨⟨cost,out⟩,rest⟩ := v
          simp only [Option.map,Option.bind,h,forget,Reader.read]

def visitPrimes {N : ℕ} (Q r : ℕ) (single : Trial N) : Sources N := fun a fs c w=>
  (primes single fs w).map (fun z=>(ReachedNativeSourceSlot.verify N Q r a fs c z.1,z.2))

theorem source_exact {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ) (single : Trial N)
    (same : ∀p w,single p w=((ReachedInternalDescentDraft.source rh grh k N (slot N p) n p Q r f xs bad).read w).map
      (fun z=>(z.1.2,z.2))) (a : ℕ) (fs : SmallPart.Factors) (c : Counts) :
    visitPrimes Q r single a fs c=(ReachedChargedPrivateSlot.readSource rh grh k N n Q r f xs bad C d a fs c).read := by
  funext w
  simp only [visitPrimes,primes_exact rh grh f xs bad C d single same,ReachedChargedPrivateSlot.readSource,Reader.execute_bind]
  cases (ReachedPrivateMeterDraft.execute rh grh k N n Q r f xs bad C d fs).read w with
  | none => rfl
  | some v => obtain ⟨⟨cost,out⟩,rest⟩ := v; rfl

theorem actual {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) (single : Trial N)
    (same : ∀p w,single p w=((ReachedInternalDescentDraft.source rh grh k N (slot N p) n p Q r f xs bad).read w).map
      (fun z=>(z.1.2,z.2))) (b : ℕ) (used : Counts) (a : ℕ) :
    slotInput caps (BitScreenArithmeticGate.gateInput rh grh k N) (visitPrimes Q r single) used a=
      (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps b used a).read :=
  slot_exact _ _ _ _ _ (fun j v p=>(BitScreenArithmeticGate.gate_agrees rh grh k N j v p).symm)
    (source_exact rh grh f xs bad C d single same) _ _

end
end BitDirectPrivateSlots
