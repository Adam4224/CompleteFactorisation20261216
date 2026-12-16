module

public import LateAddressedSlots
public import PrivateChronologicalPlan

@[expose] public section

/-! Astra 6.2. The reached limiting-slot recorder uses the numerical
norm and the number of earlier visits. Its callbacks do not require
constructing an ideal representative from its norm. -/
noncomputable section
namespace LateNumericPrivateDriver
open MainPrivateStoppedDriver MainPrivateScreenScan MainPrivateScreenReports
open LateAddressedSlots KalaiCompositeRow KalaiAdaptiveTranscript RamifiedTranslation
open PrivateWordProduct (Records)
open PrivateChronologicalAdaptive (idealLog endPair)
open PrivateCanonicalProduct KalaiCompositeHalving
open PrivateChronological (canonPair canonPair_norm canonPair_class)
open MainPrivateStoppedDriver (keep)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

variable {k raw u v : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : Caps)

def attemptNat (depth : ℕ) (used : Counts) (a : ℕ) : SlotReply (u*v) Records :=
  if a.Coprime (u*v) then
    if ha : 0<a then
      let b := fetch book depth
      match scan caps (LatePrivateReports.reports k (u*v) b.1) printedOrder used (initial a ha) with
      | .discarded c => .discarded c
      | .stopped reason => .halted (.exhaustion reason)
      | .launch c actual _ =>
        let answer : DescentReply (u*v) Records :=
          if h : 0<a ∧ a≤u*v then
            let key : PrivateAddressedSlots.BoundedNorm (u*v) := ⟨⟨a,Nat.lt_succ_of_le h.2⟩,h.1⟩
            if actual.factors=(endState k key b.1).factors then checkedReply X key b else .discarded
          else .discarded
        match answer with
        | .discarded => .discarded c
        | .completed r => .retained (bumpRow c) r
        | .factor d => .halted (.factor d)
    else .halted .invalidNorm
  else .halted (checkNorm (u*v) a)

theorem attempt_exact (history : List (NormRep u v)) (used : Counts) (e : NormRep u v) :
    attemptNat X book caps history.length used e.norm=attempt caps (tapes X book) history used e := by
  by_cases unit : IsUnit (e.norm : A u v)
  · have cop := (ZMod.isUnit_iff_coprime e.norm (u*v)).mp unit
    have pos := normPositive e unit
    simp only [attemptNat,if_pos cop,dif_pos pos,attempt,dif_pos unit,tapes]
    cases scan caps (LatePrivateReports.reports k (u*v) (fetch book history.length).1) printedOrder used (initial e.norm pos) with
    | discarded c => rfl
    | stopped r => rfl
    | launch c state proof =>
      dsimp only
      split_ifs <;> try rfl
      generalize checkedReply X _ _ = reply
      cases reply <;> rfl
  · have nc := mt (ZMod.isUnit_iff_coprime e.norm (u*v)).mpr unit
    simp [attemptNat,nc,attempt,unit]

def numericBody : (n depth : ℕ) → Counts → Driver ℕ Records (Halt (u*v)) n
  | 0,_,used => if caps.rows≤used.rows then .done .rows else .done (.exhaustion .raw)
  | n+1,depth,used =>
    if caps.rows≤used.rows then .done .rows else
      .next (fun a=>keep (attemptNat X book caps depth used a))
        (fun a=>match attemptNat X book caps depth used a with
        | .discarded c => numericBody n (depth+1) c
        | .retained c _ => numericBody n (depth+1) c
        | .halted reason => .done reason)

def numeric (I : ℕ) : Driver ℕ Records (Halt (u*v)) raw :=
  if I.Coprime (u*v) then numericBody X book caps raw 0 zeroCounts
  else .done (checkNorm (u*v) I)

def pull {O O' P R : Type*} (obs : O→O') : {n : ℕ}→Driver O' P R n→Driver O P R n
  | _,.done r => .done r
  | _,.next retain step => .next (retain ∘ obs) (fun e=>pull obs (step (obs e)))

theorem body_exact (n : ℕ) (h : List (NormRep u v)) (used : Counts) :
    pull NormRep.norm (numericBody X book caps n h.length used)=body caps (tapes X book) n h used := by
  induction n generalizing h used with
  | zero => by_cases done_ : caps.rows≤used.rows <;> simp [numericBody,body,done_,pull]
  | succ n ih =>
    by_cases done_ : caps.rows≤used.rows
    · simp [numericBody,body,done_,pull]
    · simp only [numericBody,body,if_neg done_,pull]
      congr 1
      · funext e
        exact congrArg keep (attempt_exact X book caps h used e)
      · funext e
        rw [attempt_exact X book caps h used e]
        cases attempt caps (tapes X book) h used e with
        | discarded c => exact ih (e::h) c
        | retained c _ => exact ih (e::h) c
        | halted r => rfl

theorem start_exact (I : Classes u v) :
    pull NormRep.norm (numeric X book caps (canonical I).norm)=start raw caps (tapes X book) I := by
  by_cases unit : IsUnit ((canonical I).norm : A u v)
  · have cop := (ZMod.isUnit_iff_coprime (canonical I).norm (u*v)).mp unit
    rw [numeric,if_pos cop,start,if_pos unit]
    exact body_exact X book caps raw [] zeroCounts
  · have nc := mt (ZMod.isUnit_iff_coprime (canonical I).norm (u*v)).mpr unit
    rw [numeric,if_neg nc,start,if_neg unit]
    rfl

theorem keys {O O' P R : Type*} (obs : O→O') {n : ℕ} (D : Driver O' P R n) (seq : Fin n→O) :
    ((run (pull obs D) seq).observations.map Prod.fst)=
      ((run D (obs ∘ seq)).observations.map Prod.fst) := by
  induction D with
  | done r => rfl
  | next retain step ih =>
    simp only [pull,run,List.map_cons,List.map_map,Function.comp_apply]
    congr 1
    have h := congrArg (List.map Fin.succ) (ih (obs (seq 0)) (fun i=>seq i.succ))
    simpa [List.map_map,Function.comp_def,shift] using h

theorem visited_exact (I : Classes u v) (t : Fin raw→Classes u v) :
    (recorded raw caps (tapes X book) I (KalaiCompositeAmbient.endpointClasses I t)).visited =
      (idealLog (numeric X book caps (canonical I).norm) (canonPair I) (fun i=>canonPair (t i))).visited := by
  unfold recorded idealLog Log.visited
  rw [←start_exact X book caps I,keys]
  have eq : (NormRep.norm ∘ canonical ∘ KalaiCompositeAmbient.endpointClasses I t)=
      (fun i=>(endPair (canonPair I) (canonPair (t i))).a) := by
    funext i
    simp [Function.comp_def,endPair,canonPair_class,KalaiCompositeAmbient.endpointClasses,canonPair_norm]
  rw [eq]

end LateNumericPrivateDriver
set_option linter.hashCommand false in
#print axioms LateNumericPrivateDriver.visited_exact
