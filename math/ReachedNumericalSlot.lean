module

public import ReachedFiveScreenScan
public import ReachedSourceSlot

@[expose] public section

/-! Astra 6.2. All five screens, including quota stops and the selected
factor-list descent, at one numerical norm. Integrating the book at the
reached depth agrees with the actual stopped reader for every weight on
the reply. Other slots can be fixed arbitrarily. -/
noncomputable section
namespace ReachedNumericalSlot
open FairStoppedSuffix FairStoppedSuffix.Reader ReachedProductMeanDraft
open LateAddressedSlots MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
open PrivateAddressedSlots (BoundedNorm)
open PrivateWordProduct (Records)
open scoped Classical
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

abbrev SourceReader (N : ℕ) := ℕ → SmallPart.Factors → Counts → Reader (SlotReply N Records)

def after {N a : ℕ} (source : SourceReader N) : ScanResult N a → Reader (SlotReply N Records)
  | .discarded c => .done (.discarded c)
  | .stopped r => .done (.halted (.exhaustion r))
  | .launch c s _ => if a≤N then source a s.factors c else .done (.discarded c)

def run {N : ℕ} (caps : Caps) (gate : ReachedFiveScreenScan.Gate N)
    (source : SourceReader N) (used : Counts) (a : ℕ) : Reader (SlotReply N Records) :=
  if a.Coprime N then
    if p : 0<a then
      (ReachedFiveScreenScan.reached caps gate printedOrder used (initial a p)).bind (after source)
    else .done (.halted .invalidNorm)
  else .done (.halted (checkNorm N a))

variable {u v k raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : Caps)

def localReply (X : Source (u*v)) (caps : Caps) (used : Counts) (a : ℕ) (t : SlotBook k X) :=
  LateNumericPrivateDriver.attemptNat X (fun _ : Fin 1=>t) caps 0 used a

theorem at_depth (i : Fin raw) (used : Counts) (a : ℕ) :
    LateNumericPrivateDriver.attemptNat X book caps i.val used a =
      localReply X caps used a (book i) := by
  have here := fetch_known book i
  have single : fetch (fun _ : Fin 1=>book i) 0 = book i := fetch_known _ (0 : Fin 1)
  simp only [localReply,LateNumericPrivateDriver.attemptNat,here,single]

theorem actual (i : Fin raw) (a : BoundedNorm (u*v)) (used : Counts)
    (gate : ReachedFiveScreenScan.Gate (u*v))
    (source : SourceReader (u*v))
    (gates : ∀j b p (W : Report (u*v) j b → ℝ), (gate j b p).mean W =
      avg (fun z => W (LatePrivateReports.report k (u*v) j b p z)))
    (sources : ∀ b fs c, (∀ pe∈fs, 0<pe.1) → ∀ (W : SlotReply (u*v) Records → ℝ),
      (source b fs c).mean W = avg (fun z : X.Coins fs => W (ReachedSourceSlot.reply X b fs c z)))
    (pay : SlotReply (u*v) Records → ℝ) :
    (run caps gate source used a.val.val).mean pay =
      avg (fun t : SlotBook k X => pay (LateNumericPrivateDriver.attemptNat X
        (Function.update book i t) caps i.val used a.val.val)) := by
  by_cases cop : a.val.val.Coprime (u*v)
  · simp only [run,if_pos cop,dif_pos a.property,mean_bind]
    rw [ReachedFiveScreenScan.printed (LatePrivateReports.report k (u*v)) caps gate gates,
      avg_prod (fun s t => pay (LateNumericPrivateDriver.attemptNat X
        (Function.update book i (s,t)) caps i.val used a.val.val))]
    congr 1
    funext screen
    change (after source (scan caps (LatePrivateReports.reports k (u*v) screen) printedOrder used
      (initial a.val.val a.property))).mean pay = _
    have fetched (rest : SourceBook k X) :
        fetch (Function.update book i (screen,rest)) i.val = (screen,rest) :=
      (fetch_known _ i).trans (Function.update_self i _ _)
    cases h : scan caps (LatePrivateReports.reports k (u*v) screen) printedOrder used
        (initial a.val.val a.property) with
    | discarded c =>
      simp only [after,mean,LateNumericPrivateDriver.attemptNat,if_pos cop,dif_pos a.property,fetched,h]
      exact (avg_const (SourceBook k X) _).symm
    | stopped reason =>
      simp only [after,mean,LateNumericPrivateDriver.attemptNat,if_pos cop,dif_pos a.property,fetched,h]
      exact (avg_const (SourceBook k X) _).symm
    | launch c s good =>
      simp only [after,if_pos (Nat.le_of_lt_succ a.val.isLt)]
      change (source _ s.factors c).mean pay = _
      rw [sources _ _ _ (fun pe mem => (s.valid pe mem).1.pos)]
      exact (ReachedSourceSlot.launch_mean X book caps i a cop screen used c s good h pay).symm
  · simp only [run,if_neg cop,mean,LateNumericPrivateDriver.attemptNat]
    exact (avg_const (SlotBook k X) _).symm

include book in
theorem every_norm (i : Fin raw) (a : ℕ) (used : Counts)
    (gate : ReachedFiveScreenScan.Gate (u*v)) (source : SourceReader (u*v))
    (gates : ∀j b p (W : Report (u*v) j b → ℝ), (gate j b p).mean W =
      avg (fun z => W (LatePrivateReports.report k (u*v) j b p z)))
    (sources : ∀ b fs c, (∀ pe∈fs, 0<pe.1) → ∀ (W : SlotReply (u*v) Records → ℝ),
      (source b fs c).mean W = avg (fun z : X.Coins fs => W (ReachedSourceSlot.reply X b fs c z)))
    (pay : SlotReply (u*v) Records → ℝ) :
    (run caps gate source used a).mean pay =
      avg (fun t : SlotBook k X => pay (localReply X caps used a t)) := by
  by_cases pos : 0<a
  · by_cases bound : a≤u*v
    · let key : BoundedNorm (u*v) := ⟨⟨a,Nat.lt_succ_of_le bound⟩,pos⟩
      have h := actual X book caps i key used gate source gates sources pay
      change (run caps gate source used a).mean pay = _ at h
      rw [h]
      apply congrArg avg
      funext z
      rw [at_depth X (Function.update book i z) caps i,Function.update_self]
    · by_cases cop : a.Coprime (u*v)
      · simp only [run,if_pos cop,dif_pos pos,mean_bind]
        rw [ReachedFiveScreenScan.printed (LatePrivateReports.report k (u*v)) caps gate gates]
        rw [avg_prod (fun s t => pay (localReply X caps used a (s,t)))]
        apply congrArg avg
        funext screen
        change (after source (scan caps (LatePrivateReports.reports k (u*v) screen) printedOrder used
          (initial a pos))).mean pay = _
        have fetched (rest : SourceBook k X) :
            fetch (fun _ : Fin 1=>(screen,rest)) 0 = (screen,rest) := fetch_known _ (0 : Fin 1)
        have big : ¬ (0<a ∧ a≤u*v) := fun h => bound h.2
        cases h : scan caps (LatePrivateReports.reports k (u*v) screen) printedOrder used (initial a pos)
          <;> simp only [after,localReply,LateNumericPrivateDriver.attemptNat,if_pos cop,dif_pos pos,
            fetched,h,dif_neg big,if_neg bound,mean]
          <;> exact (avg_const (SourceBook k X) _).symm
      · simp only [run,localReply,LateNumericPrivateDriver.attemptNat,if_neg cop,mean]
        exact (avg_const (SlotBook k X) _).symm
  · by_cases cop : a.Coprime (u*v)
    · simp only [run,localReply,LateNumericPrivateDriver.attemptNat,if_pos cop,dif_neg pos,mean]
      exact (avg_const (SlotBook k X) _).symm
    · simp only [run,localReply,LateNumericPrivateDriver.attemptNat,if_neg cop,mean]
      exact (avg_const (SlotBook k X) _).symm

end ReachedNumericalSlot
set_option linter.hashCommand false in
#print axioms ReachedNumericalSlot.actual
