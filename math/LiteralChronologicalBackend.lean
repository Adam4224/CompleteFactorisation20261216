module

public import LiteralCompletedBackend

@[expose] public section

/-! Astra 6.2. Read the shared private norm once, process slots in chronological
order and use the verified sparse dependency only after a continuing log. -/
namespace LiteralChronologicalBackend
open PrivateChronological PrivateCanonicalProduct
open LiteralCompletedBackend LiteralSelectedRows LiteralSelectedSlots
open LiteralPublicFactorJoin
open NativeMixedLedger NativeFixedLedger NativeObservedArchive
open NativeSparseReady PhysicalPublicContinuation PhysicalNativeGate MainPrivatePostQuota
open MainPrivateEpochProbability MainPrivateObservedLedger KalaiAdaptiveTranscript
open KalaiAcceptedIdeal KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open PrivateChronologicalPlan PrivateChronologicalScalars PrivateChronologicalTrace
open scoped Classical BigOperators
open KalaiAdaptiveTranscript (hasSource)
set_option maxHeartbeats 10000000
set_option maxRecDepth 27000
set_option synthInstance.maxSize 8192

def remember {N raw : ℕ} {Payload Result State : Type*}
    (draw : State→Option PrivateCanonicalProduct.PairCode×State)
    (D : Driver ℕ Payload Result raw) (s : State) :
    ℕ×(PrivateChronologicalLinear.Outcome N Payload Result×State) :=
  let ticket := draw s
  match ticket.1 with
  | none => (0,(.exhausted [],ticket.2))
  | some I =>
    match PrivateChronological.guard N I.a with
    | some d => (I.a,(.factor d [],ticket.2))
    | none => (I.a,PrivateChronologicalLinear.continueRun draw I D 0 ticket.2)

theorem remember_trace {N raw : ℕ} {Payload Result State : Type*}
    (draw : State→Option PrivateCanonicalProduct.PairCode×State)
    (D : Driver ℕ Payload Result raw) (s : State) :
    (remember (N:=N) draw D s).2=PrivateChronologicalLinear.execute (N:=N) draw D s := by
  cases e : (draw s).1 with
  | none => simp [remember,PrivateChronologicalLinear.execute,e]
  | some I => cases ec : PrivateChronological.guard N I.a <;>
      simp [remember,PrivateChronologicalLinear.execute,e,ec]

theorem remember_initial {N raw : ℕ} {Payload Result State : Type*}
    (draw : State→Option PrivateCanonicalProduct.PairCode×State)
    (D : Driver ℕ Payload Result raw) (s : State) (I : PrivateCanonicalProduct.PairCode)
    (h : (draw s).1=some I) : (remember (N:=N) draw D s).1=I.a := by
  cases ec : PrivateChronological.guard N I.a <;> simp [remember,h,ec]

def verify {N : ℕ} (d : ℕ) : Option (LiteralPublicFactorJoin.Factor N) :=
  letI : Decidable (proper N d) := inferInstanceAs (Decidable (1<d ∧ d<N ∧ d∣N))
  if h : proper N d then some ⟨d,h⟩ else none

def drive {N raw k : ℕ} [NeZero N] {Payload Result State : Type*}
    (A : Archive raw k) (F : Family N k)
    (draw : State→Option PrivateCanonicalProduct.PairCode×State)
    (D : Driver ℕ Payload Result raw) (s : State) (publicBits : Unit→Option (List (ℕ×ZMod 2))) :
    Option (LiteralPublicFactorJoin.Factor N) :=
  let run := remember (N:=N) draw D s
  match run.2.1 with
  | .factor d _ => verify d
  | .exhausted _ => none
  | .returned _ _ _ rows => (publicBits ()).bind (continuePayload A F run.1 rows)

variable {u v raw k : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (idx : ℕ) (F : Family (u*v) k) (L : Hist u v raw) (w : PivotRows k)
variable (G : NativeMixedPrepared.Family.Guards F)
variable (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
variable (h : LateCertifiedMatrix.Valid idx F L w)

section Native
variable {Payload Result State : Type*}
variable (draw : State→Option PrivateCanonicalProduct.PairCode×State)
variable (D₀ : Driver ℕ Payload Result raw) (state : State)
variable {ends : Fin raw→Classes u v} (P : Plan F (ends:=ends))
variable (start : Classes u v)
variable (t : RawFibre (canonical start) (canonical ∘ ends))
variable (startCode : (draw state).1=some (PrivateCanonicalProduct.PairCode.ofAccepted (canonPair start)))
variable (rawCodes : ∀ i : Fin raw,PrivateChronologicalLinear.tapeAt draw i.val (draw state).2=
  some (PrivateCanonicalProduct.PairCode.ofAccepted (canonPair (t i).val)))
variable (visited : P.visited=(PrivateChronologicalAdaptive.idealLog D₀ (canonPair start)
  (fun i=>canonPair (t i).val)).visited)

include startCode rawCodes visited in
theorem clear_on_return {obs kept result rows}
    (ret : (PrivateChronologicalLinear.execute (N:=u*v) draw D₀ state).1=.returned obs kept result rows) :
    ¬blocked start ends P.visited t := by
  let I := canonPair start
  let V (i : Fin raw) := canonPair (t i).val
  let L₀ := PrivateChronologicalAdaptive.idealLog D₀ I V
  have seen := PrivateChronologicalTrace.execute_known draw D₀ state I V startCode rawCodes
  dsimp only at seen
  rw [ret] at seen
  obtain ⟨_,_,_,iu,clean,_,_,_⟩ := seen
  have endEq (i : Fin raw) : PrivateChronologicalAdaptive.endPair I (V i)=canonPair (ends i) := by
    dsimp only [PrivateChronologicalAdaptive.endPair,I,V]
    rw [canonPair_class,canonPair_class]
    exact congrArg canonPair (by
      simpa only [Function.comp_apply,canonical_represents] using (t i).property)
  intro deny
  rcases deny with hn|⟨i,hi,hT⟩
  · exact hn (canonPair_norm start ▸ iu)
  · have where_ : i∈L₀.visited := by
      rw [←show P.visited=L₀.visited from visited]
      exact hi
    have inL : i∈L₀.observations.map Prod.fst := List.mem_toFinset.mp where_
    apply clean ⟨i,inL,?_⟩
    change ¬IsUnit ((V i).a:ZMod (u*v)) ∨
      ¬IsUnit ((PrivateChronologicalAdaptive.endPair I (V i)).a:ZMod (u*v))
    simpa only [V,canonPair_norm,endEq] using hT

include startCode rawCodes visited in
theorem native_compare (out : Output F L)
    (coin : (LateCertifiedMatrix.native idx F G T use L w h).Tape)
    (returned : ((LateCertifiedMatrix.native idx F G T use L w h).run coin).output=some out)
    (ledgerP : P.ledger=out.ledger) (selectedP : P.rows=out.rows) (priv : P.privateRows=privateRows L)
    (source : ∀ i : Selected P, Sum.inl (P.source i)=i.val) (odd : Odd (u*v)) :
    let bits := fun _ : Unit => LatePublicSparseTape.compute idx F L w
      (LatePublicSparseTape.fairEquiv idx F L w G T use h coin)
    match (PrivateChronologicalLinear.execute (N:=u*v) draw D₀ state).1 with
    | .factor d _ => ∃ properD : proper (u*v) d,
        drive (LiteralSelectedRows.A L w) F draw D₀ state bits=some ⟨d,properD⟩
    | .exhausted _ => False
    | .returned _ _ _ _ =>
      (drive (LiteralSelectedRows.A L w) F draw D₀ state bits).isSome ↔ (fibreResult P start t).isSome := by
  intro bits
  let payload := LatePublicSparseErasure.selectedPayload (LiteralSelectedRows.D idx F L w G h) out
  have bitEq : bits ()=some payload := by
    dsimp only [bits]
    rw [LatePublicSparseTape.compute_payload idx F L w G T use h,returned]
    rfl
  have ledger := output_ledger idx F L w G h T use coin out returned
  obtain ⟨order,ids⟩ := plan_slots idx F L w G h P out ledger selectedP priv source
  have pr := PrivateChronologicalPlan.execute_checked P draw D₀ state start t startCode rawCodes visited
    (absolute (LiteralSelectedRows.A L w) (pickRows (LiteralSelectedRows.A L w) payload)) order ids
  have initial := remember_initial (N:=u*v) draw D₀ state _ startCode
  have trace := congrArg Prod.fst (remember_trace (N:=u*v) draw D₀ state)
  cases ret : (PrivateChronologicalLinear.execute (N:=u*v) draw D₀ state).1 with
  | factor d used =>
    rw [ret] at pr
    refine ⟨pr,?_⟩
    unfold drive
    dsimp only
    rw [trace,ret]
    simp only [verify,dif_pos pr]
  | exhausted used =>
    rw [ret] at pr
    exact pr
  | returned obs kept result rows =>
    rw [ret] at pr
    obtain ⟨z,fold,sign,square⟩ := pr
    have clean := clear_on_return F draw D₀ state P start t startCode rawCodes visited ret
    unfold drive
    dsimp only
    rw [trace,ret,bitEq,initial]
    dsimp only [Option.bind]
    have eq := selected_compare idx F L w G h P out ledger ledgerP selectedP odd (canonPair start).a rows
      (compareValue P.source (blocked start ends P.visited) (checkedData P start) t) z ?_ sign fold
    · change (continuePayload (LiteralSelectedRows.A L w) F (canonPair start).a rows (LatePublicSparseErasure.selectedPayload (LiteralSelectedRows.D idx F L w G h) out)).isSome = true ↔ _
      rw [eq,PublicCanonicalFactor.compare,PublicCanonicalFactor.check_some,
        fibre_result_some P start t,or_iff_right clean]
      rfl
    · rcases sign with eq|eq <;> simpa [eq] using square

end Native
end LiteralChronologicalBackend
set_option linter.hashCommand false in
#print axioms LiteralChronologicalBackend.native_compare
