module

public import LiteralChronologicalBackend
public import LateNumericPrivateDriver

@[expose] public section

/-! Astra 6.2. Use the real kept-row archive, source driver and public
makePlan. The reached visit set supplied to the private fold is exact. -/
noncomputable section
namespace LiteralLateEpochComparison
open LiteralCompletedBackend LiteralChronologicalBackend LiteralSelectedRows
open NativeMixedLedger NativeFixedLedger NativeObservedArchive
open PhysicalPublicContinuation PhysicalNativeGate
open LateAddressedSlots MainPrivateStoppedDriver
open KalaiAcceptedIdeal KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open KalaiCompositeAmbient RamifiedTranslation
open KalaiAdaptiveTranscript MainPrivateObservedLedger
open PrivateChronologicalPlan
open scoped Classical
open KalaiAdaptiveTranscript (hasSource)
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option synthInstance.maxSize 8192

variable {u v raw k s : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : MainPrivateScreenScan.Caps)
variable (I : Classes u v) (ends : Fin raw→Classes u v)
abbrev observed := MainPrivateStoppedDriver.recorded raw caps (tapes X book) I ends
abbrev reference := MainPrivateStoppedDriver.start raw caps (tapes X book) I
abbrev physical := LateNumericPrivateDriver.numeric X book caps (canonical I).norm

theorem ends_are_raw (t : RawFibre (canonical I) (canonical ∘ ends)) :
    endpointClasses I (fun i=>(t i).val)=ends := by
  funext i
  simpa only [Function.comp_apply,canonical_represents] using! (t i).property

noncomputable def checkedPlan (F : Family (u*v) s) (out : Output F (observed X book caps I ends)) :
    Plan F (ends:=ends) :=
  makePlan (run_ids (reference X book caps I) (canonical ∘ ends)).2.2
    (fromObserved (reference X book caps I) ends out)

theorem actual {State : Type*} (draw : State→Option PrivateCanonicalProduct.PairCode×State)
    (state : State) (t : RawFibre (canonical I) (canonical ∘ ends))
    (startCode : (draw state).1=some (PrivateCanonicalProduct.PairCode.ofAccepted (PrivateChronological.canonPair I)))
    (rawCodes : ∀ i : Fin raw,PrivateChronologicalLinear.tapeAt draw i.val (draw state).2=
      some (PrivateCanonicalProduct.PairCode.ofAccepted (PrivateChronological.canonPair (t i).val)))
    (idx : ℕ) (F : Family (u*v) s) (w : PivotRows s) (G : NativeMixedPrepared.Family.Guards F)
    (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
    (h : LateCertifiedMatrix.Valid idx F (observed X book caps I ends) w)
    (coin : (LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).Tape)
    (out : Output F (observed X book caps I ends))
    (returned : ((LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).run coin).output=some out)
    (odd : Odd (u*v)) :
    let L := observed X book caps I ends
    let D := physical X book caps I
    let P := checkedPlan X book caps I ends F out
    let bits := fun _ : Unit => LatePublicSparseTape.compute idx F L w
      (LatePublicSparseTape.fairEquiv idx F L w G T use h coin)
    match (PrivateChronologicalLinear.execute (N:=u*v) draw D state).1 with
    | .factor d _ => ∃ hd : proper (u*v) d,
        drive (LiteralSelectedRows.A L w) F draw D state bits=some ⟨d,hd⟩
    | .exhausted _ => False
    | .returned _ _ _ _ =>
      (drive (LiteralSelectedRows.A L w) F draw D state bits).isSome ↔ (fibreResult P I t).isSome := by
  intro L D P bits
  have hist := LateNumericPrivateDriver.visited_exact X book caps I (fun i=>(t i).val)
  rw [ends_are_raw I ends t] at hist
  have visited : P.visited=(PrivateChronologicalAdaptive.idealLog D (PrivateChronological.canonPair I)
      (fun i=>PrivateChronological.canonPair (t i).val)).visited := hist
  have ids (i : Selected P) : Sum.inl (P.source i)=i.val := (hasSource L out.rows i).choose_spec.2
  have generic := native_compare idx F L w G T use h draw D state P I t startCode rawCodes visited
    out coin returned rfl rfl rfl ids odd
  dsimp only at generic
  cases e : (PrivateChronologicalLinear.execute (N:=u*v) draw D state).1 <;>
    rw [e] at generic <;> exact generic

end LiteralLateEpochComparison
set_option linter.hashCommand false in
#print axioms LiteralLateEpochComparison.actual
