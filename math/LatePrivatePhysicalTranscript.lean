module

public import PrivateCompletedTape

@[expose] public section

/-! Astra 6.2. Original completed physical class pairs, actual shifted
absolute row numbers, their retained payloads, the public stopping
reason and every private scalar on the branch that reaches it. -/
noncomputable section
namespace LatePrivatePhysicalTranscript
open MainPrivateStoppedDriver MainPrivateScreenScan LateAddressedSlots
open LateNumericPrivateDriver KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open KalaiAdaptiveTranscript PrivateCanonicalProduct PrivateChronological
open PrivateChronologicalLinear (absolute)
open PrivateChronologicalAdaptive (HasBad Verified idealLog endPair)
open PrivateWordProduct (Records)
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

def mapped {O O' P R : Type*} {n : ℕ} (f : O→O') (l : Log O P R n) : Log O' P R n :=
  ⟨l.observations.map (fun p=>(p.1,f p.2)),l.retained,l.result⟩

theorem transport {O O' P R : Type*} {n : ℕ} (f : O→O') (D : Driver O' P R n) (seq : Fin n→O) :
    mapped f (run (pull f D) seq)=run D (f ∘ seq) := by
  induction D with
  | done _ => rfl
  | next keep step ih =>
    have h := ih (f (seq 0)) (fun i=>seq i.succ)
    have a := congrArg Log.observations h
    have b := congrArg Log.retained h
    have c := congrArg Log.result h
    simp only [pull,KalaiAdaptiveTranscript.run,mapped,List.map_cons,List.map_map,Function.comp_apply]
    congr 1
    · congr 1
      have shifted := congrArg (List.map shift) a
      simpa [mapped,List.map_map,Function.comp_def,shift] using shifted
    · exact congrArg (fun ls=>((keep (f (seq 0))).toList.map (fun p=>(0,p)))++ls.map shift) b

variable {k raw u v : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : Caps)

abbrev record (I : Classes u v) (T : Fin raw→Classes u v) :=
  recorded raw caps (tapes X book) I (KalaiCompositeAmbient.endpointClasses I T)

theorem public_log (I : Classes u v) (T : Fin raw→Classes u v) :
    mapped NormRep.norm (record X book caps I T)=
      idealLog (numeric X book caps (canonical I).norm) (canonPair I) (canonPair ∘ T) := by
  unfold record recorded idealLog
  rw [←start_exact X book caps I,transport]
  congr 1
  funext i
  simp [Function.comp_def,endPair,canonPair_class,KalaiCompositeAmbient.endpointClasses,canonPair_norm]

def execute (I : Classes u v) (T : Fin raw→Classes u v) (tail : List PairCode) :=
  (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
    (numeric X book caps (canonical I).norm) (PrivateCompletedTape.pack (canonPair I) (canonPair ∘ T) tail)).1

theorem transcript (I : Classes u v) (T : Fin raw→Classes u v) (tail : List PairCode) :
    let L:=mapped NormRep.norm (record X book caps I T)
    match execute X book caps I T tail with
    | .factor d tested => proper (u*v) d ∧
        ((¬IsUnit ((canonPair I).a : A u v) ∧ tested=[]) ∨
          (HasBad (canonPair I) (canonPair ∘ T) L ∧ tested.IsPrefix ((L.observations.map Prod.fst).map Fin.val)))
    | .exhausted _ => False
    | .returned obs kept result rows =>
        obs=L.observations.map (absolute 0) ∧ kept=L.retained.map (absolute 0) ∧ result=L.result ∧
        IsUnit ((canonPair I).a : A u v) ∧ ¬HasBad (canonPair I) (canonPair ∘ T) L ∧
        (rows.map Prod.fst).Pairwise (·<·) ∧ rows.map Prod.fst=obs.map Prod.fst ∧
        ∀ x∈rows,∃ i : Fin raw,i.val=x.1 ∧ Verified (canonPair I) (canonPair (T i)) x.2 := by
  dsimp only
  rw [public_log X book caps I T]
  have h := PrivateCompletedTape.codes I T tail
  have actual := PrivateChronologicalTrace.execute_known PrivateCompletedTape.read
    (numeric X book caps (canonical I).norm) _ (canonPair I) (canonPair ∘ T) h.1 h.2
  dsimp only at actual
  unfold execute
  cases e : (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
    (numeric X book caps (canonical I).norm) (PrivateCompletedTape.pack (canonPair I) (canonPair ∘ T) tail)).1 <;>
    (simp only [e,Function.comp_apply] at actual <;> exact actual)

end LatePrivatePhysicalTranscript
set_option linter.hashCommand false in
#print axioms LatePrivatePhysicalTranscript.transcript
