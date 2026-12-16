module

public import KalaiBinaryClassCursor
public import PrivateSinglePass

@[expose] public section

/-! Astra 6.2. On the actual raw shared class bits and every completed
prefix of individual draws, the fused integer driver gives the same
chronological gcd or the same public rows and private scalars as the
accepted class experiment. Equality includes every row and halt reason. -/
noncomputable section
namespace KalaiBinaryChronology
open KalaiBinaryClassCursor (Limits)
open PrivateChronologicalLinear (tapeAt)
open LateNumericPrivateDriver LateAddressedSlots MainPrivateScreenScan
open PrivateCanonicalProduct PrivateChronological RamifiedTranslation
open KalaiCompositeRow
set_option maxHeartbeats 3400000

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
variable {u v k raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : Caps) (limits : Limits)
abbrev draw := KalaiBinaryClassCursor.read rh grh (u*v) limits

def advance (p : σ→ Option α × σ) : ℕ → σ → σ
  | 0,s=>s
  | j+1,s=>advance p j (p s).2

theorem index {σ : Type*} (p : σ→Option PairCode × σ) (j : ℕ) (s : σ) :
    tapeAt p j s=(p (advance p j s)).1 := by
  induction j generalizing s with
  | zero => rfl
  | succ _ ih => exact ih (p s).2

theorem meaning (bits : List Bool) (j : ℕ)
    (ok : (tapeAt (draw (u:=u) (v:=v) rh grh limits) j bits).isSome=true) :
    ∃ c : Classes u v,tapeAt (draw (u:=u) (v:=v) rh grh limits) j bits=some (PairCode.ofAccepted (canonPair c)) := by
  simp only [index] at ok ⊢
  let p:=draw (u:=u) (v:=v) rh grh limits
  let w:=advance p j bits
  change (p w).1.isSome=true at ok
  change ∃ c : Classes u v,(p w).1=some (PairCode.ofAccepted (canonPair c))
  cases e : p w with
  | mk a rest =>
    cases a with
    | none => simp [e] at ok
    | some x =>
      obtain ⟨z,_,eq⟩:=KalaiBinaryClassCursor.canonical rh grh limits w rest x e
      exact ⟨KalaiCompositeRow.classEquiv z,congrArg some eq⟩

theorem actual (bits : List Bool)
    (finished : ∀ j : Fin (raw+1),(tapeAt (draw (u:=u) (v:=v) rh grh limits) j.val bits).isSome=true) :
    ∃ (I : Classes u v) (T : Fin raw→Classes u v),
      (PrivateSinglePass.execute (draw (u:=u) (v:=v) rh grh limits) (attemptNat X book caps) caps raw bits).1=
        LatePrivatePhysicalTranscript.execute X book caps I T [] := by
  let p:=draw (u:=u) (v:=v) rh grh limits
  choose C eq using fun j : Fin (raw+1) => meaning (u:=u) (v:=v) rh grh limits bits j.val (finished j)
  let I:=C 0
  let T : Fin raw→Classes u v := fun j=>C j.succ
  have first : (p bits).1=some (PairCode.ofAccepted (canonPair I)) := eq 0
  have tail (j : Fin raw) : tapeAt p j.val (p bits).2=some (PairCode.ofAccepted (canonPair (T j))) := eq j.succ
  refine ⟨I,T,?_⟩
  change (PrivateSinglePass.execute p _ _ _ bits).1=_
  rw [PrivateSinglePass.agrees X book caps p bits _ first]
  unfold LatePrivatePhysicalTranscript.execute
  rw [PrivateChronologicalLinear.execute_matches, PrivateChronologicalLinear.execute_matches]
  obtain ⟨a,b⟩:=PrivateCompletedTape.codes I T []
  have right (j : Fin raw) := (tail j).trans (b j).symm
  rw [first,a,show (PairCode.ofAccepted (canonPair I)).a=(canonical I).norm from canonPair_norm I]
  rw [show (fun j : Fin raw=>tapeAt p j.val (p bits).2)=_ from funext right]

end KalaiBinaryChronology
set_option linter.hashCommand false in
#print axioms KalaiBinaryChronology.actual
