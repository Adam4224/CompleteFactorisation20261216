module

public import PrivateChronologicalLinear

@[expose] public section

/-! Astra 6.2. Exact tape output, absolute reached IDs, and order of the
streams used by the private scalar fold. -/
namespace PrivateChronologicalTrace
open PrivateChronological PrivateCanonicalProduct PrivateChronologicalLinear
open KalaiAcceptedIdeal KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open KalaiAdaptiveTranscript
open PrivateChronologicalAdaptive (Verified Bad HasBad idealLog)
set_option maxHeartbeats 5000000

def Increasing (base : ℕ) (ids : List ℕ) : Prop :=
  ids.Pairwise (· < ·) ∧ ∀i∈ids,base≤ i

theorem increasing_nil (base : ℕ) : Increasing base [] := by simp [Increasing]

theorem increasing_cons {base : ℕ} {xs : List ℕ} (h : Increasing (base+1) xs) :
    Increasing base (base::xs) := by
  refine ⟨List.pairwise_cons.mpr ⟨fun i hi=>h.2 i hi,h.1⟩,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|tail
  · exact le_rfl
  · exact (Nat.le_succ _).trans (h.2 i tail)

def WellOrdered {N : ℕ} {Payload Result : Type*} (base : ℕ) :
    PrivateChronologicalLinear.Outcome N Payload Result → Prop
  | .factor _ tested => Increasing base tested
  | .exhausted tested => Increasing base tested
  | .returned _ _ _ priv => Increasing base (priv.map Prod.fst)

theorem prepend_ordered {N b : ℕ} {Payload Result : Type*} (keep : ℕ → Option Payload)
    (row : Row N) (out : PrivateChronologicalLinear.Outcome N Payload Result)
    (h : WellOrdered (b+1) out) : WellOrdered b (prepend b keep row out) := by
  cases out <;> exact increasing_cons h

theorem continuing_order {N n : ℕ} {Payload Result State : Type*}
    (draw : State → Option PairCode × State) (I : PairCode)
    (D : Driver ℕ Payload Result n) (b : ℕ) (s : State) :
    WellOrdered b (continueRun (N:=N) draw I D b s).1 := by
  induction D generalizing b s with
  | done _ => exact increasing_nil b
  | @next n keep next ih =>
    cases rd : (draw s).1 with
    | none =>
      simp only [continueRun,rd]
      exact increasing_cons (increasing_nil _)
    | some T =>
      cases sl : step N I T with
      | factor d =>
        simp only [continueRun,rd,sl]
        exact increasing_cons (increasing_nil _)
      | accepted row =>
        simp only [continueRun,rd,sl]
        exact prepend_ordered _ _ _ (ih row.endpoint.a (b+1) (draw s).2)

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem execute_known {n : ℕ} {Payload Result State : Type*}
    (draw : State → Option PairCode × State) (D : Driver ℕ Payload Result n) (s : State)
    (I : Accepted (orderDisc u v)) (T : Fin n → Accepted (orderDisc u v))
    (start : (draw s).1=some (PairCode.ofAccepted I))
    (tape : ∀ i : Fin n,tapeAt draw i.val (draw s).2=some (PairCode.ofAccepted (T i))) :
    let virtual := idealLog D I T
    match (execute (N:=u*v) draw D s).1 with
    | .factor d tested =>
      proper (u*v) d ∧
        ((¬IsUnit (I.a:A u v) ∧ tested=[]) ∨
         (HasBad I T virtual ∧ tested.IsPrefix ((virtual.observations.map Prod.fst).map Fin.val)))
    | .exhausted _ => False
    | .returned obs kept result priv =>
      obs=virtual.observations.map (absolute 0) ∧
      kept=virtual.retained.map (absolute 0) ∧ result=virtual.result ∧
      IsUnit (I.a:A u v) ∧ ¬HasBad I T virtual ∧ (priv.map Prod.fst).Pairwise (·<·) ∧
      priv.map Prod.fst=obs.map Prod.fst ∧
      ∀ x∈priv,∃ i : Fin n,i.val=x.1 ∧ Verified I (T i) x.2 := by
  let V := idealLog D I T
  dsimp only
  have eq := execute_matches (N:=u*v) draw D s
  rw [start] at eq
  have et : (fun i : Fin n=>tapeAt draw i.val (draw s).2) =
      fun i=>some (PairCode.ofAccepted (T i)) := funext tape
  rw [et] at eq
  cases g : guard (u*v) I.a with
  | some d =>
    rw [eq]
    simp only [PrivateChronologicalAdaptive.execute,PairCode.ofAccepted,g,toAbsolute,List.map_nil]
    exact ⟨guard_proper I g,Or.inl ⟨(guard_factor g).2,trivial⟩⟩
  | none =>
    have iu := guard_succeeds.mp g
    have next := PrivateChronologicalAdaptive.continue_exact D I iu T
    rw [eq]
    have g' : guard (u*v) (PairCode.ofAccepted I).a=none := g
    simp only [PrivateChronologicalAdaptive.execute,g']
    cases e : PrivateChronologicalAdaptive.continueRun (N:=u*v)
        (PairCode.ofAccepted I) D (fun i=>some (PairCode.ofAccepted (T i))) with
    | factor d tested =>
      dsimp only at next
      rw [e] at next
      exact ⟨next.1,Or.inr ⟨next.2.1,by simpa only [Nat.zero_add] using next.2.2.map Fin.val⟩⟩
    | exhausted tested =>
      dsimp only at next
      rw [e] at next
      exact next.elim
    | returned pub priv =>
      dsimp only at next
      rw [e] at next
      obtain ⟨view,clean,seen,safe⟩ := next
      have sorted := continuing_order (N:=u*v) draw (PairCode.ofAccepted I) D 0 (draw s).2
      have hc := continue_matches (N:=u*v) draw (PairCode.ofAccepted I) D 0 (draw s).2
      rw [et,e] at hc
      rw [hc] at sorted
      have hsorted : ((priv.map (absolute 0)).map Prod.fst).Pairwise (·<·) := sorted.1
      change (pub.observations.map (absolute 0)=V.observations.map (absolute 0)) ∧
        pub.retained.map (absolute 0)=V.retained.map (absolute 0) ∧ pub.result=V.result ∧
        IsUnit (I.a:A u v) ∧ ¬HasBad I T V ∧
        ((priv.map (absolute 0)).map Prod.fst).Pairwise (·<·) ∧
        (priv.map (absolute 0)).map Prod.fst=(pub.observations.map (absolute 0)).map Prod.fst ∧
        ∀ x∈priv.map (absolute 0),∃ i : Fin n,i.val=x.1 ∧ Verified I (T i) x.2
      refine ⟨by rw [view],by rw [view],by rw [view],iu,clean,hsorted,?_,?_⟩
      · have s' := congrArg (List.map Fin.val) (seen.trans (congrArg (fun L : Log ℕ Payload Result n=>L.observations.map Prod.fst) view.symm))
        simpa only [List.map_map,absolute,Nat.zero_add,Function.comp_def] using s'
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
        exact ⟨p.1,by simp [absolute],safe p hp⟩

end PrivateChronologicalTrace

set_option linter.hashCommand false in
#print axioms PrivateChronologicalTrace.execute_known
