module

public import PrivateChronological
public import KalaiAdaptiveTranscript

@[expose] public section

/-! Astra 6.2. An actual adaptive private driver with exact calls to the
oriented reducer. Only the completed endpoint norm reaches the public
driver. The current class block is requested after the previous public
step and no later block is requested after a factor or exhaustion. -/
namespace PrivateChronologicalAdaptive
open PrivateChronological PrivateCanonicalProduct KalaiAcceptedIdeal
open KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open KalaiAdaptiveTranscript
set_option maxHeartbeats 5000000

inductive Outcome (N : ℕ) (Payload Result : Type*) (n : ℕ) where
  | factor (d : ℕ) (tested : List (Fin n))
  | exhausted (tested : List (Fin n))
  | returned («public» : Log ℕ Payload Result n) (privateRows : List (Fin n × Row N))

def prepend {N n : ℕ} {Payload Result : Type*} (keep : ℕ → Option Payload)
    (row : Row N) : Outcome N Payload Result n → Outcome N Payload Result (n+1)
  | .factor d tested => .factor d (0::tested.map Fin.succ)
  | .exhausted tested => .exhausted (0::tested.map Fin.succ)
  | .returned pub priv =>
    let obs := row.endpoint.a
    .returned ⟨(0,obs)::pub.observations.map shift,
      ((keep obs).toList.map (fun data=>(0,data)))++pub.retained.map shift,pub.result⟩
      ((0,row)::priv.map shift)

def continueRun {N : ℕ} {Payload Result : Type*} (I : PairCode) :
    {n : ℕ} → Driver ℕ Payload Result n → (Fin n → Option PairCode) → Outcome N Payload Result n
  | _,.done out,_ => .returned ⟨[],[],out⟩ []
  | _,.next keep next,tape =>
    match tape 0 with
    | none => .exhausted [0]
    | some T =>
      match step N I T with
      | .factor d => .factor d [0]
      | .accepted row =>
        prepend keep row (continueRun I (next row.endpoint.a) (fun i=>tape i.succ))

def execute (N : ℕ) {Payload Result : Type*} {n : ℕ}
    (D : Driver ℕ Payload Result n) (start : Option PairCode) (tape : Fin n → Option PairCode) :
    Outcome N Payload Result n :=
  match start with
  | none => .exhausted []
  | some I =>
    match guard N I.a with
    | some d => .factor d []
    | none => continueRun I D tape

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

noncomputable def endPair (I T : Accepted (orderDisc u v)) :=
  canonPair (I.classOf*T.classOf^2)

def Bad (I T : Accepted (orderDisc u v)) : Prop :=
  ¬IsUnit (T.a:A u v) ∨ ¬IsUnit ((endPair I T).a:A u v)

def Verified (I T : Accepted (orderDisc u v)) (row : Row (u*v)) : Prop :=
  row.endpoint=PairCode.ofAccepted (endPair I T) ∧ ¬Bad I T ∧
    ∃ r : RowReduction (normRep I) (normRep (endPair I T)) T.classOf,
      r.T=normRep T ∧ r.value=row.scalar

theorem step_spec (I T : Accepted (orderDisc u v)) (iu : IsUnit (I.a:A u v)) :
    match step (u*v) (PairCode.ofAccepted I) (PairCode.ofAccepted T) with
    | .factor d => proper (u*v) d ∧ Bad I T
    | .accepted row => Verified I T row := by
  have h := step_exact I T iu
  dsimp only at h
  cases ste : step (u*v) (PairCode.ofAccepted I) (PairCode.ofAccepted T) with
  | factor d =>
    rw [ste] at h
    exact ⟨h.1,h.2.elim (fun e=>Or.inl (guard_factor e).2) (fun e=>Or.inr (guard_factor e.2).2)⟩
  | accepted row =>
    rw [ste] at h
    have tn : guard (u*v) T.a=none := by
      cases e : guard (u*v) T.a with
      | none => rfl
      | some d =>
        exfalso
        have eq : step (u*v) (PairCode.ofAccepted I) (PairCode.ofAccepted T)=.factor d := by
          simp only [step,stepCore,PairCode.ofAccepted,e]
        rw [eq] at ste
        contradiction
    exact ⟨h.1,by rintro (q|q); exact q (guard_succeeds.mp tn); exact q h.2.1,h.2.2⟩

def HasBad {n : ℕ} {Payload Result : Type*} (I : Accepted (orderDisc u v))
    (T : Fin n → Accepted (orderDisc u v)) (L : Log ℕ Payload Result n) : Prop :=
  ∃i, i∈L.observations.map Prod.fst ∧ Bad I (T i)

noncomputable def idealLog {n : ℕ} {Payload Result : Type*}
    (D : Driver ℕ Payload Result n) (I : Accepted (orderDisc u v))
    (T : Fin n → Accepted (orderDisc u v)) : Log ℕ Payload Result n :=
  KalaiAdaptiveTranscript.run D (fun i=>(endPair I (T i)).a)

theorem continue_exact {n : ℕ} {Payload Result : Type*}
    (D : Driver ℕ Payload Result n) (I : Accepted (orderDisc u v)) (iu : IsUnit (I.a:A u v))
    (T : Fin n → Accepted (orderDisc u v)) :
    let virtual := idealLog D I T
    match continueRun (PairCode.ofAccepted I) D (fun i=>some (PairCode.ofAccepted (T i))) with
    | .factor d tested =>
      proper (u*v) d ∧ HasBad I T virtual ∧ tested.IsPrefix (virtual.observations.map Prod.fst)
    | .exhausted _ => False
    | .returned pub priv =>
      pub=virtual ∧ ¬HasBad I T virtual ∧
      priv.map Prod.fst=virtual.observations.map Prod.fst ∧
      ∀c∈priv,Verified I (T c.1) c.2 := by
  induction D with
  | done result =>
    simp [continueRun,idealLog,KalaiAdaptiveTranscript.run,HasBad]
  | @next n keep next ih =>
    cases se : step (u*v) (PairCode.ofAccepted I) (PairCode.ofAccepted (T 0)) with
    | factor d =>
      have facts := step_spec I (T 0) iu
      rw [se] at facts
      simp only [continueRun,se]
      refine ⟨facts.1,⟨0,?_ ,facts.2⟩,?_⟩
      · simp [idealLog,KalaiAdaptiveTranscript.run]
      · exact ⟨_,rfl⟩
    | accepted row =>
      have vr := step_spec I (T 0) iu
      rw [se] at vr
      let a := row.endpoint.a
      have eq : a=(endPair I (T 0)).a := congrArg PairCode.a vr.1
      let later := fun (i : Fin n) => T i.succ
      let V := idealLog (next a) I later
      have pref : idealLog (.next keep next) I T=
          ⟨(0,a)::V.observations.map shift,
           ((keep a).toList.map (fun row=>(0,row)))++V.retained.map shift,V.result⟩ := by
        simp only [idealLog,KalaiAdaptiveTranscript.run,V,later,eq]
      have ids : (idealLog (.next keep next) I T).observations.map Prod.fst=
          0::(V.observations.map Prod.fst).map Fin.succ := by
        rw [pref]
        simp only [List.map_cons,List.map_map]
        rfl
      have hs : HasBad I T (idealLog (.next keep next) I T) ↔ HasBad I later V := by
        unfold HasBad
        rw [ids]
        simp only [List.mem_cons,List.mem_map]
        constructor
        · rintro ⟨i,(h|⟨j,h,rfl⟩),bad⟩
          · exact (vr.2.1 (h ▸ bad)).elim
          · exact ⟨j,h,bad⟩
        · rintro ⟨j,h,bad⟩
          exact ⟨j.succ,Or.inr ⟨j,h,rfl⟩,bad⟩
      have nextFacts := ih a later
      simp only [continueRun,se]
      cases re : continueRun (PairCode.ofAccepted I) (next a) (fun i=>some (PairCode.ofAccepted (later i))) with
      | factor d tested =>
        dsimp only at nextFacts
        rw [re] at nextFacts
        refine ⟨nextFacts.1,hs.mpr nextFacts.2.1,?_⟩
        rw [ids]
        obtain ⟨rest,hr⟩ := nextFacts.2.2.map Fin.succ
        exact ⟨rest,congrArg (List.cons 0) hr⟩
      | exhausted tested =>
        dsimp only at nextFacts
        rw [re] at nextFacts
        exact nextFacts.elim
      | returned pub priv =>
        dsimp only at nextFacts
        rw [re] at nextFacts
        obtain ⟨hpub,hbad,hids,hrows⟩ := nextFacts
        refine ⟨?_,fun h=>hbad (hs.mp h),?_,?_⟩
        · rw [pref]
          change _ = _
          rw [hpub]
        · rw [ids]
          change (0 : Fin (n+1))::(priv.map shift).map Prod.fst=
            0::(V.observations.map Prod.fst).map Fin.succ
          have hids' : priv.map Prod.fst=V.observations.map Prod.fst := hids
          have m : (priv.map shift).map Prod.fst=(priv.map Prod.fst).map Fin.succ := by
            simp only [List.map_map]
            rfl
          rw [m,hids']
        · intro c hc
          change c∈(0,row)::priv.map shift at hc
          rcases List.mem_cons.mp hc with rfl|tail
          · exact vr
          · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp tail
            exact hrows p hp

end PrivateChronologicalAdaptive
