module

public import MainInternalRequestLoop
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Astra 6.2. The physical numerical dispatch never evaluates a child
to produce a stop-counter flag. The completed analogue is used only
to count successes under the original finite tape. -/
noncomputable section
namespace LateInternalTrialBridge
open Finset FifthPrintedStoppedSource MainInternalChildLoop FifthPrintedGateWiring
open MainInternalRequestLoop (Word)
open FifthOwnRawSearch (ranks)
open scoped Classical Topology
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000

private theorem atPointTags (N y z a b : ℕ) (ok : Prop) (rat : Report) (alg : Unit→Report)
    (finish : Unit→Bool) :
    let A:=MainRoutedGate.atPoint N y z a b ok rat alg (fun _=>false)
    let B:=MainRoutedGate.atPoint N y z a b ok rat alg finish
    A.globalDivisor=B.globalDivisor ∧ A.invoked=B.invoked ∧ A.verified=B.verified := by
  dsimp only [MainRoutedGate.atPoint]
  split_ifs <;> exact ⟨rfl,rfl,rfl⟩

theorem rankTags {H GR GA : Type*} (D : Finset Point) (N y Y : ℕ) (a b : Point→ℕ)
    (rat : H→Point→GR→Report) (alg : H→Point→GR→GA→Report)
    (finish : H→Point→GR→GA→Bool) (h : H) (u : Block D (GR×GA)) :
    let A:=MainRoutedGate.rankCall D N y Y a b rat alg (fun _ _ _ _=>false) h u
    let B:=MainRoutedGate.rankCall D N y Y a b rat alg finish h u
    A.globalDivisor=B.globalDivisor ∧ A.invoked=B.invoked ∧ A.verified=B.verified := by
  unfold MainRoutedGate.rankCall
  cases ranks D u.1 with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some v =>
    exact atPointTags N y Y (a v) (b v) (rawChecks v)
      (rat h v u.2.1) (fun _=>alg h v u.2.1 u.2.2) (fun _=>finish h v u.2.1 u.2.2)

private theorem executionTags {N : ℕ} {H G : Type*} (D : Finset Point)
    (f g : H→Block D G→Attempt) (step : H→Block D G→H)
    (complete : H→Point→G→H×Outcome N Word) (h : H) (u : Block D G)
    (tags : (f h u).globalDivisor=(g h u).globalDivisor ∧ (f h u).verified=(g h u).verified) :
    MainInternalRequestLoop.execute D f step complete h u=
      MainInternalRequestLoop.execute D g step complete h u := by
  unfold MainInternalRequestLoop.execute
  simp only [tags.1,tags.2]

private theorem stopTags {N : ℕ} {H U : Type*}
    (t s : H→U→Trial) (step : H→U→H×Outcome N Word)
    (marks : ∀h u,(t h u).invocationMark=(s h u).invocationMark ∧
      (t h u).candidateMark=(s h u).candidateMark) :
    ∀(us : List U) (a c : ℕ) (h : H),
      MainInternalRequestLoop.search t step us a c h=
        MainInternalRequestLoop.search s step us a c h := by
  intro us
  induction us with
  | nil => intros; rfl
  | cons u us ih =>
    intro a c h
    cases a with
    | zero => rfl
    | succ a =>
      cases c with
      | zero => rfl
      | succ c =>
        simp only [MainInternalRequestLoop.search,(marks h u).1,(marks h u).2]
        split
        · exact ih _ _ _
        · rfl

def counted {N : ℕ} {H G : Type*} (D : Finset Point)
    (gate : H→Block D G→Attempt) (after : H→Block D G→H)
    (complete : H→Point→G→H×Outcome N Word) :
    List (Block D G)→ℕ→ℕ→H→H×Outcome N Word
  | [], _, _, h => (h,.failed)
  | _::_, 0, _, h => (h,.failed)
  | _::_, _+1, 0, h => (h,.failed)
  | u::us, a+1, c+1, h =>
    let cached := gate h u
    let report := MainInternalRequestLoop.execute D (fun _ _=>cached) after complete h u
    let marks := observe N D ∅ (fun _ _=>cached) h u
    if report.2.failedFlag then
      counted D gate after complete us
        (a+1-CommonField.flag marks.invocationMark)
        (c+1-CommonField.flag marks.candidateMark) report.1
    else report

private theorem countedEq {N : ℕ} {H G : Type*} (D : Finset Point)
    (gate : H→Block D G→Attempt) (after : H→Block D G→H)
    (complete : H→Point→G→H×Outcome N Word) :
    ∀(us : List (Block D G)) (a c : ℕ) (h : H),
      counted D gate after complete us a c h=
        MainInternalRequestLoop.search (observe N D ∅ gate)
          (MainInternalRequestLoop.execute D gate after complete) us a c h := by
  intro us
  induction us with
  | nil => intros; rfl
  | cons u us ih =>
    intro a c h
    cases a with
    | zero => rfl
    | succ a =>
      cases c with
      | zero => rfl
      | succ c =>
        have x : MainInternalRequestLoop.execute D (fun _ _=>gate h u) after complete h u=
            MainInternalRequestLoop.execute D gate after complete h u := by rfl
        have y : observe N D ∅ (fun _ _=>gate h u) h u=observe N D ∅ gate h u := rfl
        simp only [counted,MainInternalRequestLoop.search,x,y]
        split
        · exact ih _ _ _
        · rfl

def run {N : ℕ} {H GR GA : Type*} (D : Finset Point) (y Y : ℕ) (a b : Point→ℕ)
    (rat : H→Point→GR→Report) (alg : H→Point→GR→GA→Report)
    (after : H→Block D (GR×GA)→H) (complete : H→Point→(GR×GA)→H×Outcome N Word)
    (tape : List (Block D (GR×GA))) (quotaA quotaC : ℕ) (h : H) : H×Outcome N Word :=
  let gate := MainRoutedGate.rankCall D N y Y a b rat alg (fun _ _ _ _=>false)
  counted D gate after complete tape quotaA quotaC h

theorem runFlag {N : ℕ} {H GR GA : Type*} (D : Finset Point) (y Y : ℕ) (a b : Point→ℕ)
    (rat : H→Point→GR→Report) (alg : H→Point→GR→GA→Report)
    (after : H→Block D (GR×GA)→H) (complete : H→Point→(GR×GA)→H×Outcome N Word)
    (tape : List (Block D (GR×GA))) (quotaA quotaC : ℕ) (h : H) :
    let gate := MainRoutedGate.rankCall D N y Y a b rat alg (fun _ _ _ _=>false)
    let ghost := MainRoutedGate.rankCall D N y Y a b rat alg (fun z v c d=>!(complete z v (c,d)).2.failedFlag)
    (run D y Y a b rat alg after complete tape quotaA quotaC h).2.failedFlag=
      aborts (observe N D ∅ ghost)
        (fun z u=>(MainInternalRequestLoop.execute D gate after complete z u).1) tape quotaA quotaC h := by
  intro gate ghost
  have tags (z : H) (u : Block D (GR×GA)) := rankTags D N y Y a b rat alg
    (fun q v c d=>!(complete q v (c,d)).2.failedFlag) z u
  have execute (z : H) (u : Block D (GR×GA)) :
      MainInternalRequestLoop.execute D gate after complete z u=
        MainInternalRequestLoop.execute D ghost after complete z u :=
    executionTags D gate ghost after complete z u ⟨(tags z u).1,(tags z u).2.2⟩
  have marks (z : H) (u : Block D (GR×GA)) :
      (observe N D ∅ gate z u).invocationMark=(observe N D ∅ ghost z u).invocationMark ∧
      (observe N D ∅ gate z u).candidateMark=(observe N D ∅ ghost z u).candidateMark := by
    have f : (gate z u).globalDivisor=(ghost z u).globalDivisor := (tags z u).1
    have a : (gate z u).invoked=(ghost z u).invoked := (tags z u).2.1
    have b : (gate z u).verified=(ghost z u).verified := (tags z u).2.2
    simp only [observe,Trial.invocationMark,Trial.candidateMark,f,a,b,true_and]
  have simulate := stopTags (observe N D ∅ gate) (observe N D ∅ ghost)
    (MainInternalRequestLoop.execute D gate after complete) marks tape quotaA quotaC h
  unfold run
  rw [countedEq,simulate]
  apply MainInternalRequestLoop.searchFlag
  intro z u
  rw [execute]
  exact MainInternalRequestLoop.executeFlag D y Y a b rat alg after complete z u

end LateInternalTrialBridge
