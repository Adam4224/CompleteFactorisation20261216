module

public import ReachedPrivatePlanAgreement

@[expose] public section

/-! Astra 6.2. Integrating a single frozen array of private classes gives
the adaptive ideal success probability, even with intervening public bits. -/
noncomputable section
namespace ReachedPrivatePlanMean
open FairStoppedSuffix FairStoppedSuffix.Reader AdaptiveClassDraw
open ReachedPrivatePlanAgreement ReachedProductMeanDraft
open scoped Classical BigOperators

theorem fixed_mean {α : Type} [Fintype α] [Nonempty α] {n : ℕ} (p : Plan α n) :
    avg (fun t : Fin n→α => (fixed p t).mean score) = ideal p := by
  induction p with
  | @stop n b => exact avg_const (Fin n → α) (score b)
  | @flip n l r hl hr =>
    change avg (fun t : Fin n → α => ((fixed l t).mean score+(fixed r t).mean score)/2) = _
    rw [show ideal (.flip l r) = (ideal l+ideal r)/2 from rfl, ←hl, ←hr]
    unfold avg
    rw [←Finset.sum_div,Finset.sum_add_distrib]
    ring
  | @ask n f ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => α)).symm
    let g := fun (x : α) (t : Fin n → α) => (fixed (f x) t).mean score
    have split := avg_equiv e (fun z => g z.1 z.2)
    change avg (fun t => g (e t).1 (e t).2) = _
    rw [split,avg_prod g]
    change avg (fun x => avg (fun t => (fixed (f x) t).mean score)) = avg (fun x => ideal (f x))
    simp_rw [ih]

open PrivateCanonicalProduct KalaiClassLaw MainPrivateScreenScan PrivateWordProduct

theorem chronological {N raw k : ℕ} [NeZero N]
    [Nonempty (Reduced N)]
    (screen : PrivateSinglePass.Reply N Records) (caps : Caps)
    (afterRows : NativePhysicalPrepared.Returned raw→ReachedPublicCursor.Public N k) :
    ideal (ReachedPrivatePlan.plan (fun i c a=>.done (screen i c a)) caps
        (fun rows=>.done (afterRows rows))) =
      avg (fun t : Fin (raw+1)→Reduced N =>
        score (LiteralFusedFinish.run PrivateCompletedTape.read screen caps
          (List.ofFn fun i=>PairCode.ofAccepted (t i)) afterRows).1.isSome) := by
  rw [←fixed_mean]
  congr 1
  funext t
  have h := ReachedPrivatePlanAgreement.same screen caps afterRows t []
  rw [List.append_nil] at h
  rw [h]
  rfl

end ReachedPrivatePlanMean
set_option linter.hashCommand false in
#print axioms ReachedPrivatePlanMean.fixed_mean
set_option linter.hashCommand false in
#print axioms ReachedPrivatePlanMean.chronological
