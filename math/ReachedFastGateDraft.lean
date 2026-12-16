module

public import ReachedFastTrialDraft
public import ReachedGenusTwoMeanDraft
public import FastEllipticTreeGate
public import LatePrivateReports
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Exact weighted merged output when the fast tree uses the actual residual. -/
noncomputable section
namespace ReachedFastGateDraft

open ReachedProductMeanDraft ReachedFastTrialDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorDispatcher SmallFactorPreparation
open GuardedCantorArithmetic (proper)
open FastEllipticSchedule
open FastEllipticDispatch (fromAttempts)
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 350000

def finishOut {a : ℕ} (gt : 1<a) : Option (SmallFactorBranch.Divisor a) → Outcome a
  | none => .exhausted gt
  | some d => .divide d

def node (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (B y L a : ℕ) (p : 0<a) : Reader (Outcome a) :=
  match SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) a 0 p with
  | .one eq => .done (.one eq)
  | .prime hp => .done (.prime hp)
  | .divide d => .done (.divide d)
  | .compress q => .done (.compress q)
  | .curves gt _ =>
    letI : NeZero a := ⟨by omega⟩
    (firstReader (trialReader a test y (width y) (B^4)) (trials a y L)).bind fun r =>
      .done (finishOut gt r)

private theorem from_first {a : ℕ} (gt : 1<a)
    (source : Option (SmallFactorBranch.Divisor a)) (target : Option ℕ)
    (eq : source.map Subtype.val = target) (cert : ∀d,target=some d→proper a d) :
    finishOut gt source = fromAttempts gt target cert := by
  subst target
  cases source <;> rfl

private def dispatchAfter (test : ℕ → Bool) (B y L a : ℕ)
    (t : FastEllipticDispatch.Block B y L a) : Step a → Outcome a
  | .one eq => .one eq
  | .prime hp => .prime hp
  | .divide d => .divide d
  | .compress q => .compress q
  | .curves gt _ =>
      letI : NeZero a := ⟨by omega⟩
      fromAttempts gt (FastEllipticBranch.attempts a test y (width y) (B^4) (trials a y L) t)
        (fun _ e => FastEllipticBranch.returnedFactor test y (width y) (B^4) (trials a y L) t e)

private theorem book_curve (test : ℕ → Bool) (B y L a : ℕ) [NeZero a] (p : 0<a)
    (gt : 1<a) (comp : ¬a.Prime) (h : prepare a 0 p = .curves gt comp)
    (t : FastEllipticDispatch.Block B y L a) :
    FastEllipticDispatch.next test B y L a p t =
      finishOut gt (SmallFactorBranch.first (trialBook a test y (width y) (B^4)) (trials a y L) t) := by
  let steps := trials a y L
  let streamed := SmallFactorBranch.first (trialBook a test y (width y) (B^4)) steps t
  let original := FastEllipticBranch.attempts a test y (width y) (B^4) steps t
  have val : streamed.map Subtype.val = original := first_value a test y (width y) (B^4) steps t
  have cert (d : ℕ) (found : original=some d) : proper a d :=
    FastEllipticBranch.returnedFactor test y (width y) (B^4) steps t found
  have equal : fromAttempts gt original cert = finishOut gt streamed :=
    (from_first gt streamed original val cert).symm
  have entry : FastEllipticDispatch.next test B y L a p t =
      dispatchAfter test B y L a t (prepare a 0 p) := rfl
  have changed : dispatchAfter test B y L a t (prepare a 0 p) =
      dispatchAfter test B y L a t (.curves gt comp) :=
    congrArg (dispatchAfter test B y L a t) h
  have reached : dispatchAfter test B y L a t (.curves gt comp) =
      fromAttempts gt original cert := rfl
  have hstream : SmallFactorBranch.first (trialBook a test y (width y) (B^4))
      (trials a y L) t = streamed := rfl
  rw [hstream, entry, changed, reached, equal]

theorem node_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (B y L a : ℕ) (p : 0<a) (pay : Outcome a → ℝ) :
    (node rh grh test B y L a p).mean pay =
      avg (fun b : FastEllipticDispatch.Block B y L a =>
        pay (FastEllipticDispatch.next test B y L a p b)) := by
  unfold node
  rw [SmallFactorLiteralPrepare.prepare_eq]
  cases h : prepare a 0 p with
  | one eq => simp only [mean, FastEllipticDispatch.next, h, avg_const]
  | prime hp => simp only [mean, FastEllipticDispatch.next, h, avg_const]
  | divide d => simp only [mean, FastEllipticDispatch.next, h, avg_const]
  | compress q => simp only [mean, FastEllipticDispatch.next, h, avg_const]
  | curves gt comp =>
    letI : NeZero a := ⟨by omega⟩
    rw [mean_bind]
    change (firstReader (trialReader a test y (width y) (B^4)) (trials a y L)).mean
      (fun d => pay (finishOut gt d)) = _
    rw [first_mean (trialReader a test y (width y) (B^4))
      (trialBook a test y (width y) (B^4)) (trial_mean a test y (width y) (B^4))]
    simp_rw [book_curve test B y L a p gt comp h]

def walk (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (test : ℕ → Bool) (B y L : ℕ) :
    (h a : ℕ) → 0<a → Reader (SmallPart.Tree a)
  | 0,a,p => .done (leaf a p)
  | h+1,a,p => (node rh grh test B y L a p).bind (SmallFactorFairTree.after (walk rh grh test B y L h))

abbrev FastBook (cap B y L h : ℕ) :=
  SmallFactorAdaptive.Coins (FastEllipticDispatch.Block B y L) cap h

def fastRun (test : ℕ → Bool) (cap B y L h a : ℕ)
    (p : 0<a) (fit : a≤cap) (t : FastBook cap B y L h) : SmallPart.Tree a :=
  SmallFactorAdaptive.run (fun v vp => FastEllipticDispatch.next test B y L v vp) cap h a p fit t

def afterBook (test : ℕ → Bool) (cap B y L h : ℕ) {a : ℕ} (fit : a≤cap)
    (o : Outcome a) (l r : FastBook cap B y L h) : SmallPart.Tree a :=
  match o with
  | .one eq => eq ▸ SmallPart.Tree.one
  | .prime prime => .prime a (checkedPrime prime)
  | .exhausted big => .exhausted a big
  | .divide d =>
    joined d
      (fastRun test cap B y L h d.val (by have := d.property.1; omega) (d.property.2.1.le.trans fit) l)
      (fastRun test cap B y L h (a/d.val) (by have := (divideFacts d).1; omega)
        ((divideFacts d).2.1.le.trans fit) r)
  | .compress q => powered q
    (fastRun test cap B y L h q.base (by have := q.base_ge; omega) (q.base_lt.le.trans fit) l)

theorem walk_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (test : ℕ → Bool)
    (cap B y L h a : ℕ) (p : 0<a) (fit : a≤cap) (pay : SmallPart.Tree a → ℝ) :
    (walk rh grh test B y L h a p).mean pay =
      avg (fun t : FastBook cap B y L h => pay (fastRun test cap B y L h a p fit t)) := by
  induction h generalizing a with
  | zero => simp only [walk, fastRun, SmallFactorAdaptive.run, mean, avg_const]
  | succ h ih =>
    letI finiteBlock (v : ℕ) : Fintype (FastEllipticDispatch.Block B y L v) :=
      inferInstanceAs (Fintype (FastEllipticBranch.BranchTape v (B^4) (trials v y L)))
    letI finiteLocal : Fintype (SmallFactorAdaptive.Local (FastEllipticDispatch.Block B y L) cap) :=
      inferInstanceAs (Fintype ((v : Fin (cap+1)) → FastEllipticDispatch.Block B y L v.val))
    letI finiteFamily : Fintype (FastBook cap B y L h) :=
      SmallFactorAdaptive.coinsFintype (FastEllipticDispatch.Block B y L) cap h
    let key : Fin (cap+1) := ⟨a,Nat.lt_succ_of_le fit⟩
    let value (q : FastEllipticDispatch.Block B y L a)
        (lr : FastBook cap B y L h × FastBook cap B y L h) : ℝ :=
      pay (afterBook test cap B y L h fit (FastEllipticDispatch.next test B y L a p q) lr.1 lr.2)
    have localLaw (q : FastEllipticDispatch.Block B y L a) :
        (SmallFactorFairTree.after (walk rh grh test B y L h)
          (FastEllipticDispatch.next test B y L a p q)).mean pay = avg (value q) := by
      dsimp only [value]
      cases FastEllipticDispatch.next test B y L a p q with
      | one eq => simp only [SmallFactorFairTree.after, afterBook, mean, avg_const]
      | prime hp => simp only [SmallFactorFairTree.after, afterBook, mean, avg_const]
      | exhausted ha => simp only [SmallFactorFairTree.after, afterBook, mean, avg_const]
      | compress v =>
        simp only [SmallFactorFairTree.after, afterBook, FairCursorLaw.map_mean]
        rw [avg_fst (fun l => pay (powered v
          (fastRun test cap B y L h v.base (by have := v.base_ge; omega) (v.base_lt.le.trans fit) l)))]
        exact ih v.base (by have := v.base_ge; omega) (v.base_lt.le.trans fit) (pay ∘ powered v)
      | divide d =>
        simp only [SmallFactorFairTree.after, afterBook, mean_bind, FairCursorLaw.map_mean]
        rw [avg_prod (fun l r => pay (joined d
          (fastRun test cap B y L h d.val (by have := d.property.1; omega) (d.property.2.1.le.trans fit) l)
          (fastRun test cap B y L h (a/d.val) (by have := (divideFacts d).1; omega)
            ((divideFacts d).2.1.le.trans fit) r)))]
        have inner (l : SmallPart.Tree d.val) :
            (walk rh grh test B y L h (a/d.val) (by have := (divideFacts d).1; omega)).mean
              (fun r => pay (joined d l r)) =
            avg (fun w : FastBook cap B y L h => pay (joined d l
              (fastRun test cap B y L h (a/d.val) (by have := (divideFacts d).1; omega)
                ((divideFacts d).2.1.le.trans fit) w))) :=
          ih (a/d.val) (by have := (divideFacts d).1; omega)
            ((divideFacts d).2.1.le.trans fit) (fun r => pay (joined d l r))
        simp_rw [inner]
        exact ih d.val (by have := d.property.1; omega) (d.property.2.1.le.trans fit) _
    rw [walk, mean_bind, node_mean]
    simp_rw [localLaw]
    calc
      _ = avg (fun g : SmallFactorAdaptive.Local (FastEllipticDispatch.Block B y L) cap =>
          avg (value (g key))) :=
        (avg_pi_at (K := fun i : Fin (cap+1) => FastEllipticDispatch.Block B y L i.val)
          key (fun q => avg (value q))).symm
      _ = avg (fun z : SmallFactorAdaptive.Local (FastEllipticDispatch.Block B y L) cap ×
          (FastBook cap B y L h × FastBook cap B y L h) =>
          value (z.1 key) z.2) :=
        (avg_prod (A:=SmallFactorAdaptive.Local (FastEllipticDispatch.Block B y L) cap)
          (B:=FastBook cap B y L h × FastBook cap B y L h)
          (fun g lr => value (g key) lr)).symm
      _ = _ := by
        apply congrArg avg
        funext z
        rcases z with ⟨g,l,r⟩
        dsimp only [value,fastRun,SmallFactorAdaptive.run]
        cases FastEllipticDispatch.next test B y L a p (g key) <;> rfl

abbrev BaseBook (cap y L h : ℕ) :=
  SmallFactorAdaptive.Coins (fun a => SmallFactorBranch.Blocks a y L) cap h

def baseBookEquiv (cap y L : ℕ) : (h : ℕ) → Coins cap y L h ≃ BaseBook cap y L h
  | 0 => Equiv.refl _
  | h+1 => Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (baseBookEquiv cap y L h) (baseBookEquiv cap y L h))

theorem baseRun_equiv (cap y L h a : ℕ) (p : 0<a) (fit : a≤cap) (t : Coins cap y L h) :
    SmallFactorAdaptive.run (fun v vp => SmallFactorDispatcher.next v y L vp)
      cap h a p fit (baseBookEquiv cap y L h t) = SmallFactorDispatcher.run cap y L h a p fit t := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    rcases t with ⟨g,l,r⟩
    change SmallFactorAdaptive.run (fun v vp => SmallFactorDispatcher.next v y L vp)
      cap (h+1) a p fit (g,baseBookEquiv cap y L h l,baseBookEquiv cap y L h r) = _
    rw [SmallFactorAdaptive.run, SmallFactorDispatcher.run]
    cases SmallFactorDispatcher.next a y L p (g ⟨a,Nat.lt_succ_of_le fit⟩) with
    | one eq => rfl
    | prime hp => rfl
    | exhausted ha => rfl
    | divide d =>
      exact congrArg₂ (joined d)
        (ih d.val (by have := d.property.1; omega) (d.property.2.1.le.trans fit) l)
        (ih (a/d.val) (by have := (divideFacts d).1; omega) ((divideFacts d).2.1.le.trans fit) r)
    | compress w =>
      exact congrArg (powered w) (ih w.base (by have := w.base_ge; omega) (w.base_lt.le.trans fit) l)

theorem base_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (cap base L a : ℕ) (p : 0<a) (fit : a≤cap) (pay : SmallPart.Tree a → ℝ) :
    (SmallFactorFairTree.walk rh grh base L cap a p).mean pay =
      avg (fun t : FastEllipticTreeGate.BaseCoins cap base L =>
        pay (FastEllipticTreeGate.baseTree cap base L a p fit t)) := by
  rw [ReachedGenusTwoMeanDraft.walk_mean rh grh cap base L cap a p fit]
  let e := baseBookEquiv cap base L cap
  calc
    _ = avg (fun t : Coins cap base L cap =>
        pay (FastEllipticTreeGate.baseTree cap base L a p fit (e t))) := by
      apply congrArg avg
      funext t
      exact congrArg pay (baseRun_equiv cap base L cap a p fit t).symm
    _ = _ := avg_equiv e (fun t => pay (FastEllipticTreeGate.baseTree cap base L a p fit t))

def combinedReader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (cap B base y L a : ℕ) (p : 0<a) : Reader (SmallPart.Tree a) :=
  (SmallFactorFairTree.walk rh grh base L cap a p).bind fun u =>
    let r := (SmallPart.extract base u).2
    let rp := FastEllipticMergedReport.residualPositive base u
    (walk rh grh test B y L cap r rp).bind fun v =>
      .done (FastEllipticMergedReport.mergeTree base u v)

theorem combined_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (cap B base y L a : ℕ) (p : 0<a) (fit : a≤cap)
    (pay : SmallPart.Tree a → ℝ) :
    (combinedReader rh grh test cap B base y L a p).mean pay =
      avg (fun t : FastEllipticTreeGate.GateTape cap B base y L =>
        pay (FastEllipticTreeGate.combined test cap B base y L a p fit t)) := by
  simp only [combinedReader, mean_bind, mean]
  rw [base_mean rh grh cap base L a p fit]
  let debit (u : SmallPart.Tree a) :=
    (walk rh grh test B y L cap (SmallPart.extract base u).2
      (FastEllipticMergedReport.residualPositive base u)).mean
        (fun v => pay (FastEllipticMergedReport.mergeTree base u v))
  let charge (u : SmallPart.Tree a) (f : FastEllipticTreeGate.FastCoins cap B y L) :=
    let r := (SmallPart.extract base u).2
    let rp := FastEllipticMergedReport.residualPositive base u
    let rl := (Nat.le_of_dvd p (FastEllipticMergedReport.residualDvd base u)).trans fit
    pay (FastEllipticMergedReport.mergeTree base u
      (FastEllipticTreeGate.fastTree test cap B y L r rp rl f))
  have compare (u : SmallPart.Tree a) : debit u = avg (charge u) :=
    walk_mean rh grh test cap B y L cap (SmallPart.extract base u).2
      (FastEllipticMergedReport.residualPositive base u)
      ((Nat.le_of_dvd p (FastEllipticMergedReport.residualDvd base u)).trans fit) _
  change avg (fun t : FastEllipticTreeGate.BaseCoins cap base L =>
    debit (FastEllipticTreeGate.baseTree cap base L a p fit t)) =
    avg (fun t : FastEllipticTreeGate.GateTape cap B base y L =>
      charge (FastEllipticTreeGate.baseTree cap base L a p fit t.1) t.2)
  simp_rw [compare]
  exact (avg_prod (fun t f =>
    charge (FastEllipticTreeGate.baseTree cap base L a p fit t) f)).symm

theorem privateScreen_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (a : ℕ) (p : 0<a) (fit : a≤N)
    (pay : SmallPart.Tree a → ℝ) :
    (combinedReader rh grh NativeLiteralPrimeTest.test N N.size
      (LatePrivateCutoffs.baseCutoff k N i) (MainPrivateScreenReports.cutoff N i)
      N.size a p).mean pay =
      avg (fun t : LatePrivateReports.Coins k N i => pay (LatePrivateReports.tree k N i a p t)) := by
  have prime : NativeLiteralPrimeTest.test = (fun v => decide v.Prime) := by
    funext v
    exact Bool.eq_iff_iff.mpr ((NativeLiteralPrimeTest.correct rh grh v).trans decide_eq_true_iff.symm)
  rw [prime]
  simpa only [LatePrivateReports.tree, dif_pos fit] using
    combined_mean rh grh (fun v => decide v.Prime) N N.size
      (LatePrivateCutoffs.baseCutoff k N i) (MainPrivateScreenReports.cutoff N i)
      N.size a p fit pay

end ReachedFastGateDraft

set_option linter.hashCommand false in
#print axioms ReachedFastGateDraft.combined_mean
set_option linter.hashCommand false in
#print axioms ReachedFastGateDraft.privateScreen_mean
