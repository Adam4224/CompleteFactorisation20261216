module

public import ReachedFloorCounterDraft
public import ReachedFastGateDraft
public import ReachedStripDigit

@[expose] public section

/-! A reached floor-source trial opens rank, rational report, algebraic report
and positional children's results in the order of the actual guards. -/
noncomputable section
namespace ReachedFloorTrialDraft

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome Tape ordered)
open FifthRecursiveSourceTransaction (Result point)
open FifthPrintedGateWiring (Report TreeResult accepts rawChecks globalFactor reject
  rationalArgument algebraicArgument)
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth childCeiling)
open LateMainSourceSearch (RatCoins AlgCoins)
open LateSourceCommonQuota (domain)
open RoutedSourceTransaction (RankBlock)
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 350000

def blank : Report := ⟨[],none⟩

def fixed (N p y Y a b : ℕ) (v : ℕ×ℕ) (rat alg : Report)
    (out : Outcome N (List Word)) : Result N Unit :=
  point N p y Y a b v (fun _ => ()) (fun _ => rat) (fun _ => alg) (fun _ => ((),out))

def afterAlg (N p y Y a b : ℕ) (v : ℕ×ℕ) (rat alg : Report)
    (children : Report → Reader (Outcome N (List Word))) : Reader (Result N Unit) :=
  if globalFactor N alg≠none then .done (fixed N p y Y a b v rat alg .failed)
  else if accepts Y b alg.factors then
    (children alg).bind fun out => .done (fixed N p y Y a b v rat alg out)
  else .done (fixed N p y Y a b v rat alg .failed)

def afterRat (N p y Y a b : ℕ) (v : ℕ×ℕ) (rat : Report)
    (algebraic : Reader Report) (children : Report → Reader (Outcome N (List Word))) :
    Reader (Result N Unit) :=
  if globalFactor N rat≠none then .done (fixed N p y Y a b v rat blank .failed)
  else if accepts y a rat.factors then
    algebraic.bind fun alg => afterAlg N p y Y a b v rat alg children
  else .done (fixed N p y Y a b v rat blank .failed)

def pointReader (N p y Y a b : ℕ) (v : ℕ×ℕ) (rational algebraic : Reader Report)
    (children : Report → Reader (Outcome N (List Word))) : Reader (Result N Unit) :=
  if rawChecks v then rational.bind fun rat => afterRat N p y Y a b v rat algebraic children
  else .done (fixed N p y Y a b v blank blank .failed)

theorem point_mean (N p y Y a b : ℕ) (v : ℕ×ℕ)
    {GR GA C : Type*} [Fintype GR] [Fintype GA] [Fintype C]
    [Nonempty GR] [Nonempty GA] [Nonempty C]
    (ratBook : GR → Report) (algBook : GA → Report)
    (childBook : Report → C → Outcome N (List Word))
    (rational algebraic : Reader Report) (children : Report → Reader (Outcome N (List Word)))
    (rLaw : ∀ φ : Report → ℝ, rational.mean φ = avg (fun g => φ (ratBook g)))
    (aLaw : ∀ φ : Report → ℝ, algebraic.mean φ = avg (fun g => φ (algBook g)))
    (cLaw : ∀ r, ∀ φ : Outcome N (List Word) → ℝ,
      (children r).mean φ = avg (fun c => φ (childBook r c)))
    (pay : Result N Unit → ℝ) :
    (pointReader N p y Y a b v rational algebraic children).mean pay =
      avg (fun t : GR × (GA × C) => pay (fixed N p y Y a b v (ratBook t.1) (algBook t.2.1)
        (childBook (algBook t.2.1) t.2.2))) := by
  by_cases raw : rawChecks v
  · have two (rat alg : Report) (rf : ¬globalFactor N rat≠none) (rp : accepts y a rat.factors) :
        (afterAlg N p y Y a b v rat alg children).mean pay =
          avg (fun c : C => pay (fixed N p y Y a b v rat alg (childBook alg c))) := by
      by_cases af : globalFactor N alg≠none
      · simp only [afterAlg, if_pos af, mean, fixed, point, if_pos raw, dif_neg rf, if_pos rp,
          dif_pos af, avg_const]
      · by_cases ap : accepts Y b alg.factors
        · simp only [afterAlg, if_neg af, if_pos ap, mean_bind, mean]
          exact cLaw alg (fun out => pay (fixed N p y Y a b v rat alg out))
        · simp only [afterAlg, if_neg af, if_neg ap, mean, fixed, point, if_pos raw, dif_neg rf,
            if_pos rp, avg_const]
    have one (rat : Report) :
        (afterRat N p y Y a b v rat algebraic children).mean pay =
          avg (fun t : GA × C => pay (fixed N p y Y a b v rat (algBook t.1)
            (childBook (algBook t.1) t.2))) := by
      by_cases rf : globalFactor N rat≠none
      · simp only [afterRat, if_pos rf, mean, fixed, point, if_pos raw, dif_pos rf, avg_const]
      · by_cases rp : accepts y a rat.factors
        · rw [afterRat, if_neg rf, if_pos rp, mean_bind, aLaw]
          rw [avg_prod (fun g c => pay (fixed N p y Y a b v rat (algBook g) (childBook (algBook g) c)))]
          simp_rw [two rat _ rf rp]
        · simp only [afterRat, if_neg rf, if_neg rp, mean, fixed, point, if_pos raw, dif_neg rf, avg_const]
    rw [pointReader, if_pos raw, mean_bind, rLaw]
    simp_rw [one]
    exact (avg_prod (fun g (t : GA × C) =>
      pay (fixed N p y Y a b v (ratBook g) (algBook t.1) (childBook (algBook t.1) t.2)))).symm
  · simp only [pointReader, if_neg raw, mean, fixed, point, avg_const]

def rational (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N y a : ℕ) : Reader Report :=
  if h : 0<a ∧ a≤N^3 then
    (SmallFactorFairTree.walk rh grh y N.size (N^3) a h.1).bind
      fun t => .done ((⟨some t,none⟩ : TreeResult a).report y)
  else .done ((⟨none,none⟩ : TreeResult a).report y)

theorem rational_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N y a : ℕ) (pay : Report → ℝ) :
    (rational rh grh N y a).mean pay =
      avg (fun t : MainExecutedRationalGate.Tape N y =>
        pay ((MainExecutedRationalGate.report N y a t).report y)) := by
  by_cases h : 0<a ∧ a≤N^3
  · simp only [rational, dif_pos h, mean_bind, mean]
    exact ReachedGenusTwoMeanDraft.report rh grh N y a h.1 h.2 (fun r => pay (r.report y))
  · simp only [rational, MainExecutedRationalGate.report, dif_neg h, mean, avg_const]

def algebraic (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (a : ℕ) : Reader Report :=
  let Y := childCeiling k N i
  if h : 0<a ∧ a≤N^3 then
    (ReachedFastGateDraft.combinedReader rh grh NativeLiteralPrimeTest.test
      (N^3) N.size (LatePrivateCutoffs.base k N) Y N.size a h.1).bind
      fun t => .done ((⟨some t,none⟩ : TreeResult a).report Y)
  else .done ((⟨none,none⟩ : TreeResult a).report Y)

theorem algebraic_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (a : ℕ) (pay : Report → ℝ) :
    (algebraic rh grh k N i a).mean pay =
      avg (fun t : AlgCoins k N i =>
        pay ((LateMainSourceSearch.algReport k N i a t).report (childCeiling k N i))) := by
  by_cases h : 0<a ∧ a≤N^3
  · have prime : NativeLiteralPrimeTest.test = (fun v => decide v.Prime) := by
      funext v
      exact Bool.eq_iff_iff.mpr ((NativeLiteralPrimeTest.correct rh grh v).trans decide_eq_true_iff.symm)
    simp only [algebraic, dif_pos h, prime, mean_bind, mean, LateMainSourceSearch.algReport,
      FastEllipticTreeGate.report]
    exact ReachedFastGateDraft.combined_mean rh grh (fun v => decide v.Prime)
      (N^3) N.size (LatePrivateCutoffs.base k N) (childCeiling k N i) N.size a h.1 h.2
      (fun t => pay ((⟨some t,none⟩ : TreeResult a).report (childCeiling k N i)))
  · simp only [algebraic, LateMainSourceSearch.algReport, dif_neg h, mean, avg_const]

abbrev RawRank (k N : ℕ) (i : Fin 5) (p Q r : ℕ) :=
  Fin (FifthOwnRawSearch.rankSpace (domain k N i p Q r).card)

def childrenBook (k N : ℕ) (bad : ℤ) {C : Type}
    (descend : ∀q : ℕ,ZMod q→C→Outcome N Word) (v : ℕ×ℕ) (a : Report)
    (t : Tape C (N.size+1)) : Outcome N (List Word) :=
  (MainInternalChildLoop.run
    (fun (_ : Unit) q c => ((),descend q (FifthSourceIncidence.pointSlope q v) c))
    (N.size+1) (ordered (LatePrivateCutoffs.base k N) bad a.factors) t ()).2

def atRank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ))
    (children : (ℕ×ℕ) → Report → Reader (Outcome N (List Word)))
    (rank : RawRank k N i p Q r) : Reader (Result N Unit) :=
  let s := (r:ZMod p)*(Q:ZMod p)⁻¹
  match PhysicalStripRank.decode p (M N) (sourceWidth k N i) Q r s.val rank.val with
  | none => .done ⟨reject,(),.failed⟩
  | some v =>
    let a := rationalArgument p Q r v
    let b := algebraicArgument n Q r f xs v
    pointReader N p (y N) (childCeiling k N i) a b v
      (rational rh grh N (y N) a) (algebraic rh grh k N i b) (children v)

def trialReader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (children : (ℕ×ℕ) → Report → Reader (Outcome N (List Word))) :
    Reader (Result N Unit) :=
  (ReachedStripDigit.read (M:=M N) (V:=sourceWidth k N i) (Q:=Q) (r:=r) rh grh
    ((r:ZMod p)*(Q:ZMod p)⁻¹) (size:=(domain k N i p Q r).card) rfl).bind
    (atRank rh grh k N i n p Q r f xs children)

theorem trial_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) {C : Type} [Fintype C] [Nonempty C]
    (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (children : (ℕ×ℕ) → Report → Reader (Outcome N (List Word)))
    (cLaw : ∀ v a, ∀ φ : Outcome N (List Word) → ℝ,
      (children v a).mean φ = avg (fun c : Tape C (N.size+1) =>
        φ (childrenBook k N bad descend v a c)))
    (pay : Result N Unit → ℝ) :
    (trialReader rh grh k N i n p Q r f xs children).mean pay =
      avg (fun t : RankBlock (domain k N i p Q r) (RatCoins N) (AlgCoins k N i)
        (Tape C (N.size+1)) => pay (LateMainSourceFloor.trial k N i n p Q r f xs bad descend t)) := by
  letI : Nonempty (Tape C (N.size+1)) := MainInternalRecursiveExecution.tapeNonempty C (N.size+1)
  let T := RatCoins N × (AlgCoins k N i × Tape C (N.size+1))
  have at_mean (rank : RawRank k N i p Q r) :
      (atRank rh grh k N i n p Q r f xs children rank).mean pay =
        avg (fun t : T => pay (LateMainSourceFloor.trial k N i n p Q r f xs bad descend (rank,t))) := by
    let s := (r:ZMod p)*(Q:ZMod p)⁻¹
    cases hit : PhysicalStripRank.decode p (M N) (sourceWidth k N i) Q r s.val rank.val with
    | none => simp only [atRank, LateMainSourceFloor.trial, ←show s=(r:ZMod p)*(Q:ZMod p)⁻¹ from rfl,
        hit, Option.elim, mean, avg_const]
    | some v =>
      simp only [atRank, LateMainSourceFloor.trial, ←show s=(r:ZMod p)*(Q:ZMod p)⁻¹ from rfl,
        hit, Option.elim]
      let a := rationalArgument p Q r v
      let b := algebraicArgument n Q r f xs v
      let Y := childCeiling k N i
      let ratBook (g : RatCoins N) := (MainExecutedRationalGate.report N (y N) a g).report (y N)
      let algBook (g : AlgCoins k N i) := (LateMainSourceSearch.algReport k N i b g).report Y
      let childBook := childrenBook k N bad descend v
      change (pointReader N p (y N) Y a b v (rational rh grh N (y N) a)
        (algebraic rh grh k N i b) (children v)).mean pay =
        avg (fun t : T => pay (fixed N p (y N) Y a b v (ratBook t.1) (algBook t.2.1)
          (childBook (algBook t.2.1) t.2.2)))
      exact point_mean N p (y N) Y a b v ratBook algBook childBook
        (rational rh grh N (y N) a) (algebraic rh grh k N i b) (children v)
        (rational_mean rh grh N (y N) a) (algebraic_mean rh grh k N i b) (cLaw v) pay
  erw [trialReader, mean_bind, ReachedStripDigit.exact_read (M:=M N) (V:=sourceWidth k N i) (Q:=Q) (r:=r)
    rh grh ((r:ZMod p)*(Q:ZMod p)⁻¹) (size:=(domain k N i p Q r).card) rfl,
    SmallFactorFairBlocks.digit_mean]
  change avg (fun rank : RawRank k N i p Q r =>
    (atRank rh grh k N i n p Q r f xs children rank).mean pay) = _
  simp_rw [at_mean]
  exact (avg_prod (fun rank (t : T) =>
    pay (LateMainSourceFloor.trial k N i n p Q r f xs bad descend (rank,t)))).symm

def prependWord {N : ℕ} (w : Word) : Outcome N (List Word) → Outcome N (List Word)
  | .row tail => .row (w::tail)
  | .failed => .failed
  | .factor d h => .factor d h

def childrenReader {N : ℕ} (child : ℕ → Reader (Outcome N Word)) :
    ℕ → List ℕ → Reader (Outcome N (List Word))
  | _, [] => .done (.row [])
  | 0, _::_ => .done .failed
  | m+1, q::qs => (child q).bind fun out => match out with
    | .failed => .done .failed
    | .factor d h => .done (.factor d h)
    | .row w => (childrenReader child m qs).bind fun tail => .done (prependWord w tail)

theorem children_mean {N : ℕ} {C : Type} [Fintype C] [Nonempty C]
    (child : ℕ → Reader (Outcome N Word)) (book : ℕ → C → Outcome N Word)
    (law : ∀ q, ∀ g : Outcome N Word → ℝ,
      (child q).mean g = avg (fun c => g (book q c)))
    (m : ℕ) (qs : List ℕ) (pay : Outcome N (List Word) → ℝ) :
    (childrenReader child m qs).mean pay =
      avg (fun t : Tape C m => pay ((MainInternalChildLoop.run
        (fun (_ : Unit) q c => ((),book q c)) m qs t ()).2)) := by
  induction m generalizing qs pay with
  | zero =>
    cases qs <;> simp only [childrenReader, MainInternalChildLoop.run, mean, avg_const]
  | succ m ih =>
    letI : Nonempty (Tape C m) := MainInternalRecursiveExecution.tapeNonempty C m
    letI : Nonempty (Tape C (m+1)) := MainInternalRecursiveExecution.tapeNonempty C (m+1)
    cases qs with
    | nil => simp only [childrenReader, MainInternalChildLoop.run, mean, avg_const]
    | cons q qs =>
      let branch (o : Outcome N Word) : Reader (Outcome N (List Word)) := match o with
        | .failed => .done .failed
        | .factor d h => .done (.factor d h)
        | .row w => (childrenReader child m qs).bind fun tail => .done (prependWord w tail)
      let tail (t : Tape C m) :=
        (MainInternalChildLoop.run (fun (_ : Unit) q c => ((),book q c)) m qs t ()).2
      let bookBranch (o : Outcome N Word) (t : Tape C m) : Outcome N (List Word) := match o with
        | .failed => .failed
        | .factor d h => .factor d h
        | .row w => prependWord w (tail t)
      have reached (o : Outcome N Word) :
          (branch o).mean pay = avg (fun t => pay (bookBranch o t)) := by
        cases o with
        | failed => simp only [branch, bookBranch, mean, avg_const]
        | factor d h => simp only [branch, bookBranch, mean, avg_const]
        | row w =>
          simp only [branch, bookBranch, mean_bind, mean]
          exact ih qs (fun t => pay (prependWord w t))
      rw [childrenReader, mean_bind, law]
      change avg (fun c : C => (branch (book q c)).mean pay) = _
      simp_rw [reached]
      calc
        _ = avg (fun t : C × Tape C m => pay (bookBranch (book q t.1) t.2)) :=
          (avg_prod (fun c t => pay (bookBranch (book q c) t))).symm
        _ = _ := by
          apply congrArg avg
          funext t
          rcases t with ⟨c,rest⟩
          cases e : book q c with
          | failed => simp only [bookBranch, MainInternalChildLoop.run, e]
          | factor d h => simp only [bookBranch, MainInternalChildLoop.run, e]
          | row w =>
            simp only [bookBranch, MainInternalChildLoop.run, e, tail, Prod.snd]
            cases (MainInternalChildLoop.run (fun (_ : Unit) q c => ((),book q c)) m qs rest ()).2 <;> rfl

def sourceReader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ)
    (descend : ∀q : ℕ, ZMod q→Reader (Outcome N Word)) :
    Reader (AuxiliaryExecutedCounters.Calls × Outcome N Word) :=
  let z := LatePrivateCutoffs.zetaQ k
  let children (v : ℕ×ℕ) (a : Report) :=
    childrenReader (fun q => descend q (FifthSourceIncidence.pointSlope q v)) (N.size+1)
      (ordered (LatePrivateCutoffs.base k N) bad a.factors)
  ReachedFloorCounterDraft.drive (trialReader rh grh k N i n p Q r f xs children)
    (FifthPrintedStoppedSource.rawFromInverse (FifthPrintedStoppedSource.rawInverse z N) N)
    (RoutedSourceTransaction.algebraicCap N (FifthPrintedStoppedSource.algebraicInverse z N))
    (RoutedSourceTransaction.candidateCap N)

theorem source_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) {C : Type} [Fintype C] [Nonempty C]
    (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (descendReader : ∀q : ℕ,ZMod q→Reader (Outcome N Word))
    (law : ∀q s, ∀g : Outcome N Word → ℝ,
      (descendReader q s).mean g = avg (fun c => g (descend q s c)))
    (pay : AuxiliaryExecutedCounters.Calls × Outcome N Word → ℝ) :
    (sourceReader rh grh k N i n p Q r f xs bad descendReader).mean pay =
      avg (fun t : LateMainSourceSearch.Address k N i p Q r C =>
        let v := LateMainSourceWork.metered k N i n p Q r f xs bad descend t
        pay (v.1,v.2.2)) := by
  let children (v : ℕ×ℕ) (a : Report) :=
    childrenReader (fun q => descendReader q (FifthSourceIncidence.pointSlope q v)) (N.size+1)
      (ordered (LatePrivateCutoffs.base k N) bad a.factors)
  have cLaw (v : ℕ×ℕ) (a : Report) (g : Outcome N (List Word) → ℝ) :
      (children v a).mean g =
        avg (fun t : Tape C (N.size+1) => g (childrenBook k N bad descend v a t)) :=
    children_mean (fun q => descendReader q (FifthSourceIncidence.pointSlope q v))
      (fun q t => descend q (FifthSourceIncidence.pointSlope q v) t)
      (fun q g => law q (FifthSourceIncidence.pointSlope q v) g)
      (N.size+1) (ordered (LatePrivateCutoffs.base k N) bad a.factors) g
  exact ReachedFloorCounterDraft.source_mean k N i n p Q r f xs bad descend
    (trialReader rh grh k N i n p Q r f xs children)
    (trial_mean rh grh k N i n p Q r f xs bad descend children cLaw) pay

end ReachedFloorTrialDraft

set_option linter.hashCommand false in
#print axioms ReachedFloorTrialDraft.point_mean
set_option linter.hashCommand false in
#print axioms ReachedFloorTrialDraft.algebraic_mean
set_option linter.hashCommand false in
#print axioms ReachedFloorTrialDraft.trial_mean
set_option linter.hashCommand false in
#print axioms ReachedFloorTrialDraft.source_mean
