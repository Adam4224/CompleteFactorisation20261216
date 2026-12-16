module

public import ReachedFloorTrialDraft
public import ReachedAlgebraicAddressDraft
public import LateInternalExecutedRecognition
import all FifthRecursiveSourceTransaction

@[expose] public section

/-! A reached active internal frame with its original addressed book. -/
noncomputable section
namespace ReachedInternalLiveDraft

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open FifthPrintedGateWiring (Report TreeResult rawChecks globalFactor accepts reject)
open FifthRecursiveSourceTransaction (Result)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word Atom commit)
open FifthIncomingNormalization (M y)
open LateInternalGeometry (cut lower upper)
open NativeLateMainSchedule (width)
open LateInternalStopped (rawCount algCount candCount childrenRoom)
open LateInternalRanked (domain LocalBlock)
open AuxiliaryExecutedCounters (Calls)
open private factorAt_eq from FifthRecursiveSourceTransaction
open FifthRecursiveSourceTransaction (factorAt)
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 350000

def restore {N : ℕ} : Outcome N Word → Outcome N Word
  | .row (a::tail) => .row ({ a with algebraic := (a.parent,1)::a.algebraic }::tail)
  | .row [] => .row []
  | .failed => .failed
  | .factor d h => .factor d h

def internalize {N : ℕ} (r : Result N Unit) : Result N Unit :=
  ⟨{ r.attempt with completedRow := false }, r.next, restore r.outcome⟩

theorem internalize_point (N p y Y a b : ℕ) (v : ℕ×ℕ) (rat alg : Report)
    (out : Outcome N (List Word)) :
    internalize (ReachedFloorTrialDraft.fixed N p y Y a b v rat alg out) =
      LateInternalActualTrial.point N y Y a b v (fun _ => ()) (fun _ => rat) (fun _ => alg)
        (fun rr aa => ((),commit N p v rr aa out)) := by
  have unchanged (rep : Report) (has : globalFactor N rep≠none) :
      restore (factorAt rep has) = factorAt rep has := by
    cases h : globalFactor N rep with
    | none => exact (has h).elim
    | some d =>
      rw [factorAt_eq N rep has d h]
      rfl
  by_cases raw : rawChecks v
  · by_cases rf : globalFactor N rat≠none
    · simp only [ReachedFloorTrialDraft.fixed,FifthRecursiveSourceTransaction.point,
        LateInternalActualTrial.point,if_pos raw,dif_pos rf,internalize,unchanged]
    · by_cases rp : accepts y a rat.factors
      · by_cases af : globalFactor N alg≠none
        · simp only [ReachedFloorTrialDraft.fixed,FifthRecursiveSourceTransaction.point,
            LateInternalActualTrial.point,if_pos raw,dif_neg rf,if_pos rp,dif_pos af,internalize,unchanged]
        · by_cases ap : accepts Y b alg.factors
          · simp only [ReachedFloorTrialDraft.fixed,FifthRecursiveSourceTransaction.point,
              LateInternalActualTrial.point,if_pos raw,dif_neg rf,if_pos rp,dif_neg af,if_pos ap]
            cases out <;> rfl
          · simp only [ReachedFloorTrialDraft.fixed,FifthRecursiveSourceTransaction.point,
              LateInternalActualTrial.point,if_pos raw,dif_neg rf,if_pos rp,dif_neg af,if_neg ap]
            rfl
      · simp only [ReachedFloorTrialDraft.fixed,FifthRecursiveSourceTransaction.point,
          LateInternalActualTrial.point,if_pos raw,dif_neg rf,if_neg rp]
        rfl
  · simp only [ReachedFloorTrialDraft.fixed,FifthRecursiveSourceTransaction.point,
      LateInternalActualTrial.point,if_neg raw]
    rfl

def algebraic (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N i : ℕ) (high : Bool) (a : ℕ) : Reader Report :=
  if i≤upper k N then
    if high then
      if h : 0<a ∧ a≤N^3 then
        (ReachedFastGateDraft.combinedReader rh grh NativeLiteralPrimeTest.test
          (N^3) N.size (2^lower k N) (2^i) N.size a h.1).bind
          fun t => .done ((⟨some t,none⟩ : TreeResult a).report (2^i))
      else .done ((⟨none,none⟩ : TreeResult a).report (2^i))
    else ReachedFloorTrialDraft.rational rh grh N (2^i) a
  else .done ((⟨none,none⟩ : TreeResult a).report (2^i))

theorem algebraic_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N i : ℕ) (high : Bool) (a : ℕ) (pay : Report → ℝ) :
    (algebraic rh grh k N i high a).mean pay =
      avg (fun t : LateInternalExecutedAlgebraic.Coins k N =>
        pay ((LateInternalExecutedAlgebraic.report k N i high a t).report (2^i))) := by
  by_cases room : i≤upper k N
  · cases high with
    | false =>
      rw [ReachedAlgebraicAddressDraft.low k N i a room (fun t => pay (t.report (2^i)))]
      simpa only [algebraic, if_pos room, Bool.false_eq_true, if_false] using
        ReachedFloorTrialDraft.rational_mean rh grh N (2^i) a pay
    | true =>
      by_cases fit : 0<a ∧ a≤N^3
      · have prime : NativeLiteralPrimeTest.test = (fun v => decide v.Prime) := by
          funext v
          exact Bool.eq_iff_iff.mpr
            ((NativeLiteralPrimeTest.correct rh grh v).trans decide_eq_true_iff.symm)
        rw [ReachedAlgebraicAddressDraft.high k N i a room fit (fun t => pay (t.report (2^i)))]
        simp only [algebraic, if_pos room, if_true, dif_pos fit, prime, mean_bind, mean,
          FastEllipticTreeGate.report]
        exact ReachedFastGateDraft.combined_mean rh grh (fun v => decide v.Prime)
          (N^3) N.size (2^lower k N) (2^i) N.size a fit.1 fit.2
          (fun t => pay ((⟨some t,none⟩ : TreeResult a).report (2^i)))
      · rw [ReachedAlgebraicAddressDraft.project k N i a true room (fun t => pay (t.report (2^i)))]
        simp only [algebraic, if_pos room, if_true, dif_neg fit, mean,
          LateInternalExecutedAlgebraic.localReport, avg_const]
  · simp only [algebraic, if_neg room, mean, LateInternalExecutedAlgebraic.report,
      dif_neg room, avg_const]

abbrev GR (N : ℕ) := MainExecutedGateJoin.RatCoins N
abbrev GA (k N : ℕ) := LateInternalExecutedAlgebraic.Coins k N
abbrev Leaf (k N e Q r p : ℕ) (s : ZMod p) (C : Type) :=
  LocalBlock k N e Q r p s (GR N) (GA k N) C
abbrev Rank (k N e Q r p : ℕ) (s : ZMod p) :=
  Fin (FifthOwnRawSearch.rankSpace (domain k N e Q r p s).card)

def slope (q : ℕ) (v : ℕ×ℕ) : ZMod q := (v.1:ZMod q)*(v.2:ZMod q)⁻¹

def descendList (k N : ℕ) (bad : ℤ)
    (child : ∀ q : ℕ,ZMod q → Reader (Outcome N Word))
    (v : ℕ×ℕ) (alg : Report) : Reader (Outcome N (List Word)) :=
  ReachedFloorTrialDraft.childrenReader (fun q => child q (slope q v)) (childrenRoom N)
    (ordered (2^lower k N) bad alg.factors)

def childBook {N : ℕ} {C : Type} (k : ℕ) (bad : ℤ)
    (child : ∀ q : ℕ,ZMod q → C → Outcome N Word)
    (v : ℕ×ℕ) (alg : Report) (t : Tape C (childrenRoom N)) : Outcome N (List Word) :=
  (MainInternalChildLoop.run (fun (_ : Unit) q c => ((),child q (slope q v) c))
    (childrenRoom N) (ordered (2^lower k N) bad alg.factors) t ()).2

/-- At the last genuine internal box, every verified factor is already
at the terminal cutoff, so there is no fresh child address to read. -/
theorem terminal_children {k N e a : ℕ} (base : cut k N e=lower k N)
    (bad : ℤ) (v : ℕ×ℕ) (alg : Report) (verified : accepts (2^cut k N e) a alg.factors)
    (child : ∀ q : ℕ,ZMod q → Reader (Outcome N Word))
    {C : Type} (book : ∀ q : ℕ,ZMod q → C → Outcome N Word) (t : Tape C (childrenRoom N)) :
    descendList k N bad child v alg = .done (.row []) ∧ childBook k bad book v alg t = .row [] := by
  have empty : ordered (2^lower k N) bad alg.factors = [] := by
    cases h : ordered (2^lower k N) bad alg.factors with
    | nil => rfl
    | cons q qs =>
      have hq : q∈ordered (2^lower k N) bad alg.factors := by
        rw [h]
        exact List.mem_cons_self
      obtain ⟨lo,_,m,entry⟩ := MainInternalChildLoop.orderedEntry hq
      have hi := (verified.2.1 (q,m) entry).2.1
      rw [base] at hi
      exact ((Nat.not_lt_of_ge hi) lo).elim
  constructor
  · simp only [descendList, empty, ReachedFloorTrialDraft.childrenReader]
  · simp only [childBook, empty, MainInternalChildLoop.run, Prod.snd]

theorem descendList_mean {N : ℕ} {C : Type} [Fintype C] [Nonempty C]
    (k : ℕ) (bad : ℤ)
    (reader : ∀ q : ℕ,ZMod q → Reader (Outcome N Word))
    (book : ∀ q : ℕ,ZMod q → C → Outcome N Word)
    (law : ∀ q s, ∀ pay : Outcome N Word → ℝ, (reader q s).mean pay =
      avg (fun c => pay (book q s c)))
    (v : ℕ×ℕ) (alg : Report) (pay : Outcome N (List Word) → ℝ) :
    (descendList k N bad reader v alg).mean pay =
      avg (fun t : Tape C (childrenRoom N) => pay (childBook k bad book v alg t)) :=
  ReachedFloorTrialDraft.children_mean (fun q => reader q (slope q v))
    (fun q c => book q (slope q v) c) (fun q g => law q (slope q v) g)
    (childrenRoom N) (ordered (2^lower k N) bad alg.factors) pay

def atRank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N e n p Q r : ℕ) (s : ZMod p) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (child : ∀ q : ℕ,ZMod q → Reader (Outcome N Word))
    (rank : Rank k N e Q r p s) : Reader (Result N Unit) :=
  match PhysicalStripRank.decode p (M N) (width k N e) Q r s.val rank.val with
  | none => .done ⟨reject,(),.failed⟩
  | some v =>
    let a := r*v.2-Q*v.1
    let b := FieldIncidences.norm F v/p
    let i := cut k N e
    let high := decide (MainInternalRationalOddsScale.high N e)
    (ReachedFloorTrialDraft.pointReader N p (y N) (2^i) a b v
      (ReachedFloorTrialDraft.rational rh grh N (y N) a) (algebraic rh grh k N i high b)
      (descendList k N bad child v)).bind fun z => .done (internalize z)

def trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N e n p Q r : ℕ) (s : ZMod p) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (child : ∀ q : ℕ,ZMod q → Reader (Outcome N Word)) : Reader (Result N Unit) :=
  (ReachedStripDigit.read (M:=M N) (V:=width k N e) (Q:=Q) (r:=r) rh grh s
    (size:=(domain k N e Q r p s).card) rfl).bind
    (atRank rh grh k N e n p Q r s F bad child)

def floorTrial (k N e n p Q r : ℕ) (s : ZMod p)
    (F : FieldIncidences.Form (n+2)) (bad : ℤ) {C : Type}
    (book : ∀ q : ℕ,ZMod q → C → Outcome N Word)
    (t : Leaf k N e Q r p s C) : Result N Unit :=
  LateInternalFloorTrial.trial k e p s (LateInternalExecutedRecognition.internal k N n Q r F) bad
    (fun (_ : Unit) q t c => ((),book q t c)) () t

theorem trial_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N e n p Q r : ℕ) (s : ZMod p) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    {C : Type} [Fintype C] [Nonempty C]
    (reader : ∀ q : ℕ,ZMod q → Reader (Outcome N Word))
    (book : ∀ q : ℕ,ZMod q → C → Outcome N Word)
    (law : ∀ q s, ∀ pay : Outcome N Word → ℝ, (reader q s).mean pay =
      avg (fun c => pay (book q s c)))
    (pay : Result N Unit → ℝ) :
    (trial rh grh k N e n p Q r s F bad reader).mean pay =
      avg (fun t : Leaf k N e Q r p s C => pay (floorTrial k N e n p Q r s F bad book t)) := by
  letI : Nonempty (Tape C (childrenRoom N)) :=
    MainInternalRecursiveExecution.tapeNonempty C (childrenRoom N)
  let T := GR N × (GA k N × Tape C (childrenRoom N))
  have at_mean (rank : Rank k N e Q r p s) :
      (atRank rh grh k N e n p Q r s F bad reader rank).mean pay =
        avg (fun t : T => pay (floorTrial k N e n p Q r s F bad book (rank,t))) := by
    cases h : PhysicalStripRank.decode p (M N) (width k N e) Q r s.val rank.val with
    | none => simp only [atRank, floorTrial, LateInternalFloorTrial.trial, h, mean, avg_const]
    | some v =>
      simp only [atRank, h, mean_bind, mean]
      let a := r*v.2-Q*v.1
      let b := FieldIncidences.norm F v/p
      let i := cut k N e
      let high := decide (MainInternalRationalOddsScale.high N e)
      let ratBook (g : GR N) := (MainExecutedRationalGate.report N (y N) a g).report (y N)
      let algBook (g : GA k N) := (LateInternalExecutedAlgebraic.report k N i high b g).report (2^i)
      let child := childBook k bad book v
      calc
        _ = avg (fun t : T => pay (internalize (ReachedFloorTrialDraft.fixed N p (y N) (2^i) a b v
            (ratBook t.1) (algBook t.2.1) (child (algBook t.2.1) t.2.2)))) :=
          ReachedFloorTrialDraft.point_mean N p (y N) (2^i) a b v ratBook algBook child
            (ReachedFloorTrialDraft.rational rh grh N (y N) a) (algebraic rh grh k N i high b)
            (descendList k N bad reader v)
            (ReachedFloorTrialDraft.rational_mean rh grh N (y N) a)
            (algebraic_mean rh grh k N i high b) (descendList_mean k bad reader book law v)
            (fun z => pay (internalize z))
        _ = _ := by
          simp_rw [internalize_point]
          simp only [floorTrial, LateInternalFloorTrial.trial, h]
          rfl
  erw [trial, mean_bind, ReachedStripDigit.exact_read (M:=M N) (V:=width k N e) (Q:=Q) (r:=r)
    rh grh s (size:=(domain k N e Q r p s).card) rfl, SmallFactorFairBlocks.digit_mean]
  change avg (fun rank : Rank k N e Q r p s =>
    (atRank rh grh k N e n p Q r s F bad reader rank).mean pay) = _
  simp_rw [at_mean]
  exact (avg_prod (fun rank (t : T) =>
    pay (floorTrial k N e n p Q r s F bad book (rank,t)))).symm

def live (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N e n p Q r : ℕ) (s : ZMod p) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (child : ∀ q : ℕ,ZMod q → Reader (Outcome N Word)) : Reader (Calls × Outcome N Word) :=
  ReachedFloorCounterDraft.drive (trial rh grh k N e n p Q r s F bad child)
    (rawCount k N e) (algCount k N e) (candCount N)

theorem live_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N e n p Q r : ℕ) (s : ZMod p) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    {C : Type} [Fintype C] [Nonempty C]
    (reader : ∀ q : ℕ,ZMod q → Reader (Outcome N Word))
    (book : ∀ q : ℕ,ZMod q → C → Outcome N Word)
    (law : ∀ q s, ∀ pay : Outcome N Word → ℝ, (reader q s).mean pay =
      avg (fun c => pay (book q s c)))
    (pay : Calls × Outcome N Word → ℝ) :
    (live rh grh k N e n p Q r s F bad reader).mean pay =
      avg (fun t : Tape (Leaf k N e Q r p s C) (rawCount k N e) =>
        let z := LateInternalFloorTrial.frame k e p s (LateInternalExecutedRecognition.internal k N n Q r F)
          bad (fun (_ : Unit) q s c => ((),book q s c)) t ()
        pay (z.1,z.2.2)) := by
  letI : Nonempty (Fin (FifthOwnRawSearch.rankSpace (domain k N e Q r p s).card)) :=
    ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  letI : Nonempty (Tape C (childrenRoom N)) :=
    MainInternalRecursiveExecution.tapeNonempty C (childrenRoom N)
  exact ReachedFloorCounterDraft.counted_mean (floorTrial k N e n p Q r s F bad book)
    (trial rh grh k N e n p Q r s F bad reader)
    (trial_mean rh grh k N e n p Q r s F bad reader book law)
    (rawCount k N e) (algCount k N e) (candCount N) pay

end ReachedInternalLiveDraft

set_option linter.hashCommand false in
#print axioms ReachedInternalLiveDraft.live_mean
set_option linter.hashCommand false in
#print axioms ReachedInternalLiveDraft.terminal_children
