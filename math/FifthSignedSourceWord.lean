module

public import FifthPhysicalRecursiveSource
public import FifthRecursiveSourceTransaction
public import PublicAnchorGuards
public import MainReturnedWord

@[expose] public section

/-! Astra 6.2. A returned fifth source keeps its actual field occurrence
and signed rational correction for the public dependency archive. -/
noncomputable section
namespace FifthSignedSourceWord
open Filter Finset FifthWindowCase FifthIncoming FifthOwnRationalPopulation MainRoutedSchedule
open FifthIncomingNormalization PrivateWindowMinimum MainTopRecursiveInterface
open FifthPrintedStoppedSource FifthRecursiveSourceChildren FifthRecursiveSourceExecution
open FifthRecursiveSourceSearch FifthPhysicalRecursiveSource MainInternalChildLoop MainInternalDepthFirst
open FifthPrintedGateWiring (Report accepts rationalArgument algebraicArgument rawChecks)
open FifthOwnRawSearch (ranks)
open MainInternalRequestLoop (Word)
open MainParentChildIncidences (tapeForm)
open MainInternalRecursiveExecution (Recognizers GateBounds)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 6400000
universe u

inductive RationalKey
  | sign
  | prime (p : ℕ)
  | denominator (fieldOccurrence : ℕ)
  deriving DecidableEq

structure StampedWord (n : ℕ) where
  fieldOccurrence : ℕ
  Q : ℕ
  r : ℕ
  form : FieldIncidences.Form (n+2)
  sourcePrime : ℕ
  word : Word

def stamp {N n : ℕ} (fieldOccurrence p Q r : ℕ) (F : FieldIncidences.Form (n+2)) :
    Outcome N Word→Outcome N (StampedWord n)
  | .failed => .failed
  | .factor d checked => .factor d checked
  | .row word => .row ⟨fieldOccurrence,Q,r,F,p,word⟩

@[simp] theorem stampFlag {N n : ℕ} (fieldOccurrence p Q r : ℕ) (F : FieldIncidences.Form (n+2))
    (out : Outcome N Word) : (stamp fieldOccurrence p Q r F out).failedFlag=out.failedFlag := by cases out <;> rfl

def run {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (fieldOccurrence : ℕ) (reserve : ℚ) (bits : List (SourceBlock N p Q r GR GA)) (initial : H) :
    H×Outcome N (StampedWord n) :=
  let replay := FifthRecursiveSourceTransaction.run S R fieldBad reserve bits initial
  (replay.1,stamp fieldOccurrence p Q r (tapeForm Q r f xs) replay.2)

@[simp] theorem runFlag {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (fieldOccurrence : ℕ) (reserve : ℚ) (bits : List (SourceBlock N p Q r GR GA)) (initial : H) :
    (run S R fieldBad fieldOccurrence reserve bits initial).2.failedFlag=
      (FifthRecursiveSourceExecution.run S R fieldBad reserve bits initial).2.failedFlag := by
  simp only [run,stampFlag,FifthRecursiveSourceTransaction.runView]

def correction (fieldOccurrence : ℕ) (atom : MainInternalRequestLoop.Atom) : List (RationalKey×ℤ) :=
  (.sign,1)::(.denominator fieldOccurrence,1)::atom.rational.map (fun (p,e)=>(.prime p,-(e:ℤ)))

/-- The source correction has negative sign and uses its own occurrence's
denominator. The ordinary prime keys come from the divided rational list. -/
theorem sourceResidue {N p Q r u : ℕ} (v : Point)
    (h : Q*v.1+p*u=r*v.2) (qU : IsUnit (Q : ZMod N)) (uU : IsUnit (u : ZMod N))
    (pU : IsUnit (p : ZMod N)) :
    let atom := (v.1 : ZMod N)-(v.2 : ZMod N)*PublicAnchorGuards.point N r Q
    IsUnit atom ∧ (-(Q : ZMod N)*(u : ZMod N)⁻¹)*atom=(p : ZMod N) := by
  intro atom
  have qeval : (Q : ZMod N)*PublicAnchorGuards.point N r Q=(r : ZMod N) := by
    exact_mod_cast (PublicAnchorGuards.denominator_point (N:=N) (r:ℤ) (Q:ℤ) (by exact_mod_cast qU))
  have eq := congrArg (fun k : ℕ=>(k : ZMod N)) h
  push_cast at eq
  have hx : (Q : ZMod N)*atom=-((p : ZMod N)*(u : ZMod N)) := by
    dsimp only [atom]
    calc
      _ = (Q : ZMod N)*(v.1 : ZMod N)-(v.2 : ZMod N)*((Q : ZMod N)*PublicAnchorGuards.point N r Q) := by ring
      _ = -((p : ZMod N)*(u : ZMod N)) := by rw [qeval,mul_comm (v.2 : ZMod N) (r : ZMod N),←eq]; ring
  have left : IsUnit ((Q : ZMod N)*atom) := by
    rw [hx]
    exact (pU.mul uU).neg
  refine ⟨isUnit_of_mul_isUnit_right left,?_⟩
  calc
    _ = -((Q : ZMod N)*atom)*(u : ZMod N)⁻¹ := by ring
    _ = _ := by rw [hx,neg_neg,mul_assoc,ZMod.mul_inv_of_unit _ uU,mul_one]

private theorem reachedRow {N : ℕ} {H G : Type*} (D : Finset Point)
    (call : H→Block D G→Attempt) (abortState : H→Block D G→H)
    (finish : H→Point→G→H×Outcome N Word) (state : H) (bits : Block D G) (W : Word)
    (returned : (MainInternalRequestLoop.execute D call abortState finish state bits).2=.row W) :
    ∃ v,ranks D bits.1=some v ∧ (call state bits).verified=true ∧ (finish state v bits.2).2=.row W := by
  unfold MainInternalRequestLoop.execute at returned
  dsimp only at returned
  split at returned
  · contradiction
  · split at returned
    · rename_i t
      cases dec : ranks D bits.1 with
      | none => simp only [dec,Option.elim] at returned <;> contradiction
      | some v => exact ⟨v,rfl,t,by simpa only [dec,Option.elim] using returned⟩
    · contradiction

theorem trialHead {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) (W : Word)
    (returned : (runTrial S R fieldBad state bits).2=.row W) :
    ∃ (v : Point) (children : List Word),
      ranks (MainRoutedRaw.domain N 4 p Q r) bits.1=some v ∧ rawChecks v ∧
      accepts (rationalCutoff N) (rationalArgument p Q r v) (rationalReport S state v bits.2.1).factors ∧
      accepts (childCeiling N 4) (algebraicArgument n Q r f xs v)
        (algebraicReport S state v bits.2.1 bits.2.2.1).factors ∧
      W=⟨p,v,(rationalReport S state v bits.2.1).factors,
        (algebraicReport S state v bits.2.1 bits.2.2.1).factors⟩::children.flatten := by
  obtain ⟨v,rank,verified,completeRow⟩ := reachedRow _ _ _ _ state bits W returned
  let rat := rationalReport S
  let alg := fun k v g (a : GA×SourceTape N Q r GR GA)=>algebraicReport S k v g a.1
  let finish := fun k v g (a : GA×SourceTape N Q r GR GA)=>!(complete S R fieldBad k v (g,a)).2.failedFlag
  have reports := MainRoutedGate.verifiedReports (win:=4) (p:=p) f xs rat alg finish state bits v rank verified
  let continued := descendants R fieldBad v (alg state v bits.2.1 bits.2.2).factors
    (S.enter state v bits.2.1 bits.2.2.1) bits.2.2.2
  change sourceCommit N p v (rat state v bits.2.1) (alg state v bits.2.1 bits.2.2) continued.2=.row W at completeRow
  cases c : continued.2 with
  | failed => simp only [c,sourceCommit] at completeRow <;> contradiction
  | factor d hd => simp only [c,sourceCommit] at completeRow <;> contradiction
  | row children =>
    simp only [c,sourceCommit] at completeRow
    exact ⟨v,children,rank,reports.1,reports.2.1,reports.2.2,Outcome.row.inj completeRow.symm⟩

/-- Verify the modular signed source identity for the actual committed
head, using only the roughness and setup unit guards. -/
theorem trialHeadResidue {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} [NeZero N] (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) (W : Word)
    (prime : p.Prime) (ple : p≤2^topBits N) (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N)
    (rle : rationalCutoff N≤2^topBits N) (pQ : p<Q) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (qU : IsUnit (Q : ZMod N))
    (returned : (runTrial S R fieldBad state bits).2=.row W) :
    ∃ a tail, W=a::tail ∧ a.parent=p ∧
      let x := (a.point.1 : ZMod N)-(a.point.2 : ZMod N)*PublicAnchorGuards.point N r Q
      IsUnit x ∧ (-(Q : ZMod N)*(SmallPart.value a.rational : ZMod N)⁻¹)*x=(p : ZMod N) := by
  obtain ⟨v,children,rank,raw,rat,_alg,word⟩ := trialHead S R fieldBad state bits W returned
  let a : MainInternalRequestLoop.Atom := ⟨p,v,(rationalReport S state v bits.2.1).factors,
    (algebraicReport S state v bits.2.1 bits.2.2.1).factors⟩
  let u := SmallPart.value a.rational
  have vr : v∈MainRoutedRaw.domain N 4 p Q r := FifthPrintedGateWiring.decodedInDomain rank
  have vR := MainRoutedGate.rationalVerifiedPoint (win:=4) prime hQ hr pQ vr raw rat
  unfold MainRoutedRaw.rationalPoints at vR
  obtain ⟨_,_,_,_,_,k,_hk,identity⟩ := @physical (rationalCutoff N) (fieldHeight N) (sourceWidth N 4)
    p Q r prime.pos hQ hr v vR
  have uk : u=k := by
    change SmallPart.value (rationalReport S state v bits.2.1).factors=k
    rw [rat.2.2]
    unfold rationalArgument
    rw [←identity,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ prime.pos]
  have ps : IsUnit (p : ZMod N) := (ZMod.isUnit_iff_coprime p N).mpr (prime.coprime_iff_not_dvd.mpr (rough p prime ple))
  have sm : SmoothIntervals.smooth (rationalCutoff N) u := by
    dsimp only [u,a]
    rw [rat.2.2]
    exact FifthPrintedGateWiring.acceptsSmooth rat
  have uc : u.Coprime N := PublicAnchorGuards.coprime_of_smooth_rough _ _ _
    (fun q pr d=>(Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp sm q pr d)).trans rle)
    (fun q pr d=>lt_of_not_ge (fun h=>rough q pr h d))
  have identity' : Q*v.1+p*u=r*v.2 := by rw [uk]; exact identity
  exact ⟨a,children.flatten,word,rfl,sourceResidue v identity' qU
    ((ZMod.isUnit_iff_coprime u N).mpr uc) ps⟩

/-- A completed source archive carries the original instance, the original
private tag and the verified signed head identity. -/
theorem returnedHeadResidue {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} [NeZero N] (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) (fieldOccurrence : ℕ)
    (reserve : ℚ) (state : H) (bits : List (SourceBlock N p Q r GR GA)) (out : StampedWord n)
    (prime : p.Prime) (ple : p≤2^topBits N) (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N)
    (rle : rationalCutoff N≤2^topBits N) (pQ : p<Q) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (qU : IsUnit (Q : ZMod N))
    (returned : (run S R fieldBad fieldOccurrence reserve bits state).2=.row out) :
    out.fieldOccurrence=fieldOccurrence ∧ out.Q=Q ∧ out.r=r ∧ out.form=tapeForm Q r f xs ∧ out.sourcePrime=p ∧
    ∃ a tail,out.word=a::tail ∧ a.parent=p ∧
    let x := (a.point.1 : ZMod N)-(a.point.2 : ZMod N)*PublicAnchorGuards.point N r Q
    IsUnit x ∧ (-(Q : ZMod N)*(SmallPart.value a.rational : ZMod N)⁻¹)*x=(p : ZMod N) := by
  unfold run at returned
  simp only [FifthRecursiveSourceTransaction.runView] at returned
  cases row : (FifthRecursiveSourceExecution.run S R fieldBad reserve bits state).2 with
  | failed => simp only [row,stamp] at returned <;> contradiction
  | factor d checked => simp only [row,stamp] at returned <;> contradiction
  | row W =>
    simp only [row,stamp,Outcome.row.injEq] at returned
    subst out
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    unfold FifthRecursiveSourceExecution.run at row
    obtain ⟨k,b,_,trialRow⟩ := MainReturnedWord.stoppedRow _ _ _ _ _ _ _ row
    exact trialHeadResidue S R fieldBad k b W prime ple rough rle pQ hQ hr qU trialRow
/-- The original private norm leads to the same stopped bound for the
single-transaction, field-stamped source word. -/
theorem onePhysicalStamped (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (deg : n+2=mainDegree N) (height : 4≤M N) (odd : Odd N),
    0<N → ¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2)) (monic : b.Monic) (irr : Irreducible b) (bd : b.natDegree=n+2),
    let base := physicalBase N n height odd b irr bd
    let A := asInternal deg monic irr bd base
    ∀ (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀ (xs : List (Option ℤ)),xs.length=n+2 →
    ∀ (z : KalaiClassLaw.Reduced N),z∈represented (MainFivePrivateClasses.mask A base.form Q r xs) →
    ∀ p : ℕ,printedWindow N p → p∣z.a →
    let f := OriginalMainLocalCount.fieldForm A Q r
    ∀ {H GR GA : Type u} [Fintype GR] [Fintype GA] [Nonempty GR] [Nonempty GA]
      (S : SourceRecognizers N n p Q r f xs H GR GA)
      (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA)
      (fieldBad : ℤ) (fieldOccurrence : ℕ) (initial : H), SourceBounds S → GateBounds R →
    let ts := tapes (blocks (MainRoutedRaw.domain N 4 p Q r) (GR×(GA×SourceTape N Q r GR GA)))
      (FifthPrintedRawQuota.rawCap reserve N)
    budgetScale N * CommonField.mass ts (fun bits=>CommonField.flag
      ((run S R fieldBad fieldOccurrence reserve bits initial).2.failedFlag))≤ts.length := by
  filter_upwards [onePhysicalSource rh grh reserve positive] with N search
  intro n deg height odd pos comp rough b monic irr bd base A Q r hQ hr xs len z rz p win divides f
    H GR GA fGR fGA nonGR nonGA S R fieldBad fieldOccurrence initial sg rg
  simpa only [runFlag] using search n deg height odd pos comp rough b monic irr bd Q r hQ hr xs len
    z rz p win divides S R fieldBad initial sg rg
end FifthSignedSourceWord
#print axioms FifthSignedSourceWord.runFlag
#print axioms FifthSignedSourceWord.trialHead
#print axioms FifthSignedSourceWord.trialHeadResidue


#print axioms FifthSignedSourceWord.returnedHeadResidue


#print axioms FifthSignedSourceWord.onePhysicalStamped
