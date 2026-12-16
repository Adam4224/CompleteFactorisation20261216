module

public import LateInternalRecursiveMachine
public import MainReturnedNormFactors
public import MainInternalSignedRational
import all LateInternalTrialBridge
import all MainReturnedNormFactors

@[expose] public section

/-! Astra 6.2. Every atom returned by the native limiting main driver
comes from the same field, with its verified rational list and full
absolute norm factorization after restoring the active parent. -/
noncomputable section
namespace LateInternalReturnedWord

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry
open FifthPrintedStoppedSource MainInternalChildLoop MainInternalRequestLoop
open FifthPrintedGateWiring (Report accepts rawChecks)
open FifthOwnRawSearch (ranks)
open FifthSourceIncidence (pointSlope)
open MainInternalRecursiveExecution (Recognizers)
open LateInternalRanked (domain LocalBlock complete)
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open LateInternalRecursiveMachine (Key FamilyTape legal)
open MainReturnedNormFactors (ValidNorm)
open MainInternalSignedRational (ValidRational)
open private countedEq from LateInternalTrialBridge
open private allReturned rankChecked from MainReturnedNormFactors
open LateInternalRecursiveMachine (keyAt)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 11500000
set_option maxRecDepth 25000
universe u

def Valid {d : ℕ} (N Q r : ℕ) (F : FieldIncidences.Form d) (a : Atom) : Prop :=
  ValidRational N Q r a ∧ ValidNorm F a

theorem ranked {k N n Q r e p : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (s : ZMod p) (prime : p.Prime)
    (active : 2^cut k N e<p) (gap : 2^cut k N e≤width k N e/2)
    (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N)) (root : FieldIncidences.isRoot F p s.val)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (known : ∀h q (t : ZMod q) bits W,q.Prime → FieldIncidences.isRoot F q t.val →
      (child h q t bits).2=.row W → ∀a∈W,Valid N Q r F a)
    (bits : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : H) (W : Word)
    (returned : (LateInternalRanked.run k e p s R fieldBad child bits h).2=.row W) :
    ∀a∈W,Valid N Q r F a := by
  unfold LateInternalRanked.run LateInternalTrialBridge.run at returned
  rw [countedEq] at returned
  obtain ⟨z,u,_,fired⟩ := MainReturnedWord.stoppedRow _ _ _ _ _ _ _ returned
  obtain ⟨v,rank,verified,keep⟩ := MainReturnedWord.reachedRow _ _ _ _ z u W fired
  letI : Fact p.Prime := ⟨prime⟩
  let D := domain k N e Q r p s
  let Y := 2^cut k N e
  let rr := (R.rational e p z v u.2.1).report (y N)
  let ar := (R.algebraic e p z v u.2.1 u.2.2.1).report Y
  let down := fun h' q coins=>child h' q (pointSlope q v) coins
  let qs := ordered (2^lower k N) fieldBad ar.factors
  let start := R.enter e p z v u.2.1 u.2.2.1
  let ended := MainInternalChildLoop.run down (childrenRoom N) qs u.2.2.2 start
  let rFun : H→Point→GR→Report := fun h v g=>(R.rational e p h v g).report (y N)
  let aFun : H→Point→GR→GA×Tape C (childrenRoom N)→Report :=
    fun h v g j=>(R.algebraic e p h v g j.1).report Y
  let a := fun v : Point=>r*v.2-Q*v.1
  let b := fun v : Point=>FieldIncidences.norm F v/p
  have hit : (MainRoutedGate.rankCall D N (y N) Y a b rFun aFun (fun _ _ _ _=>false) z u).verified=true := verified
  have reports:=MainRoutedGate.rankVerified D N (y N) Y a b rFun aFun (fun _ _ _ _=>false) z u v rank hit
  have rational : accepts (y N) (a v) rr.factors := reports.1
  have algebraic : accepts Y (b v) ar.factors := reports.2.1
  have inside : v∈D := FifthPrintedGateWiring.decodedInDomain rank
  have raw : rawChecks v := rankChecked D a b rFun aFun (fun _ _ _ _=>false) z u rank hit
  have checks := MainInternalNumerical.shape (y:=y N) (V:=width k N e) (z:=Y) s F hQ hr root
  have candidate := checks.2.1 v (checks.1 v inside raw rr.factors rational) ar.factors algebraic
  have incoming : p∣FieldIncidences.norm F v := (mem_filter.mp (mem_filter.mp candidate).1).2.2.1
  have full := (MainInternalRecognizedSearch.restoreParent prime active incoming ar.factors algebraic).1
  have denom : width k N e/2<v.2 := (mem_Ioc.mp (mem_product.mp (mem_filter.mp inside).1).2).1
  change commit N p v rr ar ended.2=.row W at keep
  cases done : ended.2 with
  | failed => simp only [done,commit] at keep; cases keep
  | factor d hd => simp only [done,commit] at keep; cases keep
  | row words =>
    have line : (⟨p,v,rr.factors,(p,1)::ar.factors⟩::words.flatten : Word)=W := by
      apply Outcome.row.inj
      simpa only [done,commit] using keep
    have children := MainReturnedWord.childRows down (childrenRoom N) qs u.2.2.2 start words done
    intro a ha
    rw [←line] at ha
    rcases List.mem_cons.mp ha with here|later
    · subst a
      exact ⟨rational,raw.2,(Nat.zero_le _).trans_lt denom,p,full⟩
    · obtain ⟨w,mem,inner⟩ := List.mem_flatten.mp later
      obtain ⟨q,req,k,tape,h⟩ := allReturned down children w mem
      obtain ⟨_,_,j,entry⟩ := orderedEntry req
      obtain ⟨qp,cap,jpos⟩ := algebraic.2.1 (q,j) entry
      have divides : q∣FieldIncidences.norm F v/p := by
        change q∣b v
        rw [←algebraic.2.2]
        exact MainTopChildWitness.entryDivides entry jpos
      have dv := divides.trans (Nat.div_dvd_of_dvd incoming)
      letI : Fact q.Prime := ⟨qp⟩
      have cop : v.2.Coprime q := (primeCoprime qp raw.1 (cap.trans_lt (gap.trans_lt denom))).symm
      have childRoot : FieldIncidences.isRoot F q (pointSlope q v).val := (FieldIncidences.rootAtSlope F v cop).mp dv
      exact known k q (pointSlope q v) tape w qp childRoot h a inner

theorem original {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀{n Q r : ℕ},Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀{F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ),
    ∀(fuel j : ℕ) (key : Key k N) (bits : FamilyTape k N Q r GR GA fuel j) (h : H) (W : Word),
      FieldIncidences.isRoot F key.1.val key.2.val →
      (LateInternalRecursiveMachine.run R fieldBad fuel j key bits h).2=.row W →
      ∀a∈W,Valid N Q r F a := by
  filter_upwards [LateInternalPhysicalLink.denominatorGap late,LateInternalDepths.all late] with N gaps depths
  intro n Q r hQ hr F H GR GA R fieldBad fuel
  induction fuel with
  | zero =>
    intro j key bits h W _ returned
    simp only [LateInternalRecursiveMachine.run] at returned <;> cases returned
  | succ fuel ih =>
    intro j key bits h W root returned
    let e:=levelBits k N (j+1)
    by_cases cap : key.1.val≤2^e
    swap
    · simp only [LateInternalRecursiveMachine.run,e,if_neg cap] at returned <;> cases returned
    by_cases gr : key.1.val≤2^cut k N e
    · exact ih (j+1) key (bits key).1 h W root (by
        simpa only [LateInternalRecursiveMachine.run,e,if_pos cap,if_pos gr] using returned)
    · let down := fun (z : H) q (s : ZMod q) (cs : FamilyTape k N Q r GR GA fuel (j+1))=>
        if hq : legal k N q then LateInternalRecursiveMachine.run R fieldBad fuel (j+1) (keyAt hq s) cs z
        else (z,.failed)
      have hit : (LateInternalRanked.run k e key.1.val key.2 R fieldBad down (bits key).2 h).2=.row W := by
        simpa only [LateInternalRecursiveMachine.run,e,if_pos cap,if_neg gr,down] using returned
      apply ranked R fieldBad key.2 (incomingData key.1).1 (Nat.lt_of_not_ge gr) (gaps e (depths j)) hQ hr root down
        _ (bits key).2 h W hit
      intro state q t cs words _qp goal row
      by_cases qok : legal k N q
      · exact ih (j+1) (keyAt qok t) cs state words goal (by simpa only [down,dif_pos qok] using row)
      · simp only [down,dif_neg qok] at row <;> cases row

end LateInternalReturnedWord
