module

public import BitYPublicTrial

@[expose] public section

/-! Frame execution from mounted parameters through the retry loop and
the head-atom restoration. Local trial work has raw multiplicity.
Descendant work has candidate multiplicity. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Drive
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls)
open BitAuxiliaryPaidDrive (bill billedCandidate)
open BitAuxiliarySourceCursor (numericCharge)
open ReachedFloorCounterDraft (zeroCalls)
open BitYPre (lt_apply mod_apply)
open CommonField (flag)
variable {N tick raw alg cand i j : ℕ} {a b x y z ρ : T}
variable {own kid M h : ℕ} {on : Prop} {g v : T} {once : Pay (Result N Unit)}
theorem conditional {c d e f p : T} {k l m n q : ℕ} {bits : List Bool}
    (runs : Runs on once g own kid)
    (hn : Within a ρ (num N) i) (ht : Within b ρ (num tick) j)
    (hg : Within c ρ g k) (hr : Within d ρ (num raw) l)
    (ha : Within e ρ (num alg) m) (hc : Within f ρ (num cand) n)
    (hw : Within p ρ (.bits bits) q) :
    ∃ y u, Within (.app (.app (.app (.app (.app (.app (.app code a) b) c) d) e) f) p) ρ y
      u ∧
      RBill (ROut N) (bill tick once raw alg cand bits) y ∧
      (on → u ≤ i+j+k+l+m+n+q+total N own kid tick raw alg cand ∧
        (bill tick once raw alg cand bits).1 ≤ fees own kid tick raw cand) := by
  obtain ⟨_,_,ev,r,_,cost⟩ := loop_run (raw:=raw) (alg:=alg) (cand:=cand) (tick:=tick)
    runs bits (originKey raw alg cand bits ρ) le_rfl
  have fin : Within body (origin raw alg cand bits (base N tick g ρ)) _ _ :=
    Within.app .lam ((indexed 3 rfl).mk ((indexed 2 rfl).mk ((indexed 1 rfl).mk Within.arg))) ev
  refine ⟨_,_,(Within.app (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app .lam hn .lam) ht .lam) hg .lam) hr .lam) ha .lam) hc .lam) hw fin),
    r,fun o => ⟨?_,(cost o).2⟩⟩
  have := (cost o).1
  unfold total
  omega


end Drive
end BitYPublic

namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Mounted
open BitYPublic.Fields (RField)
open BitAuxiliaryPaidMounted (source next internal)
open BitAuxiliaryPaidTrial (trial)
open AuxiliaryExecutedFrame (Mode restore restoreHead)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open ReachedAuxiliarySource (inPrimeInterval)
open BitYArithmetic (primeCode primePrice prime_counted primePrice_bound)
open BitYPre (le_apply lt_apply)
variable {N tick fee Q r n p q i j k : ℕ} {a b c x y z ρ : T}
open FifthRecursiveSourceTransaction (Result)
open BitAuxiliaryPaidDrive (bill)
open Drive (RResult)
open Fields (SourceRule SourceCost)
variable {C : Context} {R : Frame} {m : Mode} {t u g run : T} {K own : ℕ} {on : Prop}
  {child : Child C.N}

def frameBody (run : T) : T :=
  let ctx := T.fst .arg
  let tick := get 1 ctx
  let N := get 2 ctx
  let inv := get 2 (get 3 ctx)
  let qu := T.app (.lam quotaBody) (.mk N inv)
  let all := T.app (.app (.app (.app (.app (.app (.app Drive.code N) tick)
    (one run)) (.fst qu)) (.fst (.snd qu))) (.snd (.snd qu))) (skip 4 .arg)
  .app (.lam (close (get 2 (index 1)) (get 1 (.fst (index 1))) .arg)) all

def costRaw (N d : ℕ) := rawFromInverse d N
def chargeCost (N tick d own K : ℕ) :=
  Drive.fees own ((N.size+1)*K) tick (costRaw N d) (candidateCap N)
def frameCost (N tick d own K : ℕ) :=
  let z := chargeCost N tick d own K
  let clock := Drive.total N own ((N.size+1)*K) tick (costRaw N d) (algebraicCap N d) (candidateCap N)
  own+3*quotaCost N d+clock+30*tick.size+64*z.size+64*(tick+z).size+2*tick+z+550

def frameValue (C : Context) (R : Frame) (m : Mode) (child : Child C.N) : Pay (Outcome C.N Word) :=
  fun bits => after C.tick m
    (bill C.tick (once C R m child) (rawFromInverse C.S.inverse C.N)
      (algebraicCap C.N C.S.inverse) (candidateCap C.N) bits)

theorem frame_eq :
    BitAuxiliaryPaidPoint.extra C.tick
      (BitAuxiliaryPaidDrive.map
        (BitAuxiliaryPaidMounted.frame C.rh C.grh C.fee C.tick C.N C.S R m C.Q C.r C.F C.bad child)
        Prod.snd) = frameValue C R m child := by
  funext bits
  let z := bill C.tick (once C R m child) (rawFromInverse C.S.inverse C.N)
    (algebraicCap C.N C.S.inverse) (candidateCap C.N) bits
  have agree : (restore m : Outcome C.N Word → _) = mapRow (restoreHead m) := by
    funext x
    cases x <;> rfl
  unfold BitAuxiliaryPaidMounted.frame BitAuxiliaryPaidPoint.extra BitAuxiliaryPaidDrive.map
    frameValue after mapReply
  simp only [Option.map_map,Function.comp_def,agree]
  rfl

def Meter (on : Prop) (c ρ : T) (z : OutcomeBill N Word) (cost : ℕ) :=
  ∃ v j, Within c ρ v j ∧ ROutcome N RWord z v ∧ (on → j ≤ cost ∧ z.1 ≤ cost)

theorem frame_run (ok : Ready on run C own) (mem : R ∈ C.S.first :: C.S.tail)
    (hr : RFrame R t) (pos : 0 < m.prime) (le : m.prime ≤ R.parent) (hm : RMode m u)
    (h : ChildCalls on child g K) (bits : List Bool) (ρ : T) :
    Meter on (frameBody run) (.pair (input C t u g bits) ρ) (frameValue C R m child bits)
      (frameCost C.N C.tick C.S.inverse own K) := by
  let e := T.pair (input C t u g bits) ρ
  have a : Within .arg e (input C t u g bits) 2 := .arg
  have n := a.left.right.right.left
  have tk := a.left.right.left
  have inv := a.left.right.right.right.left.snd.snd.fst
  rw [show C.t.right.right.left=num C.S.inverse from C.sched.2.2.1] at inv
  have qu := quota_ok n inv
  obtain ⟨f,j,hf,hg,hj⟩ := ok R mem t hr m pos le u hm child g K h bits ρ
  obtain ⟨v,l,hv,rv,bd⟩ := Drive.conditional hg n tk hf qu.left qu.right.left qu.right.right
    a.right.right.right.right
  let ret := close (get 2 (index 1)) (get 1 (.fst (index 1))) .arg
  have pre := indexed 1 (ρ:=frame v ret e) (x:=input C t u g bits) rfl
  obtain ⟨z,hz,rz⟩ := close_ok hm rv pre.right.right.left pre.left.right.left Within.arg
  refine ⟨_,_,Within.app .lam hv hz,rz,fun o => ?_⟩
  obtain ⟨cost,bill'⟩ := bd o
  have start := hj o
  have s1 := Nat.size_le_size bill'
  have s2 := Nat.size_le_size (Nat.add_le_add_left bill' C.tick)
  unfold frameCost chargeCost costRaw frameValue after
  dsimp only
  omega

end Mounted
end BitYPublic
#print axioms BitYPublic.Mounted.frame_run
