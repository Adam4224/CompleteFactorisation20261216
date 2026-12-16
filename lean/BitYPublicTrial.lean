module

public import BitYPublicRestore

@[expose] public section

/-! Concrete call site for the public transaction at one frame.
The local bound and the candidate-dependent callback bound are kept
separate through the entire retry driver. -/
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

structure Context where
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  fee : ℕ
  tick : ℕ
  N : ℕ
  S : Schedule
  Q : ℕ
  r : ℕ
  n : ℕ
  F : FieldIncidences.Form n
  bad : ℤ
  t : T
  v : T
  sched : RSchedule S t
  field : RField n F v

def packed (C : Context) := T.pair (num C.fee) (.pair (num C.tick)
  (.pair (num C.N) (.pair C.t (.pair (num C.Q) (.pair (num C.r)
    (.pair (num C.n) (.pair C.v (.pair (integer C.bad) .nil))))))))

def skip : ℕ → T → T
  | 0,e => e
  | n+1,e => .snd (skip n e)
def get (i : ℕ) (e : T) := T.fst (skip i e)
def input (C : Context) (t u g : T) (bits : List Bool) :=
  T.pair (packed C) (.pair t (.pair u (.pair g (.bits bits))))

def one (run : T) : T :=
  let data' := T.fst .arg
  let S := get 3 data'
  let R := get 1 .arg
  (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app run (.literal .nil)) (.literal .nil)) (get 0 data')) (get 2 data')) (get 0 S)) (get 0 R)) (get 1 S)) (get 2 R)) (get 2 .arg)) (get 4 data')) (get 5 data')) (get 6 data')) (get 7 data')) (get 8 data')) (get 3 .arg))

abbrev Child (N : ℕ) := ∀ q : ℕ, ZMod q → Pay (Outcome N Word)
abbrev RChild (N : ℕ) := Arrow RN fun q => Arrow (RZ q) fun _ => RPay (OutcomeR N RWord)
abbrev TrialRule := Arrow (BitXCode.Erased RiemannHypothesis) fun _ =>
  Arrow (BitXCode.Erased CharacterAbel.GRH) fun _ => Arrow RN fun _ => Arrow RN fun N =>
  Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => Arrow RMode fun _ =>
  Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun {n} => Arrow (RField n) fun _ =>
  Arrow RI fun _ => Arrow (RChild N) fun _ => RPay (RResult N)

def ChildCalls (on : Prop) (child : Child N) (g : T) (K : ℕ) :=
  ∀ q, ∃ f i, Call g (num q) f i ∧ ∀ s : ZMod q, ∃ h j, Call f (residue q s) h j ∧
    ∀ bits, ∃ v k, Call h (.bits bits) v k ∧ ROutcome N RWord (child q s bits) v ∧
      (on → i+j+k ≤ K ∧ (child q s bits).1 ≤ K)

theorem child_correct {on : Prop} {child : Child N} {g : T} {K : ℕ}
    (h : ChildCalls on child g K) : RChild N child g := by
  rintro q _ rfl
  obtain ⟨f,i,hf,u⟩ := h q
  refine ⟨f,hf.value,?_⟩
  rintro s _ rfl
  obtain ⟨w,j,hw,v⟩ := u s
  refine ⟨w,hw.value,?_⟩
  intro bits t ht
  obtain rfl := input_eq ht
  obtain ⟨_,_,e,r,_⟩ := v bits
  exact ⟨_,e.value,r⟩

def once (C : Context) (R : Frame) (m : Mode) (child : Child C.N) :=
  trial C.rh C.grh C.fee C.N C.S.height R.width C.S.base R.child m C.Q C.r C.F C.bad child

def Ready (on : Prop) (run : T) (C : Context) (own : ℕ) :=
  ∀ (R : Frame), R ∈ C.S.first :: C.S.tail → ∀ t, RFrame R t →
    ∀ (m : Mode), 0 < m.prime → m.prime ≤ R.parent → ∀ u, RMode m u →
    ∀ (child : Child C.N) g K, ChildCalls on child g K → ∀ bits ρ,
    ∃ f j, Within (one run) (.pair (input C t u g bits) ρ) f j ∧
      Drive.Runs on (once C R m child) f own ((C.N.size+1)*K) ∧ (on → j ≤ own)

theorem ready_correct {run : T} (htrial : ∀ ρ, Realizes TrialRule trial run ρ)
    (C : Context) : Ready False run C 0 := by
  intro R _ t hr m _ _ u hm child g K h bits ρ
  let e := T.pair (input C t u g bits) ρ
  have arg : Within .arg e (input C t u g bits) 2 := .arg
  have a0 := (htrial e).app (a:=C.rh) (d:=(.literal .nil)) ⟨_,.literal,rfl⟩
  have a1 := a0.app (a:=C.grh) (d:=(.literal .nil)) ⟨_,.literal,rfl⟩
  have a2 := a1.app (a:=C.fee) (d:=(get 0 (.fst .arg))) ⟨_,arg.left.left.value,rfl⟩
  have a3 := a2.app (a:=C.N) (d:=(get 2 (.fst .arg))) ⟨_,arg.left.right.right.left.value,rfl⟩
  have a4 := a3.app (a:=C.S.height) (d:=(get 0 (get 3 (.fst .arg)))) ⟨_,arg.left.right.right.right.left.fst.value,C.sched.1⟩
  have a5 := a4.app (a:=R.width) (d:=(get 0 (get 1 .arg))) ⟨_,arg.right.left.fst.value,hr.1⟩
  have a6 := a5.app (a:=C.S.base) (d:=(get 1 (get 3 (.fst .arg)))) ⟨_,arg.left.right.right.right.left.snd.fst.value,C.sched.2.1⟩
  have a7 := a6.app (a:=R.child) (d:=(get 2 (get 1 .arg))) ⟨_,arg.right.left.snd.snd.fst.value,hr.2.2.1⟩
  have a8 := a7.app (a:=m) (d:=(get 2 .arg)) ⟨_,arg.right.right.left.value,hm⟩
  have a9 := a8.app (a:=C.Q) (d:=(get 4 (.fst .arg))) ⟨_,arg.left.right.right.right.right.left.value,rfl⟩
  have a10 := a9.app (a:=C.r) (d:=(get 5 (.fst .arg))) ⟨_,arg.left.right.right.right.right.right.left.value,rfl⟩
  have a11 := a10.app (a:=C.n) (d:=(get 6 (.fst .arg))) ⟨_,arg.left.right.right.right.right.right.right.left.value,rfl⟩
  have a12 := a11.app (a:=C.F) (d:=(get 7 (.fst .arg))) ⟨_,arg.left.right.right.right.right.right.right.right.left.value,C.field⟩
  have a13 := a12.app (a:=C.bad) (d:=(get 8 (.fst .arg))) ⟨_,arg.left.right.right.right.right.right.right.right.right.left.value,rfl⟩
  have a14 := a13.app (a:=child) (d:=(get 3 .arg)) ⟨_,arg.right.right.right.left.value,child_correct h⟩
  obtain ⟨f,ev,w⟩ := a14
  obtain ⟨j,hj⟩ := BitXHeap.Tree.counted ev
  refine ⟨_,_,exact_cost hj,?_,False.elim⟩
  intro xs
  obtain ⟨v,hv,r⟩ := w xs _ (bool_bits xs)
  obtain ⟨k,hk⟩ := app_call hv
  exact ⟨_,_,hk,r,False.elim⟩

end Mounted
end BitYPublic
#print axioms BitYPublic.Mounted.ready_correct
