module

public import BitYPublicFrame

@[expose] public section

/-! The gate in front of a recursive auxiliary request. It first checks
the prime interval, so the predicate computation is always bounded by
the mounted endpoints. -/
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

theorem Meter.mono {w : OutcomeBill N Word} (h : Meter on a ρ w i) (le : i ≤ j) :
    Meter on a ρ w j := by
  obtain ⟨z,k,u,r,h⟩ := h
  exact ⟨_,_,u,r,fun o => ⟨(h o).1.trans le,(h o).2.trans le⟩⟩

def reject (t b : T) := T.mk t (accept (.literal failed) b)
theorem reject_run {bits : List Bool} (h : Within a ρ (num tick) i)
    (u : Within b ρ (.bits bits) j) :
    Meter on (reject a b) ρ (N:=N) (tick,some (.failed,bits)) (tick+i+j+6) :=
  ⟨_,_,h.mk (accept_run Within.literal u),
    ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun _ => ⟨by omega,by dsimp; omega⟩⟩

def extra (t : T) := T.mk (add t (.fst .arg)) (.snd .arg)
theorem plus_run {w : OutcomeBill N Word} (h : Meter on a ρ w i)
    (t : ∀ v f, Within b (frame v f ρ) (num tick) j) :
    Meter on (.app (.lam (extra b)) a) ρ (tick+w.1,w.2)
      (i+j+15*tick.size+64*i.size+tick+40) := by
  obtain ⟨v,k,u,⟨_,r,rfl,rfl,hr⟩,bd⟩ := h
  let e := frame (.pair (num w.1) r) (extra b) ρ
  have aa : Within .arg e (.pair (num w.1) r) 2 := .arg
  have cost := BitYPre.add_apply (t _ _) aa.left
  refine ⟨_,_,Within.app .lam u (cost.mk aa.right),⟨_,_,rfl,rfl,hr⟩,fun o => ?_⟩
  have q := bd o
  have s := Nat.size_le_size q.2
  dsimp only
  omega

theorem Meter.yes {w : OutcomeBill N Word} (h : Meter on b ρ w j)
    (u : Within a ρ (.pair x y) i) : Meter on (.branch a c b) ρ w (i+j+1) := by
  obtain ⟨_,_,e,r,d⟩ := h
  exact ⟨_,_,u.yes e,r,fun o => ⟨by have := (d o).1; omega,by have := (d o).2; omega⟩⟩

theorem Meter.no {w : OutcomeBill N Word} (h : Meter on b ρ w j)
    (u : Within a ρ .nil i) : Meter on (.branch a b c) ρ w (i+j+1) := by
  obtain ⟨_,_,e,r,d⟩ := h
  exact ⟨_,_,u.no e,r,fun o => ⟨by have := (d o).1; omega,by have := (d o).2; omega⟩⟩

def recur (C : Context) (rows : List Frame) : Child C.N :=
  internal C.rh C.grh C.fee C.tick C.N C.S C.Q C.r C.F C.bad rows
def guarded (C : Context) (rows : List Frame) := next C.tick C.S (recur C rows)

def argLoop (ctx rows q s bits : T) :=
  T.mk ctx (.mk rows (.mk q (.mk s bits)))
def inputLoop (C : Context) (rows : T) (q : ℕ) (s : ZMod q) (bits : List Bool) :=
  T.pair (packed C) (.pair rows (.pair (num q) (.pair (residue q s) (.bits bits))))

def LoopCalls (on : Prop) (C : Context) (rows : List Frame) (r f : T) (K : ℕ) :=
  ∀ q (s : ZMod q) bits, ∃ z j, Call f (inputLoop C r q s bits) z j ∧
    ROutcome C.N RWord (recur C rows q s bits) z ∧
    (on → j≤K ∧ (recur C rows q s bits).1 ≤ K)

def gate : T :=
  let ctx := get 1 (index 3)
  let S := get 3 ctx
  let test := interval (get 1 S) (get 2 (get 3 S)) (index 2)
  let call :=  T.app (.fst (index 3))
    (argLoop ctx (skip 2 (index 3)) (index 2) (index 1) .arg)
  .branch test (reject (get 1 ctx) .arg)
    (.app (.lam (extra (get 1 (get 1 (index 4))))) call)
def wrapper := lambdas 3 gate
def bundle (f ctx r : T) := T.app (.lam wrapper) (.mk f (.mk ctx r))
def closed (C : Context) (f r ρ : T) :=
  T.pair (lambdas 2 gate) (frame (.pair f (.pair (packed C) r)) wrapper ρ)

def gateCost (tick W K : ℕ) :=
  K+15*tick.size+64*(K+50).size+tick+76*W+primeCost W+400

theorem gate_calls {f r : T} {rows : List Frame} {W : ℕ} (h : LoopCalls on C rows r f K)
    (base : C.S.base.size ≤ W) (child : C.S.first.child.size ≤ W) (ρ : T) :
    ChildCalls on (guarded C rows) (closed C f r ρ) (gateCost C.tick W K) := by
  intro q
  refine ⟨_,_,Call.body Within.lam,fun s => ⟨_,_,Call.body Within.lam,fun bits => ?_⟩⟩
  let e := frame (.bits bits) gate (frame (residue q s) (.lam gate)
    (.pair (num q) (closed C f r ρ)))
  have a : Within .arg e (.bits bits) 2 := .arg
  have z := indexed 3 (ρ:=e) (x:=.pair f (.pair (packed C) r)) rfl
  have p := indexed 2 (ρ:=e) (x:=num q) rfl
  have d := indexed 1 (ρ:=e) (x:=residue q s) rfl
  have sch := z.right.left.right.right.right.left
  have lo := sch.snd.fst
  have hi := sch.snd.snd.snd.fst.snd.snd.fst
  rw [show C.t.right.left=num C.S.base from C.sched.2.1] at lo
  rw [show C.t.right.right.right.left.right.right.left=num C.S.first.child from
    C.sched.2.2.2.1.2.2.1] at hi
  have cond := interval_ok lo hi p
  have pp : primeCost C.S.first.child.size ≤ primeCost W := by
    unfold primeCost
    gcongr
  have core : Meter on gate e (guarded C rows q s bits) (gateCost C.tick W K - 2) := by
    unfold guarded next
    split
    next yes =>
      rw [yes] at cond
      obtain ⟨v,j,hj,rv,bd⟩ := h q s bits
      have call := hj.run z.left (z.right.left.mk (z.right.right.mk (p.mk (d.mk a))))
      have inside : Meter on _ e (recur C rows q s bits) (K+50) :=
        ⟨_,_,call,rv,fun o => ⟨by have := (bd o).1; omega,by have := (bd o).2; omega⟩⟩
      have up := plus_run (tick:=C.tick) (b:=get 1 (get 1 (index 4))) (j:=16)
        inside (fun v f => (indexed 4 (ρ:=frame v f e)
          (x:=.pair _ (.pair (packed C) r)) rfl).right.left.right.left |>.mono (by omega))
      refine (up.yes cond).mono ?_
      unfold gateCost intervalCost
      have s0 := Nat.size_le_size (show K+40≤(K+1)*64 by omega)
      omega
    next no =>
      rw [Bool.eq_false_iff.mpr no] at cond
      refine ((reject_run z.right.left.right.left a).no cond).mono ?_
      unfold gateCost intervalCost
      omega
  obtain ⟨z,j,ev,rv,b⟩ := core
  exact ⟨_,_,Call.body ev,rv,fun o => by
    have := b o
    unfold gateCost at *
    omega⟩

end Mounted
end BitYPublic
#print axioms BitYPublic.Mounted.gate_calls
