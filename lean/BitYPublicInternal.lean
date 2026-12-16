module

public import BitYPublicGate

@[expose] public section

/-! Recursive descent over a bounded list of mounted frames. At a
skipped frame the cursor receives exactly the same input. -/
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
variable {W depth : ℕ} {bits : List Bool} {rows : List Frame}

def launch (run ctx R m f r b : T) :=
  T.app (.lam (frameBody run))
    (.mk ctx (.mk R (.mk m (.mk (bundle f ctx r) b))))

structure Width (S : Schedule) (W : ℕ) : Prop where
  base : S.base.size ≤ W
  parent : ∀ R ∈ S.first :: S.tail, R.parent.size ≤ W
  child : ∀ R ∈ S.first :: S.tail, R.child.size ≤ W

def launchCost (N tick d W own K : ℕ) :=
  frameCost N tick d own (gateCost tick W K)

theorem launch_run {f c₁ c₂ c₃ c₄ c₅ c₆ : T} {i₁ i₂ i₃ i₄ i₅ i₆ : ℕ}
    (ok : Ready on run C own) (width : Width C.S W)
    (mem : R ∈ C.S.first :: C.S.tail)
    (hr : RFrame R t) (pos : 0 < m.prime) (le : m.prime ≤ R.parent) (hm : RMode m u)
    (rec' : LoopCalls on C rows x f K)
    (h₁ : Within c₁ ρ (packed C) i₁) (h₂ : Within c₂ ρ t i₂)
    (h₃ : Within c₃ ρ u i₃) (h₄ : Within c₄ ρ f i₄)
    (h₅ : Within c₅ ρ x i₅) (h₆ : Within c₆ ρ (.bits bits) i₆) :
    Meter on (launch run c₁ c₂ c₃ c₄ c₅ c₆) ρ
      (frameValue C R m (guarded C rows) bits)
      (2*i₁+i₂+i₃+i₄+i₅+i₆+launchCost C.N C.tick C.S.inverse W own K+15) := by
  have h := gate_calls rec' width.base (width.child _ List.mem_cons_self) ρ
  have cl : Within (bundle c₄ c₁ c₅) ρ (closed C f x ρ) (i₁+i₄+i₅+5) :=
    (Within.app .lam (h₄.mk (h₁.mk h₅)) .lam).mono (by omega)
  obtain ⟨v,j,ev,r,bd⟩ := frame_run ok mem hr pos le hm h bits (.pair (frameBody run) ρ)
  refine ⟨_,_,Within.app .lam (h₁.mk (h₂.mk (h₃.mk (cl.mk h₆)))) ev,r,fun o => ?_⟩
  have := bd o
  unfold launchCost
  omega

def loop (run : T) : T :=
  let ctx := T.fst .arg
  let xs := get 1 .arg
  let R := T.fst xs
  let q := get 2 .arg
  let s := get 3 .arg
  let bits := skip 4 .arg
  let m := T.mk (.literal (.tag 1)) (.mk q (.mk s (.literal .nil)))
  let step := T.app .self (argLoop ctx (.snd xs) q s bits)
  let go := T.app (.lam (extra (get 1 (.fst (index 1))))) step
  let frame := launch run ctx R m .self (.snd xs) bits
  .branch xs (reject (.literal (num 0)) bits)
    (.branch (.app (.app leCode q) (get 1 R)) (reject (get 1 ctx) bits)
      (.branch (.app (.app leCode q) (get 2 R)) frame go))

def descend (N tick d W own K : ℕ) :=
  K+15*tick.size+64*(K+50).size+tick+76*W+launchCost N tick d W own K+400
def treeCost (N tick d W own : ℕ) : ℕ → ℕ
  | 0 => 30
  | dep+1 => descend N tick d W own (treeCost N tick d W own dep)

theorem next_level
    (ok : Ready on run C own) (width : Width C.S W)
    (mem : R ∈ C.S.first :: C.S.tail) (hr : RFrame R t)
    (rec' : LoopCalls on C rows x (.pair (loop run) ρ) K) (q : ℕ) (s : ZMod q) (bits : List Bool) :
    Meter on (loop run) (frame (inputLoop C (.pair t x) q s bits) (loop run) ρ)
      (recur C (R::rows) q s bits) (descend C.N C.tick C.S.inverse W own K) := by
  let e := frame (inputLoop C (.pair t x) q s bits) (loop run) ρ
  have a : Within .arg e (inputLoop C (.pair t x) q s bits) 2 := .arg
  have xs := a.right.left
  have b := a.right.right.right.right
  have p := a.right.right.left
  have z := a.right.right.right.left
  have hi := xs.left.snd.fst
  have lo := xs.left.snd.snd.fst
  rw [show t.right.left=num R.parent from hr.2.1] at hi
  rw [show t.right.right.left=num R.child from hr.2.2.1] at lo
  have top := le_apply p hi
  have low := le_apply p lo
  have u := (min_le_right q.size R.parent.size).trans (width.parent _ mem)
  have v := (min_le_right q.size R.child.size).trans (width.child _ mem)
  simp only [recur,internal]
  split
  next h =>
    rw [decide_eq_true h] at top
    split
    next small =>
      rw [decide_eq_true small] at low
      obtain ⟨v,j,hj,rv,bd⟩ := rec' q s bits
      have call := hj.run (Within.self (x:=inputLoop C (.pair t x) q s bits))
        (a.left.mk (xs.right.mk (p.mk (z.mk b))))
      have inside : Meter on _ e (recur C rows q s bits) (K+50) :=
        ⟨_,_,call,rv,fun o => ⟨by have := (bd o).1; omega,by have := (bd o).2; omega⟩⟩
      have up := plus_run (tick:=C.tick) (b:=get 1 (.fst (index 1))) (j:=7)
        inside (fun v f => (indexed 1 (ρ:=frame v f e)
          (x:=inputLoop C (.pair t x) q s bits) rfl).left.right.left)
      refine (((up.yes low).yes top).yes xs).mono ?_
      unfold descend
      omega
    next big =>
      rw [decide_eq_false big] at low
      have mode : RMode (.internal q s) (.pair (.tag 1) (.pair (num q) (.pair (residue q s) .nil))) :=
        ⟨rfl,rfl,rfl,trivial⟩
      have step := launch_run ok width mem hr (m:=.internal q s)
        (show 0<q by omega) h mode rec' a.left xs.left
        (Within.literal.mk (p.mk (z.mk Within.literal))) Within.self xs.right b
      rw [←frame_eq (C:=C) (R:=R) (m:=.internal q s) (child:=guarded C rows)] at step
      refine (((step.no low).yes top).yes xs).mono ?_
      unfold descend
      omega
  next h =>
    rw [decide_eq_false h] at top
    refine (((reject_run a.left.right.left b).no top).yes xs).mono ?_
    unfold descend
    omega

theorem loop_calls (ok : Ready on run C own) (width : Width C.S W)
    (mem : ∀ R ∈ rows, R ∈ C.S.first :: C.S.tail)
    (hr : RL RFrame rows x) (le : rows.length ≤ depth) (ρ : T) :
    LoopCalls on C rows x (.pair (loop run) ρ)
      (treeCost C.N C.tick C.S.inverse W own depth) := by
  induction rows generalizing x depth with
  | nil =>
    change x=.nil at hr
    subst x
    intro q s bits
    have a : Within .arg (frame (inputLoop C .nil q s bits) (loop run) ρ)
        (inputLoop C .nil q s bits) 2 := .arg
    refine ⟨_,_,Call.body (a.right.left.no
      (Within.literal.mk (accept_run Within.literal a.right.right.right.right))),
      ⟨_,_,rfl,rfl,_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun _ => ⟨?_,Nat.zero_le _⟩⟩
    cases depth <;> simp only [treeCost,descend] <;> omega
  | cons R rows ih =>
    obtain ⟨t,x,rfl,ht,hx⟩ := hr
    cases depth with
    | zero => simp at le
    | succ d =>
      have h := ih (fun R h => mem R (List.mem_cons_of_mem _ h)) hx
        (Nat.le_of_succ_le_succ le)
      intro q s bits
      obtain ⟨_,_,e,r,b⟩ := next_level ok width (mem _ List.mem_cons_self) ht h q s bits
      exact ⟨_,_,Call.body e,r,b⟩

end Mounted
end BitYPublic
#print axioms BitYPublic.Mounted.loop_calls
