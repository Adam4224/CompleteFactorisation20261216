module

public import BitYPublicGoCount

@[expose] public section

/-! A variant of the public clock which only needs trial estimates for
each actual recursive child. Its output can be processed by the parent
even when that processing depends on the returned word length. -/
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

def TailAt (C : Context) (rows : List Frame) : Prop :=
  ∃ before, C.S.first :: C.S.tail = before ++ rows

def Present (C : Context) (R : Frame) (child : Child C.N) : Prop :=
  ∃ rows, TailAt C (R::rows) ∧ child = guarded C rows

def Reached (on : Prop) (run : T) (C : Context) (own : ℕ) :=
  ∀ (R : Frame), R ∈ C.S.first :: C.S.tail → ∀ t, RFrame R t →
    ∀ (m : Mode), 0 < m.prime → m.prime ≤ R.parent → ∀ u, RMode m u →
    ∀ (child : Child C.N) g K, ChildCalls on child g K → Present C R child → ∀ bits ρ,
    ∃ f j, Within (one run) (.pair (input C t u g bits) ρ) f j ∧
      Drive.Runs on (once C R m child) f own ((C.N.size+1)*K) ∧ (on → j ≤ own)


theorem frame_run_reached (ok : Reached on run C own) (mem : R ∈ C.S.first :: C.S.tail)
    (hr : RFrame R t) (pos : 0 < m.prime) (le : m.prime ≤ R.parent) (hm : RMode m u)
    (h : ChildCalls on child g K) (used : Present C R child) (bits : List Bool) (ρ : T) :
    Meter on (frameBody run) (.pair (input C t u g bits) ρ) (frameValue C R m child bits)
      (frameCost C.N C.tick C.S.inverse own K) := by
  let e := T.pair (input C t u g bits) ρ
  have a : Within .arg e (input C t u g bits) 2 := .arg
  have n := a.left.right.right.left
  have tk := a.left.right.left
  have inv := a.left.right.right.right.left.snd.snd.fst
  rw [show C.t.right.right.left=num C.S.inverse from C.sched.2.2.1] at inv
  have qu := quota_ok n inv
  obtain ⟨f,j,hf,hg,hj⟩ := ok R mem t hr m pos le u hm child g K h used bits ρ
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


theorem launch_run_reached {f c₁ c₂ c₃ c₄ c₅ c₆ : T} {i₁ i₂ i₃ i₄ i₅ i₆ : ℕ}
    (ok : Reached on run C own) (width : Width C.S W)
    (tail : TailAt C (R::rows)) (mem : R ∈ C.S.first :: C.S.tail)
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
  obtain ⟨v,j,ev,r,bd⟩ := frame_run_reached ok mem hr pos le hm h ⟨_,tail,rfl⟩ bits (.pair (frameBody run) ρ)
  refine ⟨_,_,Within.app .lam (h₁.mk (h₂.mk (h₃.mk (cl.mk h₆)))) ev,r,fun o => ?_⟩
  have := bd o
  unfold launchCost
  omega


theorem next_level_reached
    (ok : Reached on run C own) (width : Width C.S W)
    (tail : TailAt C (R::rows)) (mem : R ∈ C.S.first :: C.S.tail) (hr : RFrame R t)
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
      have step := launch_run_reached ok width tail mem hr (m:=.internal q s)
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

theorem loop_calls_reached (ok : Reached on run C own) (width : Width C.S W)
    (tail : TailAt C rows) (mem : ∀ R ∈ rows, R ∈ C.S.first :: C.S.tail)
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
      have more : TailAt C rows := by
        obtain ⟨front,eq⟩ := tail
        exact ⟨front++[R], by rw [eq,List.append_assoc]; rfl⟩
      have h := ih more (fun R h => mem R (List.mem_cons_of_mem _ h)) hx
        (Nat.le_of_succ_le_succ le)
      intro q s bits
      obtain ⟨_,_,e,r,b⟩ := next_level_reached ok width tail (mem _ List.mem_cons_self) ht h q s bits
      exact ⟨_,_,Call.body e,r,b⟩


theorem entry_run_reached (ok : Reached on run C own) (width : Width C.S W)
    (le : C.S.tail.length ≤ depth) (p : ℕ) (bits : List Bool) (ρ : T) :
    Meter on (entry run) (.pair (.pair (packed C) (.pair (num p) (.bits bits))) ρ)
      (atPrime C p bits) (entryCost C.N C.tick C.S.inverse W own depth) := by
  let e := T.pair (.pair (packed C) (.pair (num p) (.bits bits))) ρ
  have a : Within .arg e (.pair (packed C) (.pair (num p) (.bits bits))) 2 := .arg
  have s := a.left.right.right.right.left
  have r := s.snd.snd.snd.fst
  have lo := s.snd.fst
  have hi := r.snd.fst
  rw [show C.t.right.left=num C.S.base from C.sched.2.1] at lo
  rw [show C.t.right.right.right.left.right.left=num C.S.first.parent from
    C.sched.2.2.2.1.2.1] at hi
  have cond := interval_ok lo hi a.right.left
  have u := width.base
  have v := width.parent _ List.mem_cons_self
  have pp : primeCost C.S.first.parent.size ≤ primeCost W := by
    unfold primeCost
    gcongr
  unfold atPrime source
  split
  next yes =>
    rw [yes] at cond
    have rel := (ReachedAuxiliarySource.interval_iff C.rh C.grh _ _ _).mp yes
    have mode : RMode (.source p) (.pair (.tag 0) (.pair (num p) .nil)) := ⟨rfl,rfl,trivial⟩
    have rec' := loop_calls_reached ok width ⟨[C.S.first],rfl⟩ (fun _ h => List.mem_cons_of_mem _ h)
      C.sched.2.2.2.2.1 le e
    have step := launch_run_reached ok width ⟨[],rfl⟩ List.mem_cons_self C.sched.2.2.2.1 (m:=.source p)
      rel.1.pos rel.2.2 mode rec' a.left r (Within.literal.mk (a.right.left.mk Within.literal))
      Within.lam s.snd.snd.snd.snd.fst a.right.right
    have eq := frame_eq (C:=C) (R:=C.S.first) (m:=.source p) (child:=guarded C C.S.tail)
    rw [←eq] at step
    refine (step.yes cond).mono ?_
    unfold entryCost intervalCost
    omega
  next no =>
    rw [Bool.eq_false_iff.mpr no] at cond
    refine ((reject_run a.left.right.left a.right.right).no cond).mono ?_
    unfold entryCost intervalCost
    omega


theorem body_run_reached (ok : Reached on run C own) (width : Width C.S W)
    (le : C.S.tail.length ≤ depth) (p : ℕ) (bits : List Bool) (ρ : T) :
    Meter on (body run) (origin run C p bits ρ) (atPrime C p bits)
      (entryCost C.N C.tick C.S.inverse W own depth + 200) := by
  let e := origin run C p bits ρ
  have ctx : Within (.mk (index 10) ((.mk (index 9) ((.mk (index 8) ((.mk (index 7) ((.mk (index 6) ((.mk (index 5) ((.mk (index 3) ((.mk (index 2) ((.mk (index 1) (.literal .nil)))))))))))))))))) e (packed C) _ :=
    ((indexed 10 rfl).mk ((indexed 9 rfl).mk ((indexed 8 rfl).mk ((indexed 7 rfl).mk ((indexed 6 rfl).mk ((indexed 5 rfl).mk ((indexed 3 rfl).mk ((indexed 2 rfl).mk ((indexed 1 rfl).mk Within.literal)))))))))
  obtain ⟨_,_,ev,r,d⟩ := entry_run_reached ok width le p bits (.pair (entry run) e)
  refine ⟨_,_,Within.app .lam (ctx.mk ((indexed 4 rfl).mk Within.arg)) ev,r,fun o => ?_⟩
  have := d o
  omega

theorem counted_reached (ok : Reached True run C own) (width : Width C.S W)
    (le : C.S.tail.length ≤ depth) (p : ℕ) :
    SourceCost True (code run) C.rh C.grh C.fee C.tick C.N C.S C.t C.Q C.r p C.F C.v C.bad
      (sourceCost C.N C.tick C.S.inverse W own depth)
      (sourceCost C.N C.tick C.S.inverse W own depth) := by
  intro bits ρ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨z,j,ev,r,h⟩ := body_run_reached ok width le p bits ρ
  refine ⟨_,_,(Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app .lam h0 .lam) h1 .lam) h2 .lam) h3 .lam) h4 .lam) h5 .lam) h6 .lam) h7 .lam) h8 .lam) h9 .lam) h10 .lam) h11 .lam) h12 ev),r,fun _ => ?_⟩
  have bd := h trivial
  unfold atPrime at bd
  unfold sourceCost
  omega


end Mounted
end BitYPublic
#print axioms BitYPublic.Mounted.counted_reached
