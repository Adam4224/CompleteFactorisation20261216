module

public import BitTapeTrialHeader
public import BitTapeGenusWord
public import BitTapeSuspend

@[expose] public section

/-! A uniform width budget per suspended call. There is no multiplicative
charge for saving or restoring an expensive subroutine's output. -/
noncomputable section
namespace BitTape.Suspend
open BitXCode (T)
open BitYCost (Call)
open BitYFeasible (Small)
open TreeIO (state width)
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000
variable {p q x y z t : T} {a b : Bool} {u v n m : ℕ}
def price (p q : T) (m : ℕ) :=
  14*m + TreeIO.fee p (4*m+1) + TreeIO.fee q (4*m+1) + 60

theorem small {S : Type} {w f : S→ℕ} (p q : T) (h : Small w f) :
    Small w (fun s=>price p q (f s)) := by
  have a := (((Small.const 4).mul h).add (.const 1)).add (.const 2)
  have b (r : T) := a.pow (TreeIO.each r).choose
  exact ((((Small.const 14).mul h).add (b p)).add (b q)).add (.const 60)

theorem fits (p q : T) (a b : Bool) (n : ℕ) (hx : width x ≤ m) (hy : width y ≤ m)
    (hz : width z ≤ m) (ht : width t ≤ m) (hu : u ≤ m) (hv : v ≤ m) :
    roundFee p q x y z t a b u v n+1 ≤ price p q m+n := by
  have left : TreeIO.bill p x y a u+2 ≤ TreeIO.fee p (4*m+1) :=
    ((TreeIO.each p).choose_spec x y a u).trans (Nat.pow_le_pow_left (by omega) _)
  have right : TreeIO.bill q (.pair z x) t b v+2 ≤ TreeIO.fee q (4*m+1) :=
    ((TreeIO.each q).choose_spec (.pair z x) t b v).trans
      (Nat.pow_le_pow_left (by rw [TreeIO.pair_width];omega) _)
  unfold roundFee prepFee commitPrice Private.Query.fee price
  omega

variable {P : Draw.Block Pair.Port} {coins : List Bool}
theorem active (r : Call p x (.pair y (.bit true)) u)
    (d : P.Exec (state y true) (state z false) coins n)
    (s : Call q (.pair z x) (.pair t (.bit b)) v)
    (hx : width x ≤ m) (hy : width y ≤ m) (hz : width z ≤ m) (ht : width t ≤ m)
    (hu : u ≤ m) (hv : v ≤ m) :
    (step p q P).Exec (state x true) (state t b) coins (price p q m+n) :=
  (go r d s).mono ((Nat.le_succ _).trans (fits p q true b n hx hy hz ht hu hv))

theorem inactive (P : Draw.Block Pair.Port) (r : Call p x (.pair y (.bit false)) u)
    (s : Call q (.pair y x) (.pair t (.bit b)) v)
    (hx : width x ≤ m) (hy : width y ≤ m) (ht : width t ≤ m) (hu : u ≤ m) (hv : v ≤ m) :
    (step p q P).Exec (state x true) (state t b) [] (price p q m) :=
  (idle P r s).mono (Nat.le_of_succ_le_succ (fits p q false b 1 hx hy hy ht hu hv))

end BitTape.Suspend
end
#print axioms BitTape.Suspend.active


/-! Local point processing. Reports and accepted parent atoms are
finite trees. Child labels are returned in the charged traversal order. -/
noncomputable section
namespace BitTape.Trial
open BitXCode (T num integer)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Point (Params Task)
open BitYSource
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report)
open TreeIO (state width)
open LateInternalGatePrices (genus)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 70000
variable {N M d : ℕ} {r : Request N} {l : Bool} {ctx : T}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool}

open BitPrivatePointInput (acceptTest rawTest)
open BitPrivateChildrenInput (childList)
open BitTape.Private.Log (atomTree)
open Point (proper parent)
open ScreenReport (output)
open BitYFlagAccept (measured limit)
open BitYSparse (FactorRoom)
open BitYPrivate (listTree)
open BitYPublic.Floor.Rank (encode)
variable {s : Task N} {rat alg : Report}

def head (s : Task N) := Point.params {s.toParams with g:=.nil}
def payload (s : Task N) := T.pair (head s) (.pair (encode s.v) (.pair (num s.a) (num s.b)))
def mid (s : Task N) (rat : Report) := T.pair (ScreenReport.output rat) (payload s)
def accepted (l : Bool) (s : Task N) (rat alg : Report) :=
  Plan.run (parent l s.p s.v rat alg) (childList s.base s.bad alg.factors)

theorem exact_finish (r : Request N) (s : Task N) (l : Bool)
    (same : r.params=s.toParams) (rat alg : Report) (t : List Bool) :
    finish l r (accepted l s rat alg) t=Point.accepted l s.p s.v rat alg
      (Kids.flat s.base s.room s.bad s.child s.v alg t) := by
  simp only [accepted,finish,same]
  rfl

theorem labels_ok (h : proper N alg) (s : Task N) :
    ∀ q∈childList s.base s.bad alg.factors, q.Prime ∧ q.size≤3*N.size+1 := by
  intro q hq
  rw [BitPrivateChildrenInput.child_list] at hq
  obtain ⟨_,_,a,ha⟩ := MainInternalChildLoop.orderedEntry hq
  exact ⟨(h.1.1 _ ha).1,(FactorRoom.label h.1 ha).1⟩

theorem canonical {xs : List ℕ} {t : T} (r : BitXCode.RL BitXCode.RN xs t) :
    t=listTree num xs := by
  induction xs generalizing t with
  | nil => exact r
  | cons a xs ih =>
    obtain ⟨x,y,rfl,rfl,hy⟩ := r
    rw [ih hy]
    rfl

theorem factors (xs : SmallPart.Factors) :
    BitYPrivate.factorsTree xs=Private.Log.factorsTree xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [BitYPrivate.factorsTree,ih];rfl

def result (t : T) (b : Bool) := T.mk t (.literal (.bit b))
def stop (a : Bool) := T.literal (.pair (tree (.early a)) (.bit false))

def beforeRat :=
  let p := T.fst .arg
  result (.mk (.literal .nil) (.mk p.fst (.mk p.snd.snd.snd.snd.fst
    (.mk p.snd.snd.fst (.fst (.snd (.snd .arg))))))) true
def afterRat :=
  let p := T.fst (.snd .arg)
  let test := Point.select BitYFlagAccept.code p.snd.snd.fst (.fst (.snd (.snd (.snd .arg)))) (.fst .arg)
  T.branch test (stop false) (result .arg true)
def beforeAlg :=
  let p := T.fst (.snd .arg)
  let a := p.snd.snd.snd.snd
  T.branch a.snd.snd.snd.fst (.literal (.pair Point.blank (.bit false)))
    (result (.mk a.snd.snd.fst (.mk p.fst (.mk a.fst
      (.mk p.snd.snd.snd.fst (.snd (.snd (.snd (.snd .arg)))))))) true)

def afterAlg (l : Bool) :=
  let a := T.fst .arg
  let x := T.snd (.snd .arg)
  let p := x.fst
  let test := Point.select BitYFlagAccept.code p.snd.snd.snd.fst x.snd.snd.snd a
  let qs := Kids.labels p.snd.snd.snd.snd.fst p.snd.snd.snd.snd.snd.snd.snd.snd.fst a.fst
  let atom := Point.atom l p.snd.fst x.snd.fst (.fst (.snd .arg)) a
  T.branch test (stop true) (result (.mk (.literal (.bit true)) (.mk atom qs)) false)

def yes (s : Task N) (rat : Report) :=
  if acceptTest s.y s.a rat.factors then T.pair (mid s rat) (.bit true)
  else .pair (tree (.early false)) (.bit false)
def next (s : Task N) :=
  if s.live then T.pair (ScreenReport.input s.fast N s.base s.Y s.b) (.bit true)
  else .pair Point.blank (.bit false)
def last (l : Bool) (s : Task N) (rat alg : Report) :=
  if acceptTest s.Y s.b alg.factors then accepted l s rat alg else .early true
def cost (N : ℕ) := limit (3*N.size+1)+Kids.orderCost N+350

theorem before_rat (s : Task N) :
    Call (.pair beforeRat .nil) (payload s)
      (.pair (ScreenReport.input false N s.base s.y s.a) (.bit true)) 70 := by
  apply Call.body
  have a : Within .arg (TreeIO.frame beforeRat (payload s) .nil) (payload s) 2 := Within.arg
  have p := a.left
  exact ((Within.mk Within.literal (p.left.mk (p.right.right.right.right.left.mk
    (p.right.right.left.mk a.right.right.left)))).mk Within.literal).mono (by omega)

theorem after_rat (s : Task N) (h : proper N rat) :
    Call (.pair afterRat .nil) (mid s rat) (yes s rat) (cost N) := by
  apply Call.body
  have a : Within .arg (TreeIO.frame afterRat (mid s rat) .nil) (mid s rat) 2 := Within.arg
  have chk := measured h.1 (BitYPrivate.factors_repr rat.factors)
    a.right.left.right.right.left a.right.right.right.left a.left.left
  unfold yes
  cases eq : acceptTest s.y s.a rat.factors <;> rw [eq] at chk
  · exact (chk.no Within.literal).mono (by unfold cost;omega)
  · exact (chk.yes (a.mk Within.literal)).mono (by unfold cost;omega)

theorem before_alg (s : Task N) (rat : Report) :
    Call (.pair beforeAlg .nil) (mid s rat) (next s) 100 := by
  apply Call.body
  have a : Within .arg (TreeIO.frame beforeAlg (mid s rat) .nil) (mid s rat) 2 := Within.arg
  have p := a.right.left
  have v := p.right.right.right.right
  have test := v.right.right.right.left
  change Within _ _ (.bit s.live) _ at test
  unfold next
  cases eq : s.live <;> rw [eq] at test
  · exact (test.no Within.literal).mono (by omega)
  · exact (test.yes ((v.right.right.left.mk (p.left.mk (v.left.mk
      (p.right.right.right.left.mk a.right.right.right.right)))).mk Within.literal)).mono (by omega)

theorem after_alg (l : Bool) (s : Task N) (rat : Report) (h : proper N alg)
    (bad : s.bad.natAbs.size≤N.size^3+1) :
    Call (.pair (afterAlg l) .nil) (.pair (ScreenReport.output alg) (mid s rat))
      (.pair (tree (last l s rat alg)) (.bit false)) (cost N) := by
  apply Call.body
  let t := T.pair (ScreenReport.output alg) (mid s rat)
  let ρ := TreeIO.frame (afterAlg l) t .nil
  have a : Within .arg ρ t 2 := Within.arg
  have x := a.right.right
  have p := x.left
  have chk := measured h.1 (BitYPrivate.factors_repr alg.factors)
    p.right.right.right.left x.right.right.right a.left.left
  unfold last
  cases eq : acceptTest s.Y s.b alg.factors <;> rw [eq] at chk
  · exact (chk.no Within.literal).mono (by unfold cost;omega)
  have rep : RReport alg (ScreenReport.output alg) := by
    refine ⟨BitYPrivate.factors_repr alg.factors,?_,trivial⟩
    rw [h.2]
    rfl
  obtain ⟨z,n,ev,r,price⟩ := Kids.order (on:=True) h.1 rep (fun _=>bad)
    p.right.right.right.right.left p.right.right.right.right.right.right.right.right.left a.left
  rw [canonical r] at ev
  have atom : Within (Point.atom l (.fst (.snd (.fst (.snd (.snd .arg)))))
      (.fst (.snd (.snd (.snd .arg)))) (.fst (.snd .arg)) (.fst .arg))
      ρ (atomTree (parent l s.p s.v rat alg)) 90 := by
    have u := p.right.left
    have y := x.right.left
    have ra : Within (.fst (.fst (.snd .arg))) ρ (Private.Log.factorsTree rat.factors) 5 := by
      rw [←factors]
      exact a.right.left.left
    have al : Within (.fst (.fst .arg)) ρ (Private.Log.factorsTree alg.factors) 4 := by
      rw [←factors]
      exact a.left.left
    cases l
    · exact (u.mk (y.mk (ra.mk (al.mk Within.literal)))).mono (by omega)
    · exact (u.mk (y.mk (ra.mk (((u.mk Within.literal).mk al).mk Within.literal)))).mono (by omega)
  have := price trivial
  exact (chk.yes ((Within.mk Within.literal (atom.mk ev)).mk Within.literal)).mono (by unfold cost;omega)

end BitTape.Trial
#print axioms BitTape.Trial.after_alg
