module

public import BitYVisits
public import BitYSourcePrimes
public import BitYSourceTest

@[expose] public section

/-! Build the exact slot reply from the completed prime chain. Reading
a count requires only its row field. Other fields remain shared. -/
namespace BitYSource
open BitXCode BitYCost BitYPublic
open BitYPre (indexed succ_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitYSetup.Field (OutcomeR)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open SmallFactorStreamedTrials (Input)
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section

variable {N Q r a m K : ℕ} {fs : SmallPart.Factors} {f : Trial N} {on : Prop}
  {g c d x y z v ρ : T} {i j : ℕ} {bits : List Bool}

open BitPrivateRowVerify (verify)

abbrev RCount : Rel Counts := fun u=>more ((Arrow (RF 5) fun _=>RN) u.visits)
  (more (RN u.launches) (more (RN u.rows) fun _=>True))

abbrev REx : Rel Exhaustion :=
  Exhaustion.rec (motive:=fun _=>T→Prop)
    (more (variantTag 0) fun _=>True)
    (fun j=>more (variantTag 1) (more (RF 5 j) fun _=>True))
    (more (variantTag 2) fun _=>True)

abbrev RHalt (N : ℕ) : Rel (Halt N) :=
  Halt.rec (motive:=fun _=>T→Prop)
    (more (variantTag 0) fun _=>True)
    (fun h=>more (variantTag 1) (more (REx h) fun _=>True))
    (more (variantTag 2) fun _=>True)
    (fun d=>more (variantTag 3) (more (RN d.val) fun _=>True))

abbrev RSlot (N : ℕ) : Rel (SlotReply N Records) :=
  SlotReply.rec (motive:=fun _=>T→Prop)
    (fun u=>more (variantTag 0) (more (RCount u) fun _=>True))
    (fun u rs=>more (variantTag 1) (more (RCount u) (more (RRecords rs) fun _=>True)))
    (fun h=>more (variantTag 2) (more (RHalt N h) fun _=>True))

def raiseCode (p : T) :=
  T.mk p.fst (.mk p.snd.fst (.mk (.app succCode p.snd.snd.fst) (.literal .nil)))

theorem raise_count (h : c.right.right.left=num m) (p : Within x ρ c i) :
    Within (raiseCode x) ρ (raised c m) (3*i+15*m.size+16) := by
  have n := p.snd.snd.fst
  rw [h] at n
  exact (p.fst.mk (p.snd.fst.mk ((succ_apply n).mk .literal))).mono (by omega)

theorem raise_ok {u : Counts} (c₀ : RCount u c) (h : c.right.right.left=num m) :
    RCount (bumpRow u) (raised c m) := by
  have b : c.right.right.left=num u.rows := c₀.2.2.1
  have v := succ_apply (Within.literal (y:=num m) (ρ:=.nil))
  have u' := succ_apply (Within.literal (y:=num u.rows) (ρ:=.nil))
  rw [h.symm.trans b] at v
  exact ⟨c₀.1,c₀.2.1,(BitYVisits.unique (BitYVisits.reached v.value) (BitYVisits.reached u'.value)).1,trivial⟩

def discard := accept (.mk (.literal (.tag 0)) (.mk (index 2) (.literal .nil))) (tail .arg)
def retain := accept (.mk (.literal (.tag 1))
  (.mk (raiseCode (index 2)) (.mk (BitYPublic.value .arg) (.literal .nil)))) (tail .arg)
def halt := accept (.mk (.literal (.tag 2)) (.mk
  (.mk (.literal (.tag 3)) (.mk (BitYPublic.value .arg) (.literal .nil))) (.literal .nil))) (tail .arg)
def verifyTerm := T.branch .arg (.literal .nil)
  (.branch (tag .arg) discard (.branch (.snd (tag .arg))
    (.branch (check (index 9) (index 7) (index 6) (index 4) (BitYPublic.value .arg)) discard retain) halt))

def good (c : T) (m : ℕ) (N Q r a : ℕ) (fs : SmallPart.Factors) (u : reply N Records) (z : T) :=
  Reply c m z ∧ ∀ t : Counts, RCount t c →
    RRead (RSlot N) (u.map fun s=>(verify N Q r a fs t s.1,s.2)) z

def verifyFee (N Q r a b m : ℕ) := checkFee N Q r a b + 15*m.size+230

theorem verify_run (pos : 0<N) {u : reply N Records} (rep : RReply N RRecords u z)
    (hc : c.right.right.left=num m) (hu : Within .arg ρ z 2) (cc : Within (index 2) ρ c 6)
    (hn : Within (index 9) ρ (num N) 20) (hq : Within (index 7) ρ (num Q) 16)
    (hr : Within (index 6) ρ (num r) 14) (ha : Within (index 4) ρ (num a) 10)
    {b : ℕ} (hit : ∀ rs t,u=some (.row rs,t) → rs.map Prod.fst=fs ∧ (on → BitYSparse.volume rs≤b)) :
    ∃ y j, Within verifyTerm ρ y j ∧ good c m N Q r a fs u y ∧ (on → j≤verifyFee N Q r a b m) := by
  rcases u with _|⟨u,t⟩
  · change z=.nil at rep
    subst z
    exact ⟨_,_,hu.no .literal,⟨.inl rfl,fun _ _=>rfl⟩,fun _=>by unfold verifyFee; omega⟩
  obtain ⟨_,rfl,w,t',rfl,hw,ht⟩ := rep
  obtain rfl := input_eq ht
  have tagRun := hu.left.left.fst
  have drop := accept_run (Within.literal (y:=.tag 0) |>.mk (cc.mk (Within.literal (y:=.nil)))) (tail_run hu)
  cases u with
  | failed =>
    have eq : w.left=.nil := hw.1
    rw [eq] at tagRun
    exact ⟨_,_,hu.yes (tagRun.no drop),⟨.inr (.inl ⟨t,rfl⟩),fun _ r₀=>
      ⟨_,rfl,_,_,rfl,⟨rfl,r₀,trivial⟩,bool_bits t⟩⟩,fun _=>by unfold verifyFee; omega⟩
  | factor d cert =>
    have eq : w.left=.pair .nil (.pair .nil .nil) := hw.1
    rw [eq] at tagRun
    have out : Within halt ρ
        (yes (.pair (.tag 2) (.pair (.pair (.tag 3) (.pair (num d) .nil)) .nil)) (.bits t)) _ :=
      accept_run (.mk .literal (.mk (.mk .literal (.mk (val_run hu hw.2.1) .literal)) .literal)) (tail_run hu)
    exact ⟨_,_,hu.yes (tagRun.yes (tagRun.right.yes out)),
      ⟨.inr (.inr (.inr ⟨_,t,rfl⟩)),fun _ _=>
      ⟨_,rfl,_,_,rfl,⟨rfl,⟨rfl,rfl,trivial⟩,trivial⟩,bool_bits t⟩⟩,fun _=>by unfold verifyFee; omega⟩
  | row rs =>
    have eq : w.left=.pair .nil .nil := hw.1
    rw [eq] at tagRun
    obtain ⟨lab,bd⟩ := hit rs t rfl
    have testRun := check_run pos hw.2.1 hn hq hr ha (val_run hu rfl)
    have cap (h : on) := Nat.pow_le_pow_left
      (show N.size+Q.size+r.size+a.size+BitYSparse.volume rs+2≤N.size+Q.size+r.size+a.size+b+2 by
        have le := bd h
        omega) exponent
    have pass : BitPrivateRowVerify.passes N Q r a fs rs=test N Q r a rs := by
      simp only [BitPrivateRowVerify.passes,lab,ite_true,test]
    cases ans : test N Q r a rs <;> rw [ans] at testRun
    · refine ⟨_,_,hu.yes (tagRun.yes (tagRun.right.no (testRun.no drop))),
        ⟨.inr (.inl ⟨t,rfl⟩),fun c' r₀=>?_⟩,fun h=>?_⟩
      · simp only [Option.map_some,verify,pass,ans,Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,_,_,rfl,⟨rfl,r₀,trivial⟩,bool_bits t⟩
      · have a₀ := cap h
        unfold verifyFee checkFee
        omega
    · have keep := accept_run (Within.literal (y:=.tag 1) |>.mk
        ((raise_count hc cc).mk ((val_run hu rfl).mk (Within.literal (y:=.nil))))) (tail_run hu)
      refine ⟨_,_,hu.yes (tagRun.yes (tagRun.right.no (testRun.yes keep))),
        ⟨.inr (.inr (.inl ⟨_,t,rfl⟩)),fun c' r₀=>?_⟩,fun h=>?_⟩
      · simp only [Option.map_some,verify,pass,ans,ite_true]
        exact ⟨_,rfl,_,_,rfl,⟨rfl,raise_ok r₀ hc,hw.2.1,trivial⟩,bool_bits t⟩
      · have a₀ := cap h
        unfold verifyFee checkFee
        omega

end
end BitYSource
set_option linter.hashCommand false in
#print axioms BitYSource.verify_run
