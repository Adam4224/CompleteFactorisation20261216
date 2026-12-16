module

public import BitTapeAuxPatchIO
public import BitTapePrivateSourceHeader
public import BitYPublicQuota
public import BitYPublicPlanAdapter
public import BitYFlagLaunchRate

@[expose] public section

/-! Materialize the finite list of schedule rows and find the first
active internal level by the same two comparisons as the source. -/
noncomputable section
namespace BitTape.Public
open BitXCode (T num integer residue RL more RN leCode)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open TreeIO (state width)
open BitAuxiliaryNumberSchedule (Frame Schedule mount)
open BitYPublic (RFrame RSchedule)
open BitYPublic.Mounted (interval interval_ok intervalCost quota_ok quotas quotaCost)
open BitPrivateBudgetedRank (Strip)
open AuxiliaryExecutedFrame (Mode)
open ReachedAuxiliarySource (inPrimeInterval)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open Trial.Auxiliary (inside context)
open Private.Source (Dispatched dispatchTree Boundary childRequest)
open Genus (width_num)
open Filter
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 74000
variable {N k W M d q K : ℕ} {S : Schedule} {R : Frame} {m : Mode} {rows : List Frame}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool} {ctx : T}

def level (R : Frame) := T.pair (num R.width) (.pair (num R.parent) (num R.child))
def levels := BitYPrivate.listTree level

def trim (x : T) := T.mk x.fst (.mk x.snd.fst x.snd.snd.fst)
def trimAll : T := .branch .arg (.literal .nil) (.mk (trim (.fst .arg)) (.app .self (.snd .arg)))

theorem trim_one {p ρ y : T} {i : ℕ} (h : Within p ρ y i) (r : RFrame R y) :
    Within (trim p) ρ (level R) (3*i+8) := by
  have a := h.fst
  have b := h.snd.fst
  have c := h.snd.snd.fst
  rw [show y.left=num R.width from r.1] at a
  rw [show y.right.left=num R.parent from r.2.1] at b
  rw [show y.right.right.left=num R.child from r.2.2.1] at c
  exact (a.mk (b.mk c)).mono (by omega)

theorem trim_all {x : T} (r : RL RFrame rows x) :
    Call (.pair trimAll .nil) x (levels rows) (40*rows.length+6) := by
  induction rows generalizing x with
  | nil =>
    change x=.nil at r
    subst x
    exact Call.body ((Within.arg.no Within.literal).mono (by decide))
  | cons R rows ih =>
    obtain ⟨a,b,rfl,h,v⟩ := r
    apply Call.body
    have u : Within .arg (TreeIO.frame trimAll (.pair a b) .nil) (.pair a b) 2 := Within.arg
    refine (u.yes ((trim_one u.left h).mk ((ih v).run Within.self u.right))).mono ?_
    rw [List.length_cons]
    omega

def lookup (q : ℕ) : List Frame → List Frame
  | []=>[]
  | R::rs=>if q≤R.parent then (if q≤R.child then lookup q rs else R::rs) else []

def search : T :=
  let r := T.fst .arg
  let test (v : T) := T.app (.app leCode .outer) v
  .branch .arg (.literal .nil) (.branch (test r.snd.fst) (.literal .nil)
    (.branch (test r.snd.snd) .arg (.app .self (.snd .arg))))

def comparisons (q n : ℕ) := n*(76*q.size+150)+8

theorem search_run (q : ℕ) (rows : List Frame) :
    Call (.pair search (num q)) (levels rows) (levels (lookup q rows)) (comparisons q rows.length) := by
  induction rows with
  | nil => exact Call.body ((Within.arg.no Within.literal).mono (by unfold comparisons; simp))
  | cons R rows ih =>
    apply Call.body
    let e := TreeIO.frame search (levels (R::rows)) (num q)
    have a : Within .arg e (.pair (level R) (levels rows)) 2 := Within.arg
    have t : Within .outer e (num q) 3 := Within.outer
    have parent := BitYPre.le_apply t a.left.right.left
    have child := BitYPre.le_apply t a.left.right.right
    have x := min_le_left q.size R.parent.size
    have y := min_le_left q.size R.child.size
    rw [lookup,List.length_cons,comparisons,Nat.succ_mul]
    by_cases p : q≤R.parent
    · rw [if_pos p]
      rw [decide_eq_true p] at parent
      by_cases c : q≤R.child
      · rw [if_pos c]
        rw [decide_eq_true c] at child
        exact (a.yes (parent.yes (child.yes (ih.run Within.self a.right)))).mono (by unfold comparisons;omega)
      · rw [if_neg c]
        rw [decide_eq_false c] at child
        exact (a.yes (parent.yes (child.no a))).mono (by omega)
    · rw [if_neg p]
      rw [decide_eq_false p] at parent
      exact (a.yes (parent.no Within.literal)).mono (by omega)

theorem suffix (q : ℕ) (rows : List Frame) : lookup q rows <:+ rows := by
  induction rows with
  | nil => exact List.suffix_refl _
  | cons R rows ih =>
    rw [lookup]
    split
    · split
      · exact ih.trans (List.suffix_cons _ _)
      · exact List.suffix_refl _
    · exact List.nil_suffix

theorem levels_size (h : ∀ R∈rows,R.width.size≤W ∧ R.parent.size≤W ∧ R.child.size≤W) :
    width (levels rows)≤rows.length*(12*W+6)+1 := by
  induction rows with
  | nil => simp [levels,BitYPrivate.listTree,show width .nil=1 by rfl]
  | cons R rows ih =>
    obtain ⟨w,p,c⟩ := h R List.mem_cons_self
    have t := ih (fun r hr=>h r (List.mem_cons_of_mem _ hr))
    have a := width_num R.width
    have b := width_num R.parent
    have d := width_num R.child
    change width (.pair (level R) (levels rows))≤_
    simp only [level,TreeIO.pair_width,List.length_cons]
    rw [Nat.succ_mul rows.length]
    omega

end BitTape.Public
#print axioms BitTape.Public.search_run
#print axioms BitTape.Public.trim_all
