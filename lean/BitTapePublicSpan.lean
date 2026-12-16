module

public import BitTapePublicSite
public import BitTapePrivateClassCheck

@[expose] public section

/-! Only the short packet, the unvisited suffix of the schedule, and
one current prime accompany the active trial. All quotas are in binary. -/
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

open BitAuxiliaryMountedSource (frameNumbers withNumbers internal sourceWith)
open Trial.Auxiliary (trial once Fits public_run)
open BitYSource.Frame (run)
namespace Field
variable (f : Field N)

open Private.Class (width_int)
def raw := rawFromInverse f.S.inverse N
def alg := algebraicCap N f.S.inverse
def cand (N : ℕ) := candidateCap N
def span (W : ℕ) := (W+1)*(12*W+6)+300*W+400
def Active (f : Field N) (R : Frame) := R ∈ f.S.first::f.S.tail
def Later (f : Field N) (rows : List Frame) := rows <:+ f.S.tail

structure Bound (W : ℕ) : Prop where
  bits : N.size ≤ W
  deg : f.d ≤ W
  key : width f.key ≤ W
  Q : f.Q.size ≤ W
  r : f.r.size ≤ W
  bad : f.bad.natAbs.size ≤ W
  eligible : f.bad.natAbs.size ≤ N.size^3+1
  K : f.cost ≤ W
  coeff : f.size ≤ W
  height : f.S.height.size ≤ W
  base : f.S.base.size ≤ W
  levels : ∀ R, f.Active R → R.width.size ≤ W ∧ R.parent.size ≤ W ∧ R.child.size ≤ W
  big : ∀ R, f.Active R → 16 ≤ f.S.height*R.width
  depth : f.S.tail.length ≤ W
  raw : f.raw.size ≤ W
  alg : f.alg.size ≤ W
  cand : (candidateCap N).size ≤ W

variable {f} (h : f.Bound W)

theorem num_le {x : ℕ} (a : x.size≤W) : width (num x)≤4*W+1 :=
  (width_num x).trans (by omega)
theorem bit_width (v : Bool) : width (.bit v)≤3 := by cases v <;> decide

theorem size_self (x : ℕ) : x.size≤x := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=x))

include h
theorem cap : width (num (N.size+1)) ≤ 4*W+5 :=
  (width_num _).trans (by have := size_self (N.size+1);have := h.bits;omega)

theorem core_width : width f.core ≤ 50*W+45 := by
  have a := num_le h.bits
  have b := num_le ((size_self _).trans h.deg)
  have c := num_le h.Q
  have d := num_le h.r
  have e := width_int f.bad
  have g := h.bad
  have i := h.key
  have j := num_le h.height
  have k := num_le h.base
  have l := num_le (h.levels _ List.mem_cons_self).2.2
  have m := cap h
  have n := num_le h.raw
  have o := num_le h.alg
  have p := num_le h.cand
  unfold raw at n
  unfold alg at o
  simp only [core,payload,constants,quotas,TreeIO.pair_width]
  omega

theorem remaining_width {rs : List Frame} (a : rs <:+ f.S.first::f.S.tail) :
    width (levels rs)≤(W+1)*(12*W+6)+1 :=
  (levels_size (W:=W) (fun r hr=>h.levels r (a.subset hr))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (a.length_le.trans
      (by rw [List.length_cons];exact Nat.succ_le_succ h.depth))) 1)

theorem data_width {rs : List Frame} (a : rs <:+ f.S.first::f.S.tail) :
    width (f.data rs) ≤ (W+1)*(12*W+6)+50*W+47 := by
  rw [data,TreeIO.pair_width];have := core_width h;have := remaining_width h a;omega

theorem resume_width (a : f.Later rows) (p : m.prime.size≤W) :
    width (f.resume m rows) ≤ (W+1)*(12*W+6)+54*W+55 := by
  have s := data_width h (a.trans (List.suffix_cons _ _))
  have x := bit_width (inside m)
  have y := num_le p
  simp only [resume,context,TreeIO.pair_width]
  omega

theorem root_width {p : ℕ} (hp : p.size≤W) : width (f.root p) ≤ span W := by
  have s := data_width h (List.suffix_refl _)
  have y := num_le hp
  simp only [root,TreeIO.pair_width,TreeIO.nil_width,span]
  omega

theorem child_width (a : f.Later rows) (p : m.prime.size≤W) (s : ZMod q)
    (hq : 0<q) (sq : q.size≤3*N.size+1) : width (f.child m rows q s) ≤ span W := by
  have r := resume_width h a p
  have b := h.bits
  have y := width_num q
  have x := width_num s.val
  have g := BitYPre.residue_width hq s
  simp only [child,childRequest,BitYPre.residue_pos hq,TreeIO.pair_width,span]
  omega

theorem strip_width (a : f.Active R) (p : m.prime.size≤W) (pos : 0 < m.prime) :
    BitYPublic.Floor.Strip.size (f.strip R m) ≤ 6*W ∧
      width (BitYPublic.Floor.Strip.tree (f.strip R m)) ≤ 24*W+11 := by
  have v := (h.levels R a).1
  have x := (BitYPre.residue_width pos (LateAuxiliaryFloorRank.residue f.Q f.r m)).trans p
  have Q := h.Q
  have r := h.r
  have H := h.height
  have p' := num_le p
  have H' := num_le H
  have v' := num_le v
  have x' := num_le x
  have Q' := num_le Q
  have r' := num_le r
  simp only [BitYPublic.Floor.Strip.size,BitYPublic.Floor.Strip.tree,strip,TreeIO.pair_width]
  constructor <;> omega

theorem frame_width (a : f.Active R) (b : f.Later rows)
    (p : m.prime.size≤W) (pos : 0 < m.prime) :
    width (dispatchTree (f.frame R m rows)) ≤ span W := by
  have key := resume_width h b p
  have st := (strip_width h a p pos).2
  have de := num_le ((size_self _).trans h.deg)
  have n := num_le h.bits
  have pr := num_le p
  have base := num_le h.base
  have ch := num_le (h.levels R a).2.2
  have rm := cap h
  have bd := width_int f.bad
  have bad := h.bad
  have ra := num_le h.raw
  have al := num_le h.alg
  have ca := num_le h.cand
  have tr := bit_width true
  have fa := bit_width false
  unfold raw at ra
  unfold alg at al
  simp only [frame,dispatchTree,Private.Source.frame,Private.Source.spec,Trial.request,job,
    BitYSource.Point.params,TreeIO.pair_width,TreeIO.nil_width,span]
  omega

theorem job_ok {entry : T} (a : f.Active R) (b : f.Later rows)
    (p : m.prime.size≤W) (pos : 0 < m.prime) (ready : Call entry (f.resume m rows) f.code (span W)) :
    Trial.Ok entry (f.resume m rows) (f.job R m rows) (span W) := by
  have key := frame_width h a b p pos
  simp only [frame,dispatchTree,Private.Source.frame,Private.Source.spec,TreeIO.pair_width] at key
  have st := (strip_width h a p pos).1
  have b := h.base
  have c := (h.levels R a).2.2
  have g := h.deg
  have u := h.K
  have v := h.coeff
  refine ⟨ready,by omega,?_,h.eligible,le_refl _⟩
  simp only [BitYSource.Rank.Request.sized,job,span]
  exact ⟨by omega,by omega,by omega,by omega⟩

end Field
end BitTape.Public
#print axioms BitTape.Public.Field.job_ok
#print axioms BitTape.Public.Field.child_width
