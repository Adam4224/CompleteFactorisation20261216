module

public import BitTapePrivateEntryDispatch
public import BitTapePrivateClassCheck
public import BitTapePrivateSourceWidths

@[expose] public section

/-! Private itinerary at a reached prime. Skipping a cut consumes a level
without consuming a draw or installing a return frame. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num integer residue)
open TreeIO (state width)
open BitYCost (Call Within)
open BitYBackend (Rate)
open BitYSource.Forms (region)
open BitYSource.Climb (recursor)
open BitPrivateNumberSchedule (top schedule)
open BitYNumber (topTree schedTree)
open Source (outTree Dispatched dispatchTree childRequest invoke)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitPrivateTopInput (slope)
open BitPrivateSinglePrime (slot)
open MainRoutedSchedule (route)
open BitYSource
open BitYSource.Rank (Request)
open BitCantorBudgetedTrial (execute)
open BitPrivateRecursiveInput (launch legalTest)
open Filter
set_option maxRecDepth 35000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 90000
variable {k N M h j p q : ℕ} {D : T}
namespace Setting
variable (a : Setting k N)

open Genus (width_num)
open BitTape.Private.Class (width_int)
open Rank.Region (capacity)
open BitYPublic.Floor.Strip (size tree)
open BitYPre (size_self)

def span (N M : ℕ) := 400*(N.size^3+N.size+M+Forms.room M+10)
theorem ctx_bound (vis : a.Visible D M) (l : Bool) (hj : h+j≤N.size.size+5) :
    width (a.ctx l h j)≤M+4*N.size+40 := by
  have b : width (.bit l)≤3 := by cases l <;> decide
  have w := vis.small
  have i := size_self h
  have u := size_self j
  have g := size_self N.size
  have x := width_num h
  have y := width_num j
  simp only [ctx,TreeIO.pair_width,TreeIO.nil_width]
  omega

theorem root_bound (vis : a.Visible D M) (le : p≤N) :
    width (a.rootKey p)≤ span N M := by
  have w := vis.small
  have b := Nat.size_le_size le
  have c := width_num p
  rw [rootKey,TreeIO.pair_width]
  unfold span;omega

theorem child_bound (vis : a.Visible D M) (l : Bool) (hj : h+j≤N.size.size+5)
    (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) :
    width (a.childKey l h j p s)≤ span N M := by
  have f := a.ctx_bound vis l hj
  have b := width_num p
  have c := width_num s.val
  have d := BitYPre.residue_width pos s
  simp only [childKey,childRequest,TreeIO.pair_width,BitYPre.residue_pos pos,span]
  omega

theorem payload_bound {ctx : T} {r : Request N} (h : r.sized (capacity N (Forms.room M)))
    (u : width ctx≤M+4*N.size+40) (bad : r.params.bad.natAbs.size≤N.size^3+1)
    (room : r.params.room≤N.size+1) (eq : r.params.p=r.s.q)
    {x y z : ℕ} (b : x.size≤M) (c : y.size≤M) (d : z.size≤M) :
    width (dispatchTree (.frame ctx r x y z))≤ span N M := by
  obtain ⟨s,bs,ys,ts⟩ := h
  unfold size at s
  unfold capacity at s bs ys ts
  have live : width (.bit r.params.live)≤3 := by cases r.params.live <;> decide
  have fast : width (.bit r.params.fast)≤3 := by cases r.params.fast <;> decide
  have l := width_int r.params.bad
  have w := size_self r.params.room
  have i := size_self r.d
  have r₁ := width_num x
  have r₂ := width_num y
  have r₃ := width_num z
  have r₄ := width_num r.params.room
  have r₅ := width_num r.params.base
  have r₆ := width_num r.params.y
  have r₇ := width_num r.params.Y
  have r₈ := width_num r.s.q
  have r₉ := width_num r.s.M
  have r₁₀ := width_num r.s.V
  have r₁₁ := width_num r.s.Q
  have r₁₂ := width_num r.s.r
  have r₁₃ := width_num r.s.slope
  have r₁₄ := width_num r.d
  have r₁₅ := width_num N
  simp only [dispatchTree,Source.frame,Source.spec,Trial.request,Point.params,tree,
    eq,TreeIO.pair_width,TreeIO.nil_width,span]
  omega

theorem sized_mono {r : Request N} (h : r.sized (capacity N (Forms.room M))) :
    r.sized (span N M) := by
  have g : capacity N (Forms.room M) ≤ span N M := by unfold capacity span;omega
  exact ⟨h.1.trans g,h.2.1.trans g,h.2.2.1.trans g,h.2.2.2.trans g⟩

theorem first_ok (vis : a.Visible D M) (hp : p.Prime) (le : p≤N) (i : Fin 5) :
    width (dispatchTree (a.start p i))≤ span N M ∧
    Trial.Ok (form D) (a.ctx false N.size.size (route i)) (a.first p i) (span N M) := by
  have v := Forms.width_bound vis.fits false
  have w := (BitYNumber.tables vis.size).widths.topWidth i
  have u := a.ctx_bound vis false (Nat.add_le_add_left (Choose.route_le i) N.size.size)
  have sz : (a.first p i).sized (capacity N (Forms.room M)) := by
    have ⟨hq,hr,hn,hW,hK,_⟩ := v
    have ⟨hM,hV,hy,hb,ht,_,_,_⟩ := w
    have pp := Nat.size_le_size le
    have ss := BitYPre.residue_width hp.pos (slope p a.s.Q a.s.r)
    have m := Forms.room_ge M
    simp only [first,Request.sized,Rank.Region.top,size,capacity]
    omega
  have bx := payload_bound (r:=a.first p i) sz u v.bad le_rfl rfl w.raw w.algebraic w.candidates
  refine ⟨bx,(a.form_call vis false _ _).mono (by unfold span;omega),?_,sized_mono sz,v.bad,le_rfl⟩
  exact (Source.width_left _).trans bx

theorem later_ok (vis : a.Visible D M) (hj : h+j≤N.size.size+5)
    (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) :
    width (dispatchTree (a.stage p s h j))≤ span N M ∧
    Trial.Ok (form D) (a.ctx true h j) (a.later p s h j) (span N M) := by
  have v := Forms.width_bound vis.fits true
  have w := ((BitYNumber.tables vis.size).widths.level j (by omega)).2
  have u := a.ctx_bound vis true hj
  have sz : (a.later p s h j).sized (capacity N (Forms.room M)) := by
    have ⟨hq,hr,hn,hW,hK,_⟩ := v
    have ⟨hM,hV,hy,hb,_,ht,_,_,_⟩ := w
    have ss := BitYPre.residue_width pos s
    have m := Forms.room_ge M
    simp only [later,Request.sized,Rank.Region.internal,size,capacity,Nat.size_pow]
    omega
  have rm : (a.later p s h j).params.room≤N.size+1 := le_rfl
  have bx := payload_bound (r:=a.later p s h j) sz u v.bad rm rfl w.raw w.algebraic w.candidates
  refine ⟨bx,(a.form_call vis true _ _).mono (by unfold span;omega),?_,sized_mono sz,v.bad,rm⟩
  exact (Source.width_left _).trans bx

end Setting
end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.Setting.later_ok
#print axioms BitTape.Private.Entry.Setting.first_ok
