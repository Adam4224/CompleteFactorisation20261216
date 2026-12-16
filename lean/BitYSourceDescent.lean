module

public import BitYSourceChildWalk
public import BitYSourceReport
public import BitYPublicSelectReady

@[expose] public section

/-! The complete descent at an accepted algebraic report. Only the
ordered, deduplicated labels selected by childList are passed to the
recursive function. Both successful and interrupted calls are charged. -/
namespace BitYSource.Kids
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame input_eq)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateChildrenInput (children childList descend)
open FifthSourceIncidence (pointSlope)
open BitYPre (indexed)
open BitYSource.Frame (ResultBound pred_run)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section

variable {N m q i j k W M K L : ℕ} {qs : List ℕ}
  {p ρ b c x y g t : T} {on : Prop} {bits : List Bool} {v : ℕ×ℕ}

variable {f : Branch N}

open FifthPrintedGateWiring (Report)
open BitYFlagGates (needCode need_rule needed_run needPrice)
open BitYSparse (GoodReport FactorRoom)
open Floor.Rank (encode)
open BitYBackend (Rate Cost)
open BitPrivateChildrenInput (childList)
variable {bad : ℤ} {base : ℕ} {s : Report}

def labels (a b c : T) := T.app (.app (.app (Select.code needCode) a) b) c
def orderCost (N : ℕ) := Select.price (3*N.size+1) (needPrice N)

theorem order (good : GoodReport (3*N.size+1) s) (rep : RReport s t)
    (hb : on → bad.natAbs.size≤N.size^3+1)
    (a : Within x ρ (num base) i) (d : Within y ρ (integer bad) j) (r : Within b ρ t k) :
    ∃ z n, Within (labels x y (.fst b)) ρ z n ∧ RL RN (childList base bad s.factors) z ∧
      (on → n ≤ i+j+k+1+orderCost N) := by
  by_cases active : on
  · have ask : Select.Asks needCode bad s.factors t.left (needPrice N) := by
      intro q n h a b c ρ i j k ha hb' hc
      exact needed_run good (hb active) (FactorRoom.label good h).1 rep.1 ha hb' hc
    obtain ⟨z,u,h⟩ := Select.counted good ask rep.1 a d r.fst
    exact ⟨_,_,u,h,fun _=>by unfold orderCost; omega⟩
  · have r₀ := Select.realizes need_rule ρ
    have r₁ := r₀.app (a:=base) (d:=x) ⟨_,a.value,rfl⟩
    have r₂ := r₁.app (a:=bad) (d:=y) ⟨_,d.value,rfl⟩
    obtain ⟨z,ev,hz⟩ := r₂.app (a:=s.factors) (d:=b.fst) ⟨_,r.fst.value,rep.1⟩
    obtain ⟨l,run⟩ := BitXHeap.Tree.counted ev
    exact ⟨z,l,exact_cost run,hz,fun o=>(active o).elim⟩

def term (base bad report room kid point tape : T) :=
  T.app (.mk (.literal loop) (.mk kid point))
    (.mk (labels base bad report.fst) (.mk room tape))

def cost (N M W : ℕ) :=
  orderCost N + (N.size+1)*tick N M W (N.size+1).size + 40

def flat (base m : ℕ) (bad : ℤ) (f : Branch N) (v : ℕ×ℕ) (s : Report) :
    Input (Outcome N Word) :=
  walk f v m (childList base bad s.factors)

theorem descend_run (h : Ready on f g W K) (good : GoodReport (3*N.size+1) s) (rep : RReport s t)
    (hb : on → bad.natAbs.size≤N.size^3+1)
    (hv : on → v.1.size+v.2.size≤M) (le : on → m≤N.size+1)
    {u w o : T} {l n d a : ℕ}
    (bx : Within x ρ (num base) i) (by' : Within y ρ (integer bad) j)
    (br : Within b ρ t k) (bm : Within c ρ (num m) l)
    (bg : Within u ρ g n) (bv : Within w ρ (encode v) d) (bt : Within o ρ (.bits bits) a) :
    ResultBound on (term x y b c u w o) ρ (flat base m bad f v s bits)
      (i+j+k+l+n+d+a+cost N M W+(N.size+1)*K) := by
  obtain ⟨z,j',ev,r,fee⟩ := order good rep hb bx by' br
  have ok (q) (hq : q∈childList base bad s.factors) : q.Prime ∧ q.size≤3*N.size+1 := by
    rw [BitPrivateChildrenInput.child_list] at hq
    obtain ⟨_,_,a,ha⟩ := MainInternalChildLoop.orderedEntry hq
    exact ⟨(good.1 _ ha).1,(FactorRoom.label good ha).1⟩
  obtain ⟨out,n',run,res,bd⟩ := loop_run h ok hv r (le_refl m.size) bits
  refine ⟨_,_,Within.app (.mk .literal (bg.mk bv)) (ev.mk (bm.mk bt)) run,res,fun paid=>?_⟩
  have fr := fee paid
  have wr := bd paid
  have lt := le paid
  have s₀ := Nat.size_le_size lt
  have cnt := Nat.mul_le_mul lt (show K+tick N M W m.size≤K+tick N M W (N.size+1).size by
    unfold tick; omega)
  rw [Nat.mul_add (N.size+1)] at cnt
  unfold cost
  unfold price at wr
  omega

theorem cost_rate {X : ℕ→Type} {m w : Cost X} (hm : Rate 0 m) (hw : Rate 0 w) :
    Rate 0 (fun N x=>cost N (m N x) (w N x)) := by
  have c := Rate.c (X:=X)
  have size := Rate.bits (X:=X)
  have len := size.add (c 1)
  have st := (((BitYFlagGates.slope_rate hm).add ((c 30).left hw)).add
    ((c 15).left len.size)).add (c 240)
  have sort := Select.price_rate (((c 3).left size).add (c 1)) (BitYFlagGates.needPrice_rate X)
  exact (sort.add (len.left st)).add (c 40)

end
end BitYSource.Kids
#print axioms BitYSource.Kids.descend_run
#print axioms BitYSource.Kids.cost_rate
