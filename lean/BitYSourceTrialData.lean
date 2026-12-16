module

public import BitYSourceArguments

@[expose] public section

/-! Register layout and projected semantics of a private trial. The
width bounds apply uniformly over all ranks that can be drawn. -/
namespace BitYSource.Rank
open BitXCode BitYCost BitYPublic
open BitYProbeCount (frame input_eq)
open BitYFeasible (Small Fast Num)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateBudgetedRank (Strip)
open BitPrivateRankInput (rankInput rankThen)
open BitYPre (indexed)
open BitYBackend (Rate Cost)
open Floor.Strip (tree size)
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000
noncomputable section

variable {N i j k l U V W M K L : ℕ} {P Q B ρ x y z t : T} {bits : List Bool}
  {s : Strip} {on : Prop}

open BitYSource.Point (Params Task Receipt bill)
open BitYSource.Frame (Event Runs expense)
open LateInternalGatePrices (genus)
open PhysicalStripRank (decode)
open Floor.Rank (decoded rep encode chosen)
open BitYProbeCount (fstFast sndFast)
open Transaction (along)
open BitPrivateInternalInput (norm)
variable {D : ℕ} {l₀ : Bool} {fee : ReportFee}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

structure Request (N : ℕ) where
  s : Strip
  d : ℕ
  F : FieldIncidences.Form d
  f : T
  W : ℕ
  K : ℕ
  coeff : ∀ j, Call f (num j.val) (integer (F j)) K
  lim : ∀ j, (F j).natAbs.size ≤ W
  params : Params N

namespace Request
variable (r : Request N)

def input := T.pair (tree r.s) (.pair (num r.d) (.pair r.f (Point.params r.params)))
def point (k : ℕ) : Floor.Rank.Input := ⟨r.s.q,r.s.M,r.s.V,r.s.Q,r.s.r,r.s.slope,k⟩
def job (k : ℕ) : Job := ⟨r.point k,r.d,r.F,r.f,r.W,r.K,r.coeff,r.lim⟩
def task (l : Bool) (v : ℕ×ℕ) : Task N :=
  let a := r.s.r*v.2-r.s.Q*v.1
  let b := norm r.F v
  ⟨r.params,v,if l then a else a/r.s.q,if l then b/r.s.q else b⟩

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
def after (l : Bool) (k : ℕ) : Input (FifthRecursiveSourceTransaction.Result N Unit) :=
  match decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope k with
  | none=>fun bits=>Point.declined N false bits
  | some v=>(r.task l v).play rh grh l

def trial (l : Bool) := rankThen r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope (r.after rh grh l)

def sized (U : ℕ) := size r.s+r.d+r.W+r.K ≤ U ∧
  r.params.base.size ≤ U ∧ r.params.y.size ≤ U ∧ r.params.Y.size ≤ U

structure Good (on : Prop) (U W K : ℕ) : Prop where
  calls : Kids.Ready on r.params.child r.params.g W K
  bad : on → r.params.bad.natAbs.size≤N.size^3+1
  room : on → r.params.room≤N.size+1
  span : on → r.sized U

def maxJob (U : ℕ) := U+(U+2)^Classical.choose width_small

theorem job_bound (h : r.sized U) (k : ℕ) (hk : k.size≤width r.s) :
    (r.job k).bound ≤ maxJob U := by
  have cap := h.1
  have le : width r.s ≤ (U+2)^Classical.choose width_small :=
    (Classical.choose_spec width_small _).trans (Nat.pow_le_pow_left (by omega) _)
  change size r.s + k.size + r.d + r.W + r.K ≤ _
  unfold maxJob
  omega

theorem combined (l : Bool) : Small Job.bound
    (fun j=>j.v.1.size+j.v.2.size+(Job.first l j).size+(Job.second l j).size) :=
  (Job.v_small.add (Job.argument l).1.width).add (Job.argument l).2.width

def pointCap (l : Bool) (U : ℕ) := U+(maxJob U+2)^Classical.choose (combined l)

theorem point_width (l : Bool) (h : r.sized U) (k : ℕ) (hk : k.size≤width r.s) :
    Point.Width (r.task l (r.job k).v) (pointCap l U) := by
  have b := (Classical.choose_spec (combined l) (r.job k)).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (r.job_bound h _ hk) 2) _)
  dsimp only at b
  have z := h.2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (r.job k).v.1.size+(r.job k).v.2.size ≤ _
    unfold pointCap; omega
  · exact z.1.trans (Nat.le_add_right _ _)
  · exact z.2.1.trans (Nat.le_add_right _ _)
  · exact z.2.2.trans (Nat.le_add_right _ _)
  · change (Job.first l (r.job k)).size ≤ _
    unfold pointCap; omega
  · change (Job.second l (r.job k)).size ≤ _
    unfold pointCap; omega

theorem decode_eq (k : ℕ) :
    (decoded (r.point k)).1=decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope k :=
  BitPrivateStripDecodePrice.decode_value _ _ _ _ _ _ _

theorem point_rate {X : ℕ→Type} {u : Cost X} (l : Bool) (hu : Rate 0 u) :
    Rate 0 (fun N x=>pointCap l (u N x)) :=
  hu.add (((hu.add ((hu.add (.c 2)).pow (Classical.choose width_small))).add (.c 2)).pow
    (Classical.choose (combined l)))

end Request
end
end BitYSource.Rank
set_option linter.hashCommand false in
#print axioms BitYSource.Rank.Request.point_rate
