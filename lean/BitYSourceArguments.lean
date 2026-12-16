module

public import BitYSourceDigits
public import BitYPublicRankRate

@[expose] public section

/-! Uniform preprocessing of the two private point arguments. In a
top frame only the rational norm is divided by the parent. Internal
frames use the quotient of the algebraic norm instead. -/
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

open Transaction (along)
open BitYProbeCount (fstFast sndFast)
open Floor.Rank (decoded rep encode chosen)

structure Job where
  p : Floor.Rank.Input
  d : ℕ
  F : FieldIncidences.Form d
  f : T
  W : ℕ
  K : ℕ
  coeff : ∀ j, Call f (num j.val) (integer (F j)) K
  lim : ∀ j, (F j).natAbs.size ≤ W

namespace Job
def args (j : Job) := T.pair (Floor.Rank.input j.p) (.pair (num j.d) j.f)
def bound (j : Job) := Floor.Rank.size j.p+j.d+j.W+j.K
def v (j : Job) := chosen j.p
def norm (j : Job) : Norm.Input :=
  ⟨j.d,j.F,j.f,j.W,j.K,j.v.1,j.v.2,j.coeff,j.lim⟩

theorem p_small : Small bound (fun j=>Floor.Rank.size j.p) :=
  Small.scale.mono (fun j=>by unfold bound; omega)
theorem v_small : Small bound (fun j=>j.v.1.size+j.v.2.size) :=
  along Floor.Rank.point_size Job.p p_small

theorem liftFast {S : Type} {e : S→T} {w : S→ℕ} {x : S→T} (h : Fast e w x) (f : Job→S)
    (hw : Small bound (fun j=>w (f j))) (a : Fast args bound (fun j=>e (f j))) :
    Fast args bound (fun j=>x (f j)) :=
  Fast.bind id a (BitYFlag.enlarge (h.pull f) hw)

theorem init : Fast args bound (fun j=>.pair (Floor.Rank.input j.p) (.pair (num j.d) j.f)) := .input

theorem decoded_fast : Fast args bound (fun j=>rep (decoded j.p)) :=
  liftFast Floor.Rank.decode_fast Job.p p_small init.left

theorem coords : Num args bound (fun j=>j.v.1) ∧ Num args bound (fun j=>j.v.2) := by
  have u := fstFast (fstFast decoded_fast)
  refine ⟨⟨v_small.mono (fun _=>Nat.le_add_right _ _),(fstFast u).output_eq ?_⟩,
    ⟨v_small.mono (fun _=>Nat.le_add_left _ _),(sndFast u).output_eq ?_⟩⟩
  all_goals
    intro j
    unfold v chosen rep
    cases (decoded j.p).1 <;> rfl

theorem magnitude : Num args bound (fun j=>BitPrivateInternalInput.norm j.F j.v) := by
  have w : Small bound Job.W := Small.scale.mono (by intro j; unfold bound; omega)
  have d : Small bound Job.d := Small.scale.mono (by intro j; unfold bound; omega)
  have h : Small bound (fun j=>Norm.bound (norm j)) :=
    (Small.scale.add v_small).mono (by intro j; unfold bound; dsimp only [Norm.bound,norm]; omega)
  have sz := ((w.add ((d.mul coords.1.width).add (.const 1))).add
    ((d.mul coords.2.width).add (.const 1))).add (d.add (.const 1))
  refine ⟨sz.mono ?_,liftFast Norm.fast norm h (init.right.left.pair
    (init.right.right.pair (coords.1.fast.pair coords.2.fast)))⟩
  intro j
  have a := Norm.width (norm j) ((norm j).d+1) le_rfl
  rw [Norm.answer] at a
  exact a

def first (l : Bool) (j : Job) :=
  let a := j.p.r*j.v.2-j.p.Q*j.v.1
  if l then a else a/j.p.q

def second (l : Bool) (j : Job) :=
  let b := BitPrivateInternalInput.norm j.F j.v
  if l then b/j.p.q else b

theorem argument (l : Bool) : Num args bound (first l) ∧ Num args bound (second l) := by
  have q : Num args bound (fun j=>j.p.q) :=
    ⟨along Floor.Rank.arg_q.width Job.p p_small,init.left.left⟩
  have Q : Num args bound (fun j=>j.p.Q) :=
    ⟨along Floor.Rank.arg_Q.width Job.p p_small,init.left.right.right.right.left⟩
  have r : Num args bound (fun j=>j.p.r) :=
    ⟨along Floor.Rank.arg_r.width Job.p p_small,init.left.right.right.right.right.left⟩
  have a := (r.mul coords.2).sub (Q.mul coords.1)
  cases l
  · exact ⟨a.div q,magnitude⟩
  · exact ⟨a,magnitude.div q⟩

def output (l : Bool) (j : Job) := T.pair (rep (decoded j.p)).left
  (.pair (encode j.v) (.pair (num (first l j)) (num (second l j))))

theorem fast (l : Bool) : Fast args bound (output l) :=
  (fstFast decoded_fast).pair ((coords.1.fast.pair coords.2.fast).pair
    ((argument l).1.fast.pair (argument l).2.fast))

theorem uniform (l : Bool) : ∃ p : T, ∃ d : ℕ, ∀ j c,
    Within p (.pair (args j) c) (output l j) ((bound j+2)^d) := by
  obtain ⟨p,_,⟨d,b⟩,u⟩ := fast l
  exact ⟨p,d,fun j c=>(u j c).mono (b j)⟩

def core (l : Bool) := Classical.choose (uniform l)
def exponent (l : Bool) := Classical.choose (Classical.choose_spec (uniform l))

theorem core_run (l : Bool) (j : Job) (c : T) :
    Within (core l) (.pair (args j) c) (output l j) ((bound j+2)^exponent l) :=
  Classical.choose_spec (Classical.choose_spec (uniform l)) j c

end Job
end
end BitYSource.Rank
set_option linter.hashCommand false in
#print axioms BitYSource.Rank.Job.core_run
