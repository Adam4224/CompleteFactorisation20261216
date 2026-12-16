module

public import LateAuxiliaryIncomingDebit
public import LateAuxiliaryOwnDebitReference

@[expose] public section

/-! Astra 6.2. Loss of a good-parent threshold pays genuine numerical
child occurrences on the very same finite field, before parity deletion. -/
noncomputable section
namespace LateAuxiliaryParentLoss
open Finset Real FifthIncoming FifthIncomingPublic LateAuxiliarySchedule
open LateAuxiliaryExecutionCounts
open LateAuxiliaryExecutedTree (children Child childData)
open LateAuxiliaryIncomingDebit (incidence bandIncidence taggedIncidence)
open LateAuxiliaryIncomingBudget (own parentWeight sourceWeight)
open LateAuxiliaryOwnDebitReference (floorConstant lossFactor fp lp)
open AuxiliaryExecutedFrame (Mode)
open MainParentChildIncidences (tapeForm)
open FieldIncidences (Point)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000

def weightedLoss {n : ℕ} (j N Q r : ℕ) (R : Row) (m : Mode)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (later : State) :=
  (1/((m.parent:ℝ)*own j R N m.parent m.tag))*
    ∑q∈children j R N,∑s∈range q,if later q Q r (s:ZMod q) xs then
      incidence j N R m.tag m.parent (phase m).val (fun _ _=>f) Q r (s:ZMod q) xs else 0

theorem pointwise {j N n Q r : ℕ} {R : Row} (m : Mode) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (later : State) (jp : 0<N.size)
    (root : 0<m.parent) (τp : 0<own j R N m.parent m.tag) (O : Prop)
    (valid : ¬O → ¬Q∣N)
    (letpay : ¬O →
      let P:=m.rationalSet (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r
      let Z:=m.ordinarySet (tapeForm Q r f xs) (childAt j R N) (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r
      let μ:=nativeMean j N Q r R m f jp
      LateAuxiliaryDensity.reference j R N m.parent m.tag/2≤(P.card:ℝ) ∧
        μ/2≤(Z.card:ℝ) ∧ (Z.card:ℝ)≤3*μ/2 ∧ floorConstant*own j R N m.parent m.tag≤μ) :
    (if ¬good j N Q r R m f xs later jp then (1:ℝ)/m.parent else 0)≤
      (if O then (1:ℝ)/m.parent else 0)+lossFactor*weightedLoss j N Q r R m f xs later := by
  let τ:=own j R N m.parent m.tag
  let μ:=nativeMean j N Q r R m f jp
  let I:=fun q s=>incidence j N R m.tag m.parent (phase m).val (fun _ _=>f) Q r (s:ZMod q) xs
  let L:=∑q∈children j R N,∑s∈range q,if later q Q r (s:ZMod q) xs then I q s else 0
  let a:=1/((m.parent:ℝ)*τ)
  have a0 : 0≤a := one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) τp.le)
  have w0 : 0≤I := fun _ _=>by dsimp only [I,incidence];split <;> norm_num
  have L0 : 0≤L := sum_nonneg (fun q _=>sum_nonneg (fun s _=>by split <;> first | exact w0 _ _ | exact le_rfl))
  have debt0 : 0≤lossFactor*(a*L) := mul_nonneg lp.le (mul_nonneg a0 L0)
  change _≤_+lossFactor*(a*L)
  by_cases direct : O
  · rw [if_pos direct]
    split
    · exact le_add_of_nonneg_right debt0
    · exact add_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) debt0
  rw [if_neg direct,zero_add]
  by_cases ok : good j N Q r R m f xs later jp
  · rw [if_neg (not_not_intro ok)]
    exact debt0
  rw [if_pos ok]
  obtain ⟨p0,z0,z1,lower⟩:=letpay direct
  have kd : ((clean j N Q r R m f xs later).card:ℝ)<μ/4 :=
    lt_of_not_ge (fun h=>ok ⟨p0,z0,z1,h⟩)
  have lost := DescendantRecurrence.lost (tapeForm Q r f xs) (carrier j N Q r R m) (childAt j R N)
    m.parent (phase m).val (children j R N) (fun q s=>later q Q r (s:ZMod q) xs)
  have eqL (q s : ℕ) : I q s=(FieldIncidences.X (tapeForm Q r f xs) (carrier j N Q r R m)
    (childAt j R N) m.parent (phase m).val q ((s:ZMod q).val):ℝ) := by
    dsimp only [I]
    rw [incidence,if_neg (valid direct)]
    rfl
  have lostL : ((m.ordinarySet (tapeForm Q r f xs) (childAt j R N)
      (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r).card:ℝ)≤
    ((clean j N Q r R m f xs later).card:ℝ)+L := by
    have zEq : m.ordinarySet (tapeForm Q r f xs) (childAt j R N)
        (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r=
      FieldIncidences.candidates (tapeForm Q r f xs) (carrier j N Q r R m)
        (childAt j R N) m.parent (phase m).val := by cases m <;> rfl
    have sw :
        (∑q∈children j R N,∑s∈range q,if later q Q r (s:ZMod q) xs then
          (FieldIncidences.X (tapeForm Q r f xs) (carrier j N Q r R m) (childAt j R N)
            m.parent (phase m).val q s:ℝ) else 0)=L := by
      apply sum_congr rfl
      intro q hq
      let u : Child j R N:=⟨q,hq⟩
      letI : NeZero q := ⟨(childData u).1.ne_zero⟩
      apply sum_congr rfl
      intro s hs
      rw [eqL,ZMod.val_natCast_of_lt (mem_range.mp hs)]
    rw [zEq]
    exact lost.trans_eq (by rw [sw];rfl)
  have amount : floorConstant*τ/4≤L := by linarith only [z0,lower,kd,lostL]
  have eq : (1:ℝ)/m.parent=lossFactor*(a*(floorConstant*τ/4)) := by
    dsimp only [a,lossFactor]
    field_simp [fp.ne',show τ ≠ 0 from τp.ne',Nat.cast_ne_zero.mpr root.ne'] <;> ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left amount a0) lp.le

end LateAuxiliaryParentLoss
set_option linter.hashCommand false in
#print axioms LateAuxiliaryParentLoss.pointwise
