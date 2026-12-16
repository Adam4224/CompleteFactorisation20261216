module

public import BitGenusCMQuartetSpace
public import BitGenusCMRestrictedPair
public import BitGenusThetaQuartetRank

@[expose] public section

/-! Restrict level-four forms to seven dimensions on the periodic curve. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)

open Projective

def row (x : A J) := representative D J (x + offset D J ord)

def pullFour : Hilbert.space (sectionData D J).coord 1 →ₗ[κ D.place.V] (A J → κ D.place.V) where
  toFun f x := f.val (row D J ord x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def onFour : (pullFour D J ord).range →ₗ[κ D.place.V]
    ((thetaSet D J ord reg).S → κ D.place.V) where
  toFun f x := f.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def spaceFour := (onFour D J ord reg).range

theorem four_mem (u v w r : Q (surface D J)) (h : u+v+w+r = 0) :
    (fun x => (sectionData D J).four u v w r (row D J ord x)) ∈ (pullFour D J ord).range :=
  ⟨⟨_,(frame D J).balanced u v w r h⟩,rfl⟩

theorem row_zero (x t : A J) {v : Q (surface D J)}
    (h : (surface D J).proj v.val = points D.choice J t) :
    (sectionData D J).valQ (row D J ord x - v) = 0 ↔ x ∈ (thetaSet D J ord reg).axis t := by
  have e : (surface D J).proj ((row D J ord x).val - v.val) = points D.choice J (x-t+offset D J ord) := by
    rw [map_sub,h,row,rep_proj,← map_sub,add_sub_right_comm]
  change (sectionData D J).value ((row D J ord x).val - v.val) = 0 ↔
    x-t ∈ (rational D J ord reg).divisor.S
  rw [← support_iff D J e,support_eq]
  rfl

theorem quartets : (thetaSet D J ord reg).Quartets (pullFour D J ord).range := by
  intro i j k l h
  let u := representative D J i
  let v := representative D J j
  let w := representative D J k
  let r := -(u+v+w)
  have hr : (surface D J).proj r.val = points D.choice J l := by
    change (surface D J).proj (-(u.val+v.val+w.val)) = _
    rw [map_neg,map_add,map_add,rep_proj,rep_proj,rep_proj,← map_add,← map_add,← map_neg,
      neg_eq_of_add_eq_zero_right h]
  refine ⟨_,four_mem D J ord u v w r (add_neg_cancel _),fun z => ?_⟩
  simp only [four,mul_eq_zero,row_zero D J ord reg z l hr,or_assoc]
  rw [row_zero D J ord reg z i (rep_proj D J _),row_zero D J ord reg z j (rep_proj D J _),
    row_zero D J ord reg z k (rep_proj D J _)]

theorem seven : Module.Finite (κ D.place.V) (spaceFour D J ord reg) ∧
    finrank (κ D.place.V) (spaceFour D J ord reg) ≤ 7 := by
  let K := κ D.place.V
  let W := (pullFour D J ord).range
  let T := thetaSet D J ord reg
  let B := onFour D J ord reg
  obtain ⟨fin,dim⟩ := (frame D J).sixteen
  let : Module.Finite K W := inferInstanceAs (Module.Finite _ (pullFour D J ord).range)
  have small := (pullFour D J ord).finrank_range_le.trans dim
  have nine := T.nine W (quartets D J ord reg)
  let i : Theta.cut W T.S →ₗ[K] B.ker := {
    toFun f := ⟨⟨f.val,f.property.1⟩,LinearMap.mem_ker.mpr (funext fun x => f.property.2 _ x.property)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have inj : Function.Injective i := fun _ _ e => Subtype.ext
    (congrArg (fun z : B.ker => z.val.val) e)
  have big := nine.trans (LinearMap.finrank_le_finrank_of_injective inj)
  have total : finrank K B.range + finrank K B.ker ≤ 16 :=
    B.finrank_range_add_finrank_ker.trans_le small
  refine ⟨inferInstanceAs (Module.Finite _ B.range),?_⟩
  change finrank K B.range ≤ 7
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left big _).trans total)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.seven
