module

public import BitGenusCMQuartetDescent
public import BitGenusThetaBranchOrder

@[expose] public section

/-! The product with the reversed section is a product of four
secants, up to the constant from choosing a balanced fourth lift. -/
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

theorem balanced_lift (i j k l : A J) (h : i+j+k+l = 0) :
    ∃ U : Quartet (surface D J), ∃ c : κ D.place.V, c ≠ 0 ∧
      (∀ z, quart D J ord reg U z = 0 ↔
        z.val ∈ (thetaSet D J ord reg).axis i ∨ z.val ∈ (thetaSet D J ord reg).axis j ∨
        z.val ∈ (thetaSet D J ord reg).axis k ∨ z.val ∈ (thetaSet D J ord reg).axis l) ∧
      ∀ z, quart D J ord reg U z * quart D J ord reg U.rev z =
        c * (sec D J ord reg i z * sec D J ord reg j z * sec D J ord reg k z * sec D J ord reg l z) := by
  let N := sectionData D J
  let u := representative D J i
  let v := representative D J j
  let w := representative D J k
  let r := -(u+v+w)
  let U : Quartet (surface D J) := ⟨u,v,w,r,add_neg_cancel _⟩
  have hr : (surface D J).proj r.val = points D.choice J l := by
    change (surface D J).proj (-(u.val+v.val+w.val)) = _
    rw [map_neg,map_add,map_add,rep_proj,rep_proj,rep_proj,← map_add,← map_add,← map_neg,
      neg_eq_of_add_eq_zero_right h]
  obtain ⟨c,hc,e⟩ := N.pair_congr (prime_two D) (hr.trans (rep_proj D J l).symm)
  refine ⟨U,c,hc,fun z => ?_,fun z => ?_⟩
  · change N.four u v w r (row D J ord z.val) = 0 ↔ _
    simp only [four,mul_eq_zero,or_assoc]
    rw [row_zero D J ord reg z.val l hr,row_zero D J ord reg z.val i (rep_proj D J _),
      row_zero D J ord reg z.val j (rep_proj D J _),row_zero D J ord reg z.val k (rep_proj D J _)]
  unfold quart
  rw [Quartet.product,show U.d = r from rfl,e,mul_left_comm _ c]
  rfl

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.balanced_lift
