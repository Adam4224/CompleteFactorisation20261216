module

public import BitGenusThetaDisplayMatch
public import BitGenusThetaChords

@[expose] public section

/-! Parameterize the line from any geometric branch and allow
an arbitrary affine change on its complement. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]
open BitGenusThetaSections

def moveLine (b u v : k) : Option k → Option k
  | none => some b
  | some t => param (some b) (u*t+v)

theorem move_bijective (b v : k) {u : k} (hu : u ≠ 0) :
    Function.Bijective (moveLine b u v) := by
  constructor
  · rintro (_|x) (_|y) e
    · rfl
    · exact (avoids (some b) (u*y+v) e.symm).elim
    · exact (avoids (some b) (u*x+v) e).elim
    exact congrArg some (mul_left_cancel₀ hu (add_right_cancel (param_inj (some b) e)))
  intro z
  by_cases h : z = some b
  · exact ⟨none,h.symm⟩
  obtain ⟨t,e⟩ := fills h
  exact ⟨some ((t-v)/u),by rw [moveLine,mul_div_cancel₀ _ hu,sub_add_cancel,e]⟩

variable {q : X → Option k} {j : k →+* K} {P : ProjectionData q j} {b u v : k}
structure Reframe (P : ProjectionData q j) (b u v : k) extends P.Frame b where
  unit : u ≠ 0

namespace Reframe
variable (L : Reframe P b u v)

def e := Equiv.ofBijective (moveLine b u v) (move_bijective b v L.unit)
def x (z : X) := L.e.symm (q z)
def w (z : X) := if q z = some b then P.d z / (j u)^2 else L.l z

theorem onto : Function.Surjective L.x := L.e.symm.surjective.comp P.onto

theorem coord (z : X) : q z = moveLine b u v (L.x z) := (L.e.apply_symm_apply _).symm

theorem pole (z : X) : L.x z = none ↔ q z = some b :=
  L.e.symm_apply_eq.trans Iff.rfl

theorem finite {z : X} {t : k} (h : L.x z = some t) :
    q z = param (some b) (u*t+v) := by rw [L.coord z,h,moveLine]

theorem weight (z : X) : L.w z ≠ 0 := by
  unfold w
  split
  · next h => exact div_ne_zero (P.den_ne h) (pow_ne_zero _ ((map_ne_zero_iff j j.injective).mpr L.unit))
  · next h =>
    obtain ⟨t,ht⟩ := fills h
    exact (L.scale _ _ ht.symm).1

theorem quad (a d : k) :
    (fun z => L.w z * quadValue j a d (L.x z)) ∈ P.V := by
  let r := u*a+v
  let s := u*d+v
  let g := P.d - j (r+s) • P.lin b + j (r*s) • L.l
  have gm : g ∈ P.V :=
    P.V.add_mem (P.V.sub_mem P.den (P.V.smul_mem _ (P.lin_mem _))) (P.V.smul_mem _ L.mem)
  have e : (fun z => L.w z * quadValue j a d (L.x z)) = ((j u)^2)⁻¹ • g := by
    funext z
    have nu := (map_ne_zero_iff j j.injective).mpr L.unit
    cases h : L.x z with
    | none =>
      have hz := (L.pole z).mp h
      simp [w,hz,g,L.top z hz,P.lin_finite _ hz,quadValue,div_eq_mul_inv,mul_comm]
    | some t =>
      have hz := L.finite h
      have nw : q z ≠ some b := fun e => avoids _ _ (hz.symm.trans e)
      obtain ⟨_,m,n⟩ := L.scale _ _ hz
      simp only [w,ite_eq_right nw,quadValue,g,r,s,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
        smul_eq_mul,m,n,map_add,map_sub,map_mul]
      field_simp
      ring
  exact e.symm ▸ P.V.smul_mem _ gm

end Reframe
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Reframe.quad
