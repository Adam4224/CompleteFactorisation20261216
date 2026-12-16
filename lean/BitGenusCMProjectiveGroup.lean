module

public import BitGenusCMProjectiveLaw

@[expose] public section

/-! An abelian group on the projective closure, and the homomorphism from the original parameter group. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]


namespace Model
variable {W : G → I → K} (D : Model W)

def origin := point (Cone.coord W 0) (D.ne 0)
def sum (x y : Point W) : Point W :=
  point (D.closure x.cone y.cone (D.complete x y).choose) (D.complete x y).choose_spec

def neg (x : Point W) : Point W :=
  point (x.cone.map D.polyRev fun a y => by rw [D.flip]; exact (Cone.coord _ _).smul _)
    (D.rev_ne x)

theorem sum_repr (x y : Point W) :
    ∃ (j : I) (a : K), a ≠ 0 ∧ (D.sum x y).val = a • D.col j x.val y.val :=
  ⟨(D.complete x y).choose,norm_spec _⟩

theorem sum_comm (x y : Point W) : D.sum x y = D.sum y x :=
  Point.ext ((D.comm x.cone y.cone _ _).norm_eq (D.complete x y).choose_spec (D.complete y x).choose_spec)

theorem sum_assoc (x y z : Point W) : D.sum (D.sum x y) z = D.sum x (D.sum y z) := by
  apply Point.eq
  obtain ⟨i,a,_,e⟩ := D.sum_repr x y
  obtain ⟨k,b,_,h⟩ := D.sum_repr y z
  obtain ⟨j,c,_,r⟩ := D.sum_repr (D.sum x y) z
  obtain ⟨l,d,_,s⟩ := D.sum_repr x (D.sum y z)
  have u : D.col j (D.sum x y).val z.val = (a^2*1^2) • D.col j (D.col i x.val y.val) z.val := by
    rw [e,← D.scale,one_smul]
  have v : D.col l x.val (D.sum y z).val = (1^2*b^2) • D.col l x.val (D.col k y.val z.val) := by
    rw [h,← D.scale,one_smul]
  rw [r,s,u,v]
  intro t w
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination c * d * (a^2*1^2) * (1^2*b^2) * D.assoc x.cone y.cone z.cone i j k l t w

theorem sum_zero (x : Point W) : D.sum D.origin x = x := by
  apply Point.eq
  obtain ⟨j,a,_,e⟩ := D.sum_repr D.origin x
  obtain ⟨b,_,h⟩ := norm_spec (W 0)
  change D.origin.val = _ at h
  rw [e,h,← one_smul K x.val,D.scale,one_smul K x.val]
  intro t w
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination a * (b^2*1^2) * D.identity x.cone j t w

theorem sum_neg (x : Point W) : D.sum (D.neg x) x = D.origin := by
  apply Point.eq
  obtain ⟨j,a,_,e⟩ := D.sum_repr (D.neg x) x
  obtain ⟨b,_,h⟩ := norm_spec (D.rev x.val)
  obtain ⟨c,_,r⟩ := norm_spec (W 0)
  change (D.neg x).val = _ at h
  change D.origin.val = _ at r
  have s : D.col j (D.neg x).val x.val = (b^2*1^2) • D.col j (D.rev x.val) x.val := by
    rw [h,← D.scale,one_smul]
  rw [e,s,r]
  intro t w
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination a * c * (b^2*1^2) * D.inverse x.cone j t w

def Carrier (_D : Model W) := Point W

instance carrierZero : Zero D.Carrier := ⟨D.origin⟩
instance carrierAdd : Add D.Carrier := ⟨D.sum⟩
instance carrierNeg : Neg D.Carrier := ⟨D.neg⟩

instance group : AddCommGroup D.Carrier where
  add := D.sum
  zero := D.origin
  neg := D.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := D.sum_assoc
  add_comm := D.sum_comm
  zero_add := D.sum_zero
  add_zero x := (D.sum_comm x _).trans (D.sum_zero x)
  neg_add_cancel := D.sum_neg

def param : G →+ D.Carrier where
  toFun x := point (Cone.coord W x) (D.ne x)
  map_zero' := rfl
  map_add' x y := by
    let u := point (Cone.coord W x) (D.ne x)
    let v := point (Cone.coord W y) (D.ne y)
    change point _ _ = D.sum u v
    apply Point.ext
    obtain ⟨a,_,ha⟩ := norm_spec (W x)
    obtain ⟨b,_,hb⟩ := norm_spec (W y)
    change u.val = _ at ha
    change v.val = _ at hb
    let j := (D.complete u v).choose
    have h : D.col j u.val v.val ≠ 0 := (D.complete u v).choose_spec
    obtain ⟨c,e⟩ := D.law j a b x y
    rw [← ha,← hb] at e
    change norm (W (x+y)) = norm (D.col j u.val v.val)
    rw [e] at h ⊢
    exact (norm_smul (show c ≠ 0 by rintro rfl; simp at h) _).symm

end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.param
