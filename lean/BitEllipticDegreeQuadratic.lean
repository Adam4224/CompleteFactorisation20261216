module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The degree-parallelogram argument for the Frobenius
characteristic equation. The proof identifies the exact additional
degree of the composition (1−F)(1+F) needed by the point calculation. -/
namespace BitEllipticDegreeQuadratic
variable {E : Type*} [AddCommGroup E]
variable (degree : E→ℤ)
variable (zero : degree 0=0)
variable (parallelogram : ∀ X Y,degree (X+Y)+degree (X-Y)=2*(degree X+degree Y))

def pair (X Y : E) : ℤ := degree (X+Y)-degree X-degree Y

include zero parallelogram in
theorem degree_neg (X : E) : degree (-X)=degree X := by
  have e := parallelogram 0 X
  rw [zero_add,zero_sub,zero,zero_add] at e
  omega

theorem pair_symm (X Y : E) : pair degree X Y=pair degree Y X := by
  unfold pair
  rw [add_comm X Y]
  ring

include zero parallelogram in
theorem pair_neg_left (X Y : E) : pair degree (-X) Y= -(pair degree X Y) := by
  have e := parallelogram Y X
  rw [add_comm Y X,sub_eq_add_neg,add_comm Y (-X)] at e
  unfold pair
  rw [degree_neg degree zero parallelogram]
  omega

include parallelogram in
private theorem pair_add_sub (X Y Z : E) :
    pair degree (X+Y) Z+pair degree (X-Y) Z=2*pair degree X Z := by
  have h := parallelogram (X+Z) Y
  have e₁ : (X+Z)+Y=(X+Y)+Z := by abel
  have e₂ : (X+Z)-Y=(X-Y)+Z := by abel
  rw [e₁,e₂] at h
  have g := parallelogram X Y
  unfold pair
  omega

include zero parallelogram in
theorem pair_add (X Y Z : E) : pair degree (X+Y) Z=pair degree X Z+pair degree Y Z := by
  have pos := pair_add_sub degree parallelogram X Y Z
  have neg := pair_add_sub degree parallelogram Y X Z
  have sub : Y-X= -(X-Y) := by abel
  rw [add_comm Y X,sub,pair_neg_left degree zero parallelogram] at neg
  omega

include zero parallelogram in
theorem pair_zsmul_left (r : ℤ) (X Y : E) : pair degree (r • X) Y=r*pair degree X Y := by
  let f : E→+ℤ :=
    { toFun := fun W=>pair degree W Y
      map_zero' := by
        change pair degree 0 Y=0
        rw [pair,zero_add,zero,sub_zero,sub_self]
      map_add' := fun W Z=>pair_add degree zero parallelogram W Z Y }
  change f (r • X) = r * f X
  simpa [zsmul_eq_mul] using map_zsmul f r X

include zero parallelogram in
theorem pair_zsmul_right (r : ℤ) (X Y : E) : pair degree X (r • Y)=r*pair degree X Y := by
  rw [pair_symm degree X,pair_zsmul_left degree zero parallelogram,pair_symm degree Y X]

include zero parallelogram in
theorem pair_self (X : E) : pair degree X X=2*degree X := by
  have e := parallelogram X X
  rw [sub_self,zero,add_zero] at e
  unfold pair
  omega

include zero parallelogram in
theorem degree_zsmul (r : ℤ) (X : E) : degree (r • X)=r^2*degree X := by
  have e : 2*degree (r • X)=2*(r^2*degree X) := by
    calc
      _ = pair degree (r • X) (r • X) := (pair_self degree zero parallelogram _).symm
      _ = _ := by
        rw [pair_zsmul_left degree zero parallelogram,pair_zsmul_right degree zero parallelogram,
          pair_self degree zero parallelogram]
        ring
  omega

include parallelogram in
theorem degree_sub (X Y : E) : degree (X-Y)=degree X+degree Y-pair degree X Y := by
  have h := parallelogram X Y
  unfold pair
  omega

theorem degree_add (X Y : E) : degree (X+Y)=degree X+degree Y+pair degree X Y := by
  unfold pair
  omega

include zero parallelogram in
/-- Once the known degree p, the exact point count for 1−F, and the
composition degree are installed, the characteristic expression has
zero degree. This does not require separability of F. -/
theorem characteristic_degree (F : E→+E) (g : E) (p : ℤ)
    (scaling : ∀ X,degree (F X)=p*degree X) (base : degree g=1)
    (composition : degree (g-F (F g))=degree (g-F g)*degree (g+F g)) :
    degree (F (F g)-(p+1-degree (g-F g)) • F g+p • g)=0 := by
  let t := p+1-degree (g-F g)
  let a := F (F g)
  let b := F g
  have db : degree b=p := by rw [show b=F g from rfl,scaling,base,mul_one]
  have da : degree a=p^2 := by rw [show a=F b from rfl,scaling,db,pow_two]
  have bg : pair degree b g=t := by
    rw [pair_symm degree b g]
    have e := degree_sub degree parallelogram g b
    change degree (g-F g)=degree g+degree b-pair degree g b at e
    rw [base,db] at e
    dsimp only [t]
    omega
  have ab : pair degree a b=p*t := by
    change pair degree (F b) (F g)=p*t
    calc
      _ = degree (F (b+g))-degree (F b)-degree (F g) := by rw [pair,map_add]
      _ = p*pair degree b g := by rw [scaling (b+g),scaling b,scaling g,pair,db,base]; ring
      _ = _ := by rw [bg]
  have ga : pair degree g a=t^2-2*p := by
    have minus : degree (g-b)=p+1-t := by dsimp only [b,t]; omega
    have plus : degree (g+b)=1+p+t := by rw [degree_add degree,base,db,pair_symm degree g b,bg]
    change degree (g-a)=degree (g-b)*degree (g+b) at composition
    rw [minus,plus] at composition
    have diff := degree_sub degree parallelogram g a
    rw [base,da] at diff
    linear_combination diff-composition
  change degree (a-t • b+p • g)=0
  rw [degree_add degree,degree_sub degree parallelogram,degree_zsmul degree zero parallelogram,
    degree_zsmul degree zero parallelogram,pair_zsmul_right degree zero parallelogram t a b,
    pair_zsmul_right degree zero parallelogram p (a-t • b) g,
    show a-t • b=a+(-(t • b)) from sub_eq_add_neg _ _,pair_add degree zero parallelogram,
    pair_neg_left degree zero parallelogram,
    pair_zsmul_left degree zero parallelogram,ab,bg,pair_symm degree a g,ga,da,db,base]
  ring

end BitEllipticDegreeQuadratic

set_option linter.hashCommand false in
#print axioms BitEllipticDegreeQuadratic.characteristic_degree
