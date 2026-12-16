module

public import PhysicalSignedPartition
public import PhysicalCentralRows

@[expose] public section

/-! Astra 6.2. The oscillation price for an entire signed radial grid, and
the normalized error price when the determinant and phase bounds are given. -/
noncomputable section
namespace PhysicalRectangleBudget
open Real SignedCellTransport PhysicalArithmeticRectangle

theorem coordinates {k : ℕ} (kp : 0<k) (w : Window k) {X a r : ℝ}
    (rz : 0≤r) (r1 : r≤1) (az : 0≤a) (endpoint : (w.start:ℝ)≤X)
    (len : (w.len:ℝ)≤2*r*X) (center : |w.center|≤X) (scale : X≤a*w.width) :
    spread w≤2*r*a ∧ |coordStart kp w|+2*r*a≤4*a := by
  have sg := congrArg (fun z : ℤ => (z:ℝ)) w.unit
  push_cast at sg
  have unit : |(w.sign:ℝ)|=1 := by rw [←Real.sqrt_sq_eq_abs,pow_two,sg,Real.sqrt_one]
  have triangle := abs_sub_le ((w.sign:ℝ)*w.start) 0 w.center
  rw [sub_zero,zero_sub,abs_neg,abs_mul,unit,one_mul,abs_of_nonneg (Nat.cast_nonneg w.start : 0≤(w.start:ℝ))] at triangle
  have a₁ : |coordStart kp w|≤2*a := by
    change |((w.sign:ℝ)*w.start-w.center)/w.width|≤2*a
    rw [abs_div,abs_of_pos w.wp];apply (div_le_iff₀ w.wp).mpr
    linarith only [triangle,endpoint,center,scale]
  constructor
  · apply (div_le_iff₀ w.wp).mpr
    have t := mul_le_mul_of_nonneg_left scale (mul_nonneg (by norm_num : (0:ℝ)≤2) rz)
    calc (w.len:ℝ) ≤ 2*r*X := len
         _ ≤ 2*r*(a*w.width) := t
         _ = 2*r*a*w.width := by ring
  · nlinarith only [a₁,mul_le_mul_of_nonneg_right r1 az]

theorem oscillation {a r τ Θ : ℝ} (rz : 0≤r) (angle : 1/τ^2≤Θ^2) :
    2*(Real.pi*(10*(4*a)*(2*r*a)/τ^2))≤160*Real.pi*r*a^2*Θ^2 := by
  have c : 0≤160*Real.pi*r*a^2 := by positivity
  have h := mul_le_mul_of_nonneg_left angle c
  calc _ = (160*Real.pi*r*a^2)*(1/τ^2) := by ring
       _ ≤ _ := h

theorem scheduled {a t g d Θ c τ : ℝ} (tz : 0≤t) (gp : 0<g) (dp : 0<d) (tp : 0<Θ)
    (angle : 1/τ^2≤(c*Θ)^2) (price : 160*Real.pi*a^2*c^2*t^2≤g*d) :
    let r := t^10/(g*d*Θ^2)
    2*(Real.pi*(10*(4*a)*(2*r*a)/τ^2))≤t^8 := by
  intro r
  have gz := mul_pos gp dp
  have den := mul_pos gz (sq_pos_of_pos tp)
  have rz : 0≤r := div_nonneg (pow_nonneg tz _) den.le
  have raw := oscillation (a:=a) rz angle
  apply raw.trans
  have eq : 160*Real.pi*r*a^2*(c*Θ)^2=(160*Real.pi*a^2*c^2*t^2)*t^8/(g*d) := by
    dsimp only [r];field_simp [gp.ne',dp.ne',tp.ne'] <;> ring
  rw [eq];apply (div_le_iff₀ gz).mpr
  exact (mul_le_mul_of_nonneg_right price (pow_nonneg tz _)).trans_eq (mul_comm _ _)

theorem normalized {H J u v p p' W W' C C' q η : ℝ}
    (cz : 0≤C) (dz : 0≤C') (qz : 0≤q) (q1 : q≤1) (hz : 0≤η) (half : η≤1/2) (small : η≤q)
    (e : H≤C^2*q) (e' : J≤C'^2*q) (uz : 0≤u) (vz : 0≤v) (peak : p≤C) (peak' : p'≤C')
    (left : u≤C*q) (right : v≤C'*q) (aw' : 0≤W') (cap : W≤C) (cap' : W'≤C') :
    (9*(Real.sqrt H*Real.sqrt J+u*p'+p*v+u*v)+η*(W*W'))/(1-η)≤74*(C*C')*q := by
  have sl := Real.sqrt_le_sqrt e
  have sr := Real.sqrt_le_sqrt e'
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq cz] at sl
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq dz] at sr
  have s := mul_le_mul sl sr (Real.sqrt_nonneg _) (mul_nonneg cz (Real.sqrt_nonneg _))
  have sq := Real.mul_self_sqrt qz
  have h₀ : Real.sqrt H*Real.sqrt J≤(C*C')*q := by
    calc _ ≤ (C*Real.sqrt q)*(C'*Real.sqrt q) := s
         _ = (C*C')*(Real.sqrt q*Real.sqrt q) := by ring
         _ = _ := by rw [sq]
  have a := (mul_le_mul_of_nonneg_left peak' uz).trans (mul_le_mul_of_nonneg_right left dz)
  have b := (mul_le_mul_of_nonneg_right peak vz).trans (mul_le_mul_of_nonneg_left right cz)
  have cv : v≤C' := right.trans (mul_le_of_le_one_right dz q1)
  have d := (mul_le_mul_of_nonneg_left cv uz).trans (mul_le_mul_of_nonneg_right left dz)
  have tilt := (mul_le_mul_of_nonneg_left (mul_le_mul cap cap' aw' cz) hz).trans (mul_le_mul_of_nonneg_right small (mul_nonneg cz dz))
  have price : 0≤(C*C')*q := mul_nonneg (mul_nonneg cz dz) qz
  apply (div_le_iff₀ (by linarith only [half] : 0<1-η)).mpr
  nlinarith only [h₀,a,b,d,tilt,mul_le_mul_of_nonneg_right half price]

end PhysicalRectangleBudget
#print axioms PhysicalRectangleBudget.coordinates
#print axioms PhysicalRectangleBudget.oscillation
#print axioms PhysicalRectangleBudget.scheduled
#print axioms PhysicalRectangleBudget.normalized
