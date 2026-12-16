module

public import ScaleUnitSieve

@[expose] public section

/-! Astra 6.2. The finite Bonferroni error tends to zero uniformly in the
modulus after division, for the growing sieve order used by the algorithm. -/
noncomputable section
namespace UnitSieveDecay
open Finset Filter Real SmoothRatios TiltedPrimeBand TiltedLimits ScaleUnitSieve
open scoped BigOperators Classical Topology

theorem remainder : ∀ᶠ u : ℝ in atTop,∀ (b : ℕ) (G : ℝ),
    (L u)^2≤(b:ℝ) → 1≤G → G≤u^(1/8:ℝ) →
    (log G)^b/(b.factorial:ℝ)≤u^(-(1/2):ℝ) := by
  filter_upwards [eventually_ge_atTop (exp (exp 2+2)),eventually_ge_atTop (8:ℝ)] with u gr u8
  intro b G order g1 gz
  have up : 0<u := by linarith only [u8]
  have lg := log_le_log (exp_pos _) gr
  rw [log_exp] at lg
  have pos2 := exp_pos (2:ℝ)
  have lu : log u≤L u := by
    rw [L,log_mul (by norm_num) up.ne'];linarith only [log_nonneg (by norm_num : (1:ℝ)≤8)]
  have l1 : 1≤L u := by linarith only [lg,lu,pos2]
  have less := (log_le_log (zero_lt_one.trans_le g1) gz)
  rw [log_rpow up] at less
  have small : exp 1*log G≤(b:ℝ)*exp (-(1:ℝ)) := by
    rw [exp_neg,←div_eq_mul_inv]
    apply (le_div_iff₀ (exp_pos (1:ℝ))).mpr
    have id : exp 1*log G*exp 1=exp 2*log G := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add];ring
    rw [id]
    have one := mul_le_mul_of_nonneg_left (show log G≤L u by linarith only [less,lu,lg,pos2]) pos2.le
    have two := mul_le_mul_of_nonneg_right (show exp 2≤L u by linarith only [lg,lu]) (zero_le_one.trans l1)
    nlinarith only [one,two,order]
  have bp : 0<b := Nat.cast_pos.mp ((sq_pos_of_pos (zero_lt_one.trans_le l1)).trans_le order)
  have bound := PhysicalSieveRates.exponential b bp (log_nonneg g1) small
  apply bound.trans
  rw [Real.rpow_def_of_pos up]
  apply exp_le_exp.mpr
  have bl := (le_self_pow₀ l1 (by decide : 2≠0)).trans order
  linarith only [bl,lu,lg,pos2]

theorem budget {G P Q eps tail fact : ℝ}
    (g1 : 1≤G) (gm : G≤P) (qz : 0≤Q) (qs : Q≤1) (ez : 0≤eps)
    (es : eps≤Q) (ts : tail≤Q) (fs : fact≤Q) :
    G*(2*fact+eps*G+(2+eps)*tail)≤6*P^2*Q := by
  have gz := zero_le_one.trans g1
  have p1 := g1.trans gm
  have e := mul_le_mul es gm gz qz
  have t1 := mul_le_mul_of_nonneg_left ts (show 0≤2+eps by linarith only [ez])
  have t2 := mul_le_mul_of_nonneg_right (show 2+eps≤3 by linarith only [es,qs]) qz
  have sum : 2*fact+eps*G+(2+eps)*tail≤5*Q+Q*P := by linarith only [e,t1,t2,fs]
  have s2 := mul_le_mul_of_nonneg_left sum gz
  have s3 := mul_le_mul_of_nonneg_right gm (show 0≤5*Q+Q*P by positivity)
  have sq := mul_le_mul_of_nonneg_right (le_self_pow₀ p1 (by decide : 2≠0)) qz
  nlinarith only [s2,s3,sq]

theorem uniform : ∀ᶠ u : ℝ in atTop,∀(h z b : ℕ) (β : ℝ),
    u^10≤(z:ℝ) → (z:ℝ)≤u^20 → (h.size:ℝ)≤u^4 → (L u)^2≤(b:ℝ) → 1/2≤β →
    ShortFormula.error h z b β (PhysicalSmoothWindow.precision u) (tau z) 1≤1 := by
  filter_upwards [ScaleUnitSieve.global,remainder,polylog PhysicalSmoothWindow.constant 12
    (by norm_num : (0:ℝ)<1/2),powers 6 (-(1/4)) 0 (by norm_num),
    eventually_ge_atTop (8:ℝ)] with u g rem eps six u8
  intro h z b β zl zh bits order half
  have u1 : 1≤u := by linarith only [u8]
  have up := zero_lt_one.trans_le u1
  let Q := u^(-(1/2):ℝ)
  let G := SaddleProducts.global h z (tau z) 1
  obtain ⟨g1,gm⟩ := g h z zl zh bits
  have ts := (tail u1 zl bits (show -β≤ -(1/2:ℝ) by linarith only [half])).trans
        (Real.rpow_le_rpow_of_exponent_le u1 (by norm_num : (-1:ℝ)≤ -(1/2:ℝ)))
  have es : PhysicalSmoothWindow.precision u≤Q := by
    apply (div_le_iff₀ up).mpr
    change _ ≤ u^(-(1/2):ℝ)*u
    rw [show u^(-(1/2):ℝ)*u=u^(1/2:ℝ) by
      calc u^(-(1/2):ℝ)*u=u^(-(1/2):ℝ)*u^(1:ℝ) := by rw [Real.rpow_one]
           _=_ := by rw [←Real.rpow_add up];norm_num]
    exact eps
  have ez := PhysicalSmoothProjection.nonnegPrecision up
  have fs := rem b G order g1 gm
  change G*(2*(log G)^b/(b.factorial:ℝ)+PhysicalSmoothWindow.precision u*G+
      (2+PhysicalSmoothWindow.precision u)*(h.size:ℝ)*(z:ℝ)^(-β))≤1
  rw [mul_assoc (2+PhysicalSmoothWindow.precision u) (h.size:ℝ) ((z:ℝ)^(-β))]
  rw [show 2*(log G)^b/(b.factorial:ℝ)=2*((log G)^b/(b.factorial:ℝ)) by ring]
  apply (budget g1 gm (Real.rpow_nonneg up.le _) (Real.rpow_le_one_of_one_le_of_nonpos u1 (by norm_num : -(1/2:ℝ)≤0)) ez es ts fs).trans
  change 6*(u^(1/8:ℝ))^2*u^(-(1/2):ℝ)≤1
  have eq : (u^(1/8:ℝ))^2*u^(-(1/2):ℝ)=u^(-(1/4):ℝ) := by
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul up.le,←Real.rpow_add up];norm_num
  rw [mul_assoc,eq]
  simpa only [Real.rpow_zero] using six

end UnitSieveDecay
#print axioms UnitSieveDecay.uniform
