module

public import PhysicalRectangleBudget

@[expose] public section

/-! Astra 6.2. Explicit exponential prices for the two different tails in
the signed determinant energy. Only the larger cutoff pays the inverse density. -/
noncomputable section
namespace PhysicalDeterminantPrices
open Real Finset PhysicalScoreEnergy PhysicalArithmeticRectangle SignedCellTransport
open scoped BigOperators

theorem tail {s z h len : ℕ} {τ L b : ℝ} (sp : 0<s) (tp : 0<τ)
    (head : b+Real.log 4+SmoothEuler.tiltConstant L*Real.log (1+1/τ)≤τ*Real.log s)
    (edge : (s:ℝ)*z*((h:ℝ)/len)≤Real.exp (-b)/4) :
    DeterminantTransfer.tail s z h len τ L≤Real.exp (-b) := by
  have realS : 0<(s:ℝ) := Nat.cast_pos.mpr sp
  have pos : 0<1+1/τ := by positivity
  have cap : (s:ℝ)^(-τ)*(1+1/τ)^(SmoothEuler.tiltConstant L)≤Real.exp (-b)/4 := by
    rw [Real.rpow_def_of_pos realS,Real.rpow_def_of_pos pos,←Real.exp_add]
    conv_rhs => rw [show (4:ℝ)=Real.exp (Real.log 4) from (Real.exp_log (by norm_num)).symm,←Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith only [head])
  change 2*((s:ℝ)^(-τ)*(1+1/τ)^(SmoothEuler.tiltConstant L)+(s:ℝ)*z*((h:ℝ)/len))≤_
  linarith only [cap,edge]

theorem energy {E M c R G κ a f zeta mesh tail₁ tail₂ : ℝ}
    (rz : 0≤R) (fz : 0≤f)
    (cap : R≤Real.exp G) (density : Real.exp (-κ)≤c)
    (recip : zeta≤Real.exp (-a)) (width : mesh≤Real.exp (-a))
    (t₁ : tail₁≤Real.exp (-(a+2*G))) (t₂ : tail₂≤Real.exp (-(a+2*κ)))
    (bound : E≤32*(M+2*c)^2*(2*f*(zeta+mesh))+8*(R*c)^2*tail₁+8*tail₂) :
    E≤(128*f*(M+2*c)^2+16*c^2)*Real.exp (-a) := by
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add recip width) (mul_nonneg (by norm_num : (0:ℝ)≤2) fz)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0:ℝ)≤32) (sq_nonneg (M+2*c)))
  have rr := mul_self_le_mul_self rz cap
  have cc := mul_self_le_mul_self (Real.exp_pos (-κ)).le density
  rw [←Real.exp_add] at rr cc
  have xx := mul_le_mul_of_nonneg_right rr (Real.exp_pos (-(a+2*G))).le
  have yy := mul_le_mul_of_nonneg_left cc (Real.exp_pos (-a)).le
  rw [←Real.exp_add,show G+G+ -(a+2*G)= -a by ring] at xx
  rw [←Real.exp_add,show -a+(-κ+ -κ)= -(a+2*κ) by ring] at yy
  have f₁ := mul_le_mul_of_nonneg_left t₁ (sq_nonneg (R*c))
  have f₂ := mul_le_mul_of_nonneg_right xx (sq_nonneg c)
  have f₃ := t₂.trans yy
  nlinarith only [bound,h₂,f₁,f₂,f₃]

/-- Inputs are the finite scalar sieve bounds and the two cutoff inequalities at
the indicated radii. The output is the actual energy used by the two-point law. -/
theorem physical {k h K y : ℕ} {w : Window k} (b : Bounds w h K y)
    {ι : Type*} (J : Finset ι) (weight ρ β χ : ι→ℝ) (v : ℕ) {R G κ a : ℝ}
    (kp : 0<k) (Kp : 0<K) (hp : 0<h) (zp : 0<b.z) (up : 0<b.U) (vp : 0<v) (rz : 0≤R)
    (positive : ∀i∈J,0≤weight i ∧ 0≤ρ i ∧ 0<β i ∧ β i≤1 ∧ 0≤χ i)
    (ref : b.c=∑i∈J,weight i*SaddleFormula.corrected (ρ i) (β i) h y)
    (small : ∀i∈J,(1+χ i)*(v:ℝ)^(1-β i)≤2)
    (large : ∀i∈J,(1+χ i)*(b.U:ℝ)^(1-β i)≤R) (cap : R≤Real.exp G) (density : Real.exp (-κ)≤b.c)
    (recip : 1/(b.z:ℝ)≤Real.exp (-a)) (width : (h:ℝ)/w.len≤Real.exp (-a))
    (cuts : ∀(s : ℕ) (r : ℝ), (s=v ∧ r=a+2*G) ∨ (s=b.U ∧ r=a+2*κ) →
      r+Real.log 4+SmoothEuler.tiltConstant b.L*Real.log (1+1/b.τ)≤b.τ*Real.log s ∧
      (s:ℝ)*b.z*((h:ℝ)/w.len)≤Real.exp (-r)/4) :
    let Q := DeterminantExceptions.modulus b.z h
    let D s := ContentProjection.mean (ContentProjection.cell b.x w.len h) (fun n => n.gcd Q) b.o.read s
    (∀s,s∣Q → s≤b.U →
      let V i := SaddleFormula.shape (ρ i) (β i) h y Q s
      |D s-∑i∈J,weight i*V i|≤∑i∈J,χ i*(weight i*V i)) →
    b.energy≤(128*(K.primeFactors.card:ℝ)*(b.M+2*b.c)^2+16*b.c^2)*Real.exp (-a) := by
  intro Q D source
  have sv := cuts v (a+2*G) (Or.inl ⟨rfl,rfl⟩)
  have su := cuts b.U (a+2*κ) (Or.inr ⟨rfl,rfl⟩)
  exact energy rz (Nat.cast_nonneg _) cap density recip width (tail vp b.tp sv.1 sv.2)
    (tail up b.tp su.1 su.2) (fromSieve b J weight ρ β χ v kp Kp hp zp up vp rz positive ref small large source)

end PhysicalDeterminantPrices
#print axioms PhysicalDeterminantPrices.tail
#print axioms PhysicalDeterminantPrices.physical
