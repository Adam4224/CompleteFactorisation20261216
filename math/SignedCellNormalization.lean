module

public import ScheduledSignedWindow

@[expose] public section

/-! Astra 6.2. The same polynomial loss controls both phase errors,
the conditional absolute means and the two determinant energies
before the reflected Gaussian rectangles are summed. -/
noncomputable section
namespace SignedCellNormalization
open Real Finset SignedCellTransport PositiveRetainedRectangle ScheduledSignedWindow
open SignedPhysicalScore PhysicalArithmeticRectangle

def envelope (C V D : ℝ) := 2000*(1+C)*D^(24+V)

theorem budgets {k h K e N : ℕ} {w : Window k} {c : Cell w h K e} {u V ρ C : ℝ}
    (p : Estimates c N u V ρ) (Cz : 0≤C) (Vz : 0≤V) (ρz : 0≤ρ) (Hz : 0≤IntegerInputScales.H N)
    (B1 : 1≤IntegerInputScales.B N) (D1 : 1≤IntegerInputScales.D N) (u1 : 1≤u) (uD : u≤IntegerInputScales.D N) :
    let D := IntegerInputScales.D N;let B := IntegerInputScales.B N
    let q := D^(-8*B);let P := envelope C V D*correctedRef c.ask h c.x
    0≤P ∧ 0≤q ∧ q≤1 ∧ p.b.energy≤P^2*q ∧ 0≤p.b.error C ∧ p.b.error C≤P*q ∧
    p.b.peak≤P ∧ 0≤p.b.absolute C ∧ p.b.absolute C≤P := by
  intro D B q P
  let W := D^(24+V)
  let f := correctedRef c.ask h c.x
  have fz : 0≤f := by dsimp only [f];rw [←p.reference];exact p.b.cz
  have dp := zero_lt_one.trans_le D1
  have up := zero_lt_one.trans_le u1
  have W1 : 1≤W := one_le_rpow D1 (by linarith only [Vz] : 0≤24+V)
  have Wz := zero_le_one.trans W1
  have wsmall : u^(V+20)≤W := (rpow_le_rpow up.le uD (by linarith only [Vz] : 0≤V+20)).trans
    (Real.rpow_le_rpow_of_exponent_le D1 (by linarith only [Vz]))
  have K := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wsmall (by norm_num : (0:ℝ)≤240)) fz)
  have m : p.b.M≤240*W*f := p.cap.trans K
  have fq : f≤W*f := (one_mul f).symm.le.trans (mul_le_mul_of_nonneg_right W1 fz)
  have Wf := mul_nonneg Wz fz
  have Bz : 0≤B := zero_le_one.trans B1
  have q0 : 0≤q := Real.rpow_nonneg dp.le _
  have q1 : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos D1 (by linarith only [Bz])
  have rz : 8*B*log D≤IntegerPhaseDenominator.r N ρ := by
    change _≤2*ρ*IntegerInputScales.H N+13*B*log D
    nlinarith only [mul_nonneg ρz Hz,mul_nonneg Bz (log_nonneg D1)]
  have t : exp (-(IntegerPhaseDenominator.r N ρ))≤q := by
    change _≤D^(-8*B)
    rw [Real.rpow_def_of_pos dp];apply Real.exp_le_exp.mpr;nlinarith only [rz]
  have Pz : 0≤P := by dsimp [P,envelope];positivity
  have mu : 4*C*p.b.c+4*p.b.M+4*p.b.c≤(4*C+964)*(W*f) := by
    rw [p.reference]
    nlinarith only [m,fq,mul_le_mul_of_nonneg_left fq Cz]
  have e' := p.phase C Cz
  have e : p.b.error C≤((4*C+964)*(W*f))*q := e'.2.trans (mul_le_mul mu t (exp_pos _).le (by positivity))
  have cp := mul_nonneg Cz Wf
  have factor : (4*C+964)*(W*f)≤P := by change _≤2000*(1+C)*W*f;nlinarith only [Wf,cp]
  have full := mul_le_of_le_one_right (show 0≤(4*C+964)*(W*f) by positivity) q1
  have total : p.b.absolute C≤P := by
    change p.b.M+6*p.b.c+p.b.error C≤2000*(1+C)*W*f
    rw [p.reference]
    nlinarith only [m,fq,e.trans full,Wf,cp]
  have Wp : W*f≤P := by change _≤2000*(1+C)*W*f;nlinarith only [Wf,cp]
  have level : D^(45+2*V)≤W^2 := by
    rw [←rpow_natCast W 2]
    change _≤(D^(24+V))^(2:ℝ)
    rw [←rpow_mul dp.le];exact rpow_le_rpow_of_exponent_le D1 (by nlinarith only [Vz])
  have E := p.energy
  change p.b.energy≤f^2*D^(-8*B+(45+2*V)) at E
  rw [rpow_add dp] at E
  have mv := mul_le_mul_of_nonneg_left level (mul_nonneg (sq_nonneg f) q0)
  have pp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Wf Wp 2) q0
  refine ⟨Pz,q0,q1,?_,e'.1,e.trans (mul_le_mul_of_nonneg_right factor q0),?_,?_,total⟩
  · change p.b.energy≤P^2*q
    change p.b.energy≤f^2*(q*D^(45+2*V)) at E
    nlinarith only [E,mv,pp]
  · change p.b.M+2*p.b.c≤2000*(1+C)*W*f
    rw [p.reference];nlinarith only [m,fq,Wf,cp]
  · change 0≤p.b.M+6*p.b.c+p.b.error C
    linarith only [p.b.Mz,p.b.cz,e'.1]

end SignedCellNormalization
#print axioms SignedCellNormalization.budgets
