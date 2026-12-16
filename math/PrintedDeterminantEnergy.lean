module

public import CorrectedBandScale
public import ScoreCutoffBudget

@[expose] public section

/-! Astra 6.2. The signed fixed-content energy at the printed power of D.
All cutoffs are integers and the left side is the actual finite-cell
law. Inputs express physical sizes, including a lower bound on the
reference density of a nonempty test. -/
noncomputable section
namespace PrintedDeterminantEnergy
open Filter Finset Real FixedContentBand PhysicalPointTest SignedPhysicalScore SignedCellTransport
open PositiveRetainedRectangle ScaleUnitSieve RoundedScoreCutoffs TiltedPrimeBand TiltedLimits
open scoped BigOperators Classical Topology

theorem normalize {E M c u D B A F : ℝ} (u1 : 1≤u) (uD : u≤D) (D0 : 8000000≤D)
    (az : 0≤A) (cz : 0≤c) (mz : 0≤M) (fs : F≤u^4)
    (cap : M≤240*u^(A+20)*c) (energy : E≤(128*F*(M+2*c)^2+16*c^2)*exp (-(8*B*log D))) :
    E≤c^2*D^(-8*B+(45+2*A)) := by
  have up := zero_lt_one.trans_le u1
  have dp := up.trans_le uD
  have cex : 0≤A+20 := by linarith only [az]
  have W1 := Real.one_le_rpow u1 cex
  have Mtop : M+2*c≤242*u^(A+20)*c := by
    have slow := mul_le_mul_of_nonneg_right W1 cz
    nlinarith only [cap,slow]
  have v := pow_le_pow_left₀ (by linarith only [mz,cz] : 0≤M+2*c) Mtop 2
  have prod := mul_le_mul fs v (sq_nonneg _) (pow_nonneg up.le _)
  have powEq : u^4*(u^(A+20))^2=u^(44+2*A) := by
    rw [←Real.rpow_natCast u 4,←Real.rpow_natCast _ 2,←Real.rpow_mul up.le,←Real.rpow_add up];congr 1;ring
  have lep := Real.one_le_rpow u1 (by linarith only [az] : 0≤44+2*A)
  have cs := mul_le_mul_of_nonneg_right lep (sq_nonneg c)
  have const : 128*F*(M+2*c)^2+16*c^2≤8000000*(u^(44+2*A)*c^2) := by
    have eq : u^4*(242*u^(A+20)*c)^2=242^2*u^(44+2*A)*c^2 := by rw [←powEq];ring
    rw [eq] at prod
    nlinarith only [prod,cs,sq_nonneg c,mul_nonneg (Real.rpow_nonneg up.le (44+2*A)) (sq_nonneg c)]
  have grow := Real.rpow_le_rpow up.le uD (by linarith only [az] : 0≤44+2*A)
  have bound := (mul_le_mul D0 (mul_le_mul_of_nonneg_right grow (sq_nonneg c))
    (mul_nonneg (Real.rpow_nonneg up.le _) (sq_nonneg c)) dp.le)
  have expEq : exp (-(8*B*log D))=D^(-8*B) := by rw [Real.rpow_def_of_pos dp];congr 1;ring
  apply energy.trans
  apply (mul_le_mul_of_nonneg_right (const.trans bound) (exp_pos _).le).trans_eq
  rw [expEq]
  calc D*(D^(44+2*A)*c^2)*D^(-8*B) = c^2*(D^(-8*B)*D^(44+2*A)*D^(1:ℝ)) := by rw [Real.rpow_one];ring
       _ = _ := by rw [←Real.rpow_add dp,←Real.rpow_add dp];congr 2;ring

theorem fromRH (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (A J V : ℝ) (az : 0≤A) (jz : 0≤J) (vz : 0≤V) :
    ∃v T : ℝ,∃P₀ : ℕ,∀ᶠ u : ℝ in atTop,∀(k h K e : ℕ) (w : Window k) (c : Cell w h K e)
    (ko ν z₀ : ℕ) (G γ D B ℒ H ρ : ℝ),
    let o := c.ask;let y : ℕ := 2^e;let x := c.x;let C := correctedRef o h x
    let a := 8*B*log D;let z := up a;let U := up (highLog ρ H a z)
    0<k → 0<h → 0<K → 64≤e → 8000000≤D → u≤D → 0≤a → a≤ℒ^5/4 →
    8≤ℒ → ℒ^16≤H → 0≤ρ → 2*ρ+20≤ℒ → 1+A*J*(L u)^5≤ℒ^6 → SmoothEuler.tiltConstant 1≤ℒ/4 →
    H*ℒ^8≤log ((w.len:ℝ)/h) → z≤y → 4*(w.len:ℝ)≤x → 2*(x:ℝ)*(y:ℝ)*(K:ℝ)/w.len≤G →
    AllAnglePointCount.ready o v P₀ h K x w.len G γ → u^10≤(z:ℝ) → log (2*(z:ℝ))≤(L u)^5 →
    (h.size:ℝ)≤u^4 → (K.size:ℝ)≤u^4 → ((2^e:ℕ).log2+2:ℕ)≤u^4 → G^γ≤u^V → AllAnglePointCount.factor o K≤2*u^8 →
    0<z₀ → z₀≤y → u^10≤(z₀:ℝ) → log z₀≤21*L u → (L u)^2≤(ko:ℝ) → (L u)^2≤(ν:ℝ) →
    (1+(z:ℝ))^(ko+1)*((h:ℝ)*U/w.len)≤1/u → tau z≤1/2 → UniformPattern.error z ko h U w.len (tau z) 1≤1/2 →
    (∀p∈parents o h,Scale T (tau z) e x w.len z ν U p ∧
      u≤ index e x p ∧ index e x p≤2*u ∧ 1/2≤beta e x p ∧ beta e x p≤1 ∧ 1-beta e x p≤A/u) →
    ℒ^16≤J*(L u)^16 → highLog ρ H a z+log 2≤J*u*(L u)^5 → exp (-(ρ*H))≤C →
    SignedEnergyOnCell.value o x w.len h K z U≤C^2*D^(-8*B+(45+2*V)) := by
  obtain ⟨v,T,P₀,actual⟩ := SignedEnergyOnCell.actual rh grh A J az jz
  refine ⟨v,T,P₀,?_⟩
  filter_upwards [actual,CorrectedBandScale.reference A az,TiltedPhysicalBand.parameters] with u energy compare par
  intro k h K e w c ko ν z₀ G γ D B ℒ H ρ o y x C a z U kp hp Kp wide D0 uD aa aL ℒ8 Hz ρz ρL Lc tiltC width zy fit budget ready zl zh bits kb yb tilt factor zpos zfit zlow zhigh order order' edge half den params v0 U0 density
  have u1 : 1≤u := by linarith only [par.1]
  have Gz := (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg y)) (Nat.cast_nonneg K)) (Nat.cast_nonneg w.len)).trans budget
  let P := 1+A*J*(L u)^5
  have pg : 0≤P := by dsimp only [P];have := par.2.1;positivity
  have long : 0<w.len := (Nat.mul_pos (by decide : (0:ℕ)<2) w.pp).trans_le w.wide
  obtain ⟨zp,vp,Up,recip,mesh,cuts⟩ := ScoreCutoffBudget.prices hp long ℒ8 aa aL Hz ρz ρL pg Lc tiltC width
  have z1 : (1:ℝ)≤z := by exact_mod_cast zp
  have lg : 0<log (2*(z:ℝ)) := log_pos (by linarith only [z1])
  have sc : tau z*log (2*(z:ℝ))≤1 := (one_div_mul_cancel lg.ne').le
  have ℒ1 : 1≤ℒ := by linarith only [ℒ8]
  have l16 := le_self_pow₀ ℒ1 (by decide : 16≠0)
  have two : log 2≤ℒ^16 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),ℒ8,l16]
  have zz : 0≤highLog ρ H a z := mul_nonneg (mul_nonneg (by linarith only [ρz])
    (by linarith only [Hz,aa,pow_nonneg (zero_le_one.trans ℒ1) 16])) lg.le
  have C0 := (exp_pos (-(ρ*H))).le.trans density
  have ar := energy k h K e w c z U (down (ℒ^16)) ko ν G γ a (ρ*H) kp hp Kp wide zp zy vp Up fit budget ready zl zh bits order order' edge
    (one_div_pos.mpr lg) half sc den params ((floorLog two).2.2.trans v0) ((ceilLog zz).2.2.trans U0) density recip mesh cuts
  have co := compare e x h z₀ o hp zpos zfit zlow zhigh bits
    (fun p pj => ⟨(params p pj).2.2.2.1,(params p pj).2.2.2.2⟩)
  have cap := CorrectedBandScale.cap o h K x G γ u V u1 Gz bits kb yb tilt factor co
  have mz : 0≤AllAnglePointCount.cap o h K x G γ := by
    have f : 0≤AllAnglePointCount.factor o K := by
      cases o with
      | ordinary => exact zero_le_one
      | band P ω w ab pos wt => dsimp only [AllAnglePointCount.factor,CompleteBandMoment.multiplier];positivity
    have rc := refNonneg o x h
    unfold AllAnglePointCount.cap ScalarPopulations.loss PhysicalContentSource.inflation;positivity
  have pc : (K.primeFactors.card:ℝ)≤u^4 :=
    (Nat.cast_le.mpr (TotientLoss.primeCount K Kp).le).trans kb
  exact normalize u1 uD D0 vz C0 mz pc cap ar

end PrintedDeterminantEnergy
#print axioms PrintedDeterminantEnergy.fromRH
