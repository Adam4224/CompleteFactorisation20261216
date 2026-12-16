module

public import IntegerPhaseDenominator
public import SignedPhaseNumeric

@[expose] public section

/-! Astra 6.2. Every arithmetic phase of an actual signed cell at the
global integer-input scales. No concentration, smoothness estimate,
determinant moment or probabilistic transfer is a premise. -/
noncomputable section
namespace ScheduledSignedWindow
open Filter Finset Real PhysicalPointTest FixedContentBand SignedPhysicalScore PositiveRetainedRectangle
open SignedCellTransport PhysicalArithmeticRectangle RoundedScoreCutoffs ScaleUnitSieve
open scoped BigOperators Classical Topology

structure Parameters {k h K e : ℕ} {w : Window k} (c : Cell w h K e)
    (N : ℕ) (u Y A J V ρ v T : ℝ) (P₀ : ℕ) where
  G : ℝ
  γ : ℝ
  z₀ : ℕ
  size : 64≤e
  upperIndex : u≤IntegerInputScales.D N
  logs : TiltedPrimeBand.L u≤IntegerInputScales.L N
  logCutoff : 16*IntegerInputScales.H N≤Y*IntegerInputScales.L N
  mesh : Y*(IntegerInputScales.L N)^24+IntegerInputScales.H N*(IntegerInputScales.L N)^8≤log ((w.len:ℝ)/w.period)
  score : 1+A*J*(TiltedPrimeBand.L u)^5≤(IntegerInputScales.L N)^6
  inside : IntegerPhaseDenominator.z N≤2^e
  fits : 4*(w.len:ℝ)≤c.x
  budget : 2*(c.x:ℝ)*((2^e:ℕ):ℝ)*(K:ℝ)/w.len≤G
  scalar : AllAnglePointCount.ready c.ask v P₀ h K c.x w.len G γ
  zSmall : u^10≤(IntegerPhaseDenominator.z N:ℝ)
  zLarge : log (2*(IntegerPhaseDenominator.z N:ℝ))≤(TiltedPrimeBand.L u)^5
  hbits : (h.size:ℝ)≤u^4
  Kbits : (K.size:ℝ)≤u^4
  ybits : (((2^e:ℕ).log2+2:ℕ):ℝ)≤u^4
  tilt : G^γ≤u^V
  band : AllAnglePointCount.factor c.ask K≤2*u^8
  cutoff : 0<z₀ ∧ z₀≤2^e ∧ u^10≤(z₀:ℝ) ∧ log z₀≤21*TiltedPrimeBand.L u
  parents : ∀p∈SignedPhysicalScore.parents c.ask h,
    Scale T (tau (IntegerPhaseDenominator.z N)) e c.x w.len (IntegerPhaseDenominator.z N)
      (IntegerPhaseDenominator.ν N) (IntegerPhaseDenominator.U N ρ) p ∧
    u≤ index e c.x p ∧ index e c.x p≤2*u ∧ 1/2≤beta e c.x p ∧ beta e c.x p≤1 ∧ 1-beta e c.x p≤A/u
  smallRange : (IntegerInputScales.L N)^16≤J*(TiltedPrimeBand.L u)^16
  largeRange : highLog ρ (IntegerInputScales.H N) (IntegerPhaseDenominator.a N) (IntegerPhaseDenominator.z N)+log 2≤J*u*(TiltedPrimeBand.L u)^5
  density : exp (-(ρ*IntegerInputScales.H N))≤correctedRef c.ask h c.x
  spectral : ρ*IntegerInputScales.H N+IntegerPhaseDenominator.r N ρ≤c.debt

theorem lowerReady {e : ℕ} (o : Request e) (h K x len : ℕ) (G γ v' v : ℝ) (p' p : ℕ) (vl : v'≤v) (pl : p'≤p)
    (given : AllAnglePointCount.ready o v p h K x len G γ) : AllAnglePointCount.ready o v' p' h K x len G γ := by
  have lower (j) (h : AllAnglePointCount.Parameters v G γ e x j) : AllAnglePointCount.Parameters v' G γ e x j :=
    ⟨vl.trans h.large,h.lower,h.upper,h.shift,h.tilt⟩
  cases o with
  | ordinary => exact lower 1 given
  | band P ω w above op weights => exact ⟨pl.trans given.1,given.2.1,given.2.2.1,fun j hj => lower j (given.2.2.2 j hj)⟩

def actualResidual {k h K e : ℕ} {w : Window k} (c : Cell w h K e) (N : ℕ) (ρ : ℝ) :=
  PhysicalPhaseBudget.residual (test c.ask) c.x w.len h (IntegerPhaseDenominator.z N)
    (IntegerPhaseDenominator.U N ρ) (correctedRef c.ask h c.x)

structure Estimates {k h K e : ℕ} {w : Window k} (c : Cell w h K e) (N : ℕ) (u V ρ : ℝ) where
  b : Bounds w h K (2^e)
  residual : b.residual=actualResidual c N ρ
  energy : b.energy≤(correctedRef c.ask h c.x)^2*(IntegerInputScales.D N)^(-8*IntegerInputScales.B N+(45+2*V))
  epsPos : 0≤b.eps
  epsSmall : b.eps<1
  cap : b.M≤240*u^(V+20)*correctedRef c.ask h c.x
  reference : b.c=correctedRef c.ask h c.x
  phase : ∀C : ℝ,0≤C → 0≤b.error C ∧ b.error C≤(4*C*b.c+4*b.M+4*b.c)*exp (-(IntegerPhaseDenominator.r N ρ))

theorem fromRH (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (A J V ρ : ℝ)
    (az : 0≤A) (jz : 0≤J) (vz : 0≤V) (ρz : 0≤ρ) :
    ∃v T : ℝ,∃P₀ : ℕ,∃u₀ : ℝ,∀ᶠ N : ℕ in atTop,∀(u Y : ℝ) (k h K e : ℕ)
      (w : Window k) (c : Cell w h K e),u₀≤u → 0<k → 0<h → 0<K →
      Parameters c N u Y A J V ρ v T P₀ → Nonempty (Estimates c N u V ρ) := by
  obtain ⟨v₁,T,P₁,signed⟩ := PrintedDeterminantEnergy.fromRH rh grh A J V az jz vz
  obtain ⟨v₂,P₂,all⟩ := AllAnglePointCount.bounded rh grh
  obtain ⟨ut,good⟩ := eventually_atTop.mp (signed.and (CorrectedBandScale.reference A az))
  refine ⟨max v₁ v₂,T,max P₁ P₂,max ut 8,?_⟩
  filter_upwards [IntegerInputScales.schedule ρ,IntegerPhaseDenominator.actual ρ ρz] with N sc den
  intro u Y k h K e w c uo kp hp Kp p
  let H := IntegerInputScales.H N;let D := IntegerInputScales.D N;let B := IntegerInputScales.B N;let L := IntegerInputScales.L N
  let a := IntegerPhaseDenominator.a N;let z := IntegerPhaseDenominator.z N;let U := IntegerPhaseDenominator.U N ρ
  let ko := IntegerPhaseDenominator.ko N Y;let ν := IntegerPhaseDenominator.ν N;let r := IntegerPhaseDenominator.r N ρ
  let M := AllAnglePointCount.cap c.ask h K c.x p.G p.γ;let C := correctedRef c.ask h c.x
  obtain ⟨Dg,Lg,_la,_lam,B1,_B4,Hhi,ah,ρL,tiltC⟩ := sc
  have u8 := (le_max_right ut 8).trans uo
  have u1 : 1≤u := by linarith only [u8]
  have d1 : 1≤D := by linarith only [Dg]
  have lz : 0≤L := by linarith only [Lg]
  have Hz : 0≤H := (pow_nonneg lz 16).trans Hhi
  have aa : 0≤a := mul_nonneg (by linarith only [B1]) (log_nonneg d1)
  have r0 : 0≤r := add_nonneg (mul_nonneg (by linarith only [ρz]) Hz) (mul_nonneg (by linarith only [B1]) (log_nonneg d1))
  have t1 := exp_le_one_iff.mpr (neg_nonpos.mpr r0)
  have ml : h≤w.period := c.step ▸ (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left h (show 1≤k from kp))
  have lp := (Nat.mul_pos (by decide : 0<2) w.pp).trans_le w.wide
  obtain ⟨_zp,_Up,tp,half,scale,order,numOrder,edge,lowDen,e0,eh,mesh⟩ :=
    den Y u h w.period w.len hp ml lp u8 p.upperIndex p.logs p.logCutoff p.mesh
  have hnum : 0≤Y := by
    apply nonneg_of_mul_nonneg_left (show 0≤Y*L from (by linarith only [p.logCutoff,Hz])) (by linarith only [Lg])
  have fl := div_le_div_of_nonneg_left (Nat.cast_nonneg w.len : (0:ℝ)≤w.len) (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr ml)
  have hmesh : H*L^8≤log ((w.len:ℝ)/h) := by
    have mt := p.mesh.trans (log_le_log (div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr w.pp)) fl)
    linarith only [mt,mul_nonneg hnum (pow_nonneg lz 24)]
  obtain ⟨energy,compare⟩ := good u ((le_max_left ut 8).trans uo)
  have r₁ := lowerReady c.ask h K c.x w.len p.G p.γ _ _ _ _ (le_max_left _ _) (le_max_left _ _) p.scalar
  have r₂ := lowerReady c.ask h K c.x w.len p.G p.γ _ _ _ _ (le_max_right _ _) (le_max_right _ _) p.scalar
  have E := energy k h K e w c ko ν p.z₀ p.G p.γ D B L H ρ kp hp Kp p.size Dg p.upperIndex aa ah
    (by linarith only [Lg]) Hhi ρz ρL p.score tiltC hmesh p.inside p.fits p.budget r₁ p.zSmall p.zLarge
    p.hbits p.Kbits p.ybits p.tilt p.band p.cutoff.1 p.cutoff.2.1 p.cutoff.2.2.1 p.cutoff.2.2.2 order numOrder edge half lowDen
    p.parents p.smallRange p.largeRange p.density
  have rd := compare e c.x h p.z₀ c.ask hp p.cutoff.1 p.cutoff.2.1 p.cutoff.2.2.1 p.cutoff.2.2.2 p.hbits
    (fun i hi => ⟨(p.parents i hi).2.2.2.1,(p.parents i hi).2.2.2.2⟩)
  have Gz : 0≤p.G := (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg (2^e))) (Nat.cast_nonneg K)) (Nat.cast_nonneg w.len)).trans p.budget
  have cap := CorrectedBandScale.cap c.ask h K c.x p.G p.γ u V u1 Gz p.hbits p.Kbits p.ybits p.tilt p.band rd
  have divK : K∣k := ⟨c.b,c.split⟩
  have wide := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h (Nat.le_of_dvd kp divK))).trans (c.step ▸ w.wide)
  have full := all e c.x w.len h K c.x c.ask p.G p.γ p.size hp Kp c.cop wide c.positive p.fits p.budget r₂
  have mz : 0≤M := (PhysicalPhaseBudget.positive (CellPeriods.fibre c.x w.len h K 0) _ (fun j => ((test c.ask).unit j).1)).trans (full 0)
  have cz : 0≤C := (exp_pos (-(ρ*H))).le.trans p.density
  let b : Bounds w h K (2^e) := ⟨c.x,c.start,c.step,c.b,c.split,c.cop,c.supported,c.unit,z,U,ko,test c.ask,C,M,cz,mz,tau z,1,tp,half,scale,full⟩
  have bt : b.eps≤exp (-r)/2 := eh
  have e1 : b.eps<1 := by linarith only [bt,t1]
  have debt : exp (-c.debt)≤C*exp (-r) := by
    have de := exp_le_exp.mpr (neg_le_neg p.spectral)
    rw [neg_add,exp_add] at de
    exact de.trans (mul_le_mul_of_nonneg_right p.density (exp_pos _).le)
  refine ⟨⟨b,rfl,E,e0,e1,cap,rfl,fun C' cc => ?_⟩⟩
  exact SignedPhaseNumeric.errorPrice c cc mz cz (exp_pos _).le t1 e0 bt mesh debt

end ScheduledSignedWindow
#print axioms ScheduledSignedWindow.fromRH
