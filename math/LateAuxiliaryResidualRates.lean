module

public import LateAuxiliaryResidualSquare
public import LateAuxiliaryPhysicalCentreL2

@[expose] public section

/-! Astra 6.2. Pay the diagonal, thin angular pairs and separated pairs
on a single late auxiliary schedule, before exposing a conditional mark. -/
noncomputable section
namespace LateAuxiliaryResidualRates
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryProjectionReference LateAuxiliaryWeightedThin LateAuxiliaryPhysicalCentre
open LateAuxiliaryPhysicalCentreL2 LateAuxiliaryWeightedProjection
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (mesh workScale scaleTop timeTop)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7000000
set_option maxRecDepth 19000

theorem polynomial : ∀ᶠ N : ℕ in atTop,
    LateAuxiliaryResidualSites.diagCost N≤(D N)^(650000:ℝ) ∧
    LateAuxiliaryResidualSites.pairCost N≤(D N)^(650000:ℝ) := by
  filter_upwards [OriginalMainProxyRadial.sizePrice,Dtop.eventually_ge_atTop 32] with N size d32
  let x := D N
  let R := (N.size:ℝ)
  let P := x^(300000:ℝ)
  let u := LateAuxiliaryResidualSites.price N
  have x1 : 1≤x := (by norm_num : (1:ℝ)≤32).trans d32
  have xp := zero_lt_one.trans_le x1
  have one (t : ℝ) (t0 : 0≤t) : 1≤x^t := one_le_rpow x1 t0
  have sma {s t : ℝ} (h : s≤t) : x^s≤x^t := rpow_le_rpow_of_exponent_le x1 h
  have e (s t : ℝ) : x^s*x^t=x^(s+t) := (rpow_add xp s t).symm
  have e1 (t : ℝ) : x*x^t=x^(1+t) := by
    calc
      _ = x^(1:ℝ)*x^t := by rw [rpow_one]
      _ = _ := e 1 t
  have Rprice : R≤8*x^(3:ℝ) := by
    refine size.trans_eq ?_
    dsimp only [L,R]
    change exp (3*log (2*x))=_
    calc
      _ = (2*x)^(3:ℝ) := by
        rw [rpow_def_of_pos (mul_pos (by norm_num) xp),mul_comm 3]
      _ = _ := by
        rw [mul_rpow (by norm_num : (0:ℝ)≤2) xp.le]
        rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
        norm_num
  have p1 : 1≤P := one _ (by norm_num)
  have f : 2*R+3≤x^(4:ℝ) := by
    have a : 1≤x^(3:ℝ) := one _ (by norm_num)
    have k : 19*x^(3:ℝ)≤x*x^(3:ℝ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (19:ℝ)≤32).trans d32) (rpow_nonneg xp.le _)
    rw [e1] at k
    rw [show (1:ℝ)+3=4 by norm_num] at k
    linarith only [Rprice,a,k]
  have g : 5*P+1≤x^(300001:ℝ) := by
    have k : 6*P≤x*x^(300000:ℝ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (6:ℝ)≤32).trans d32) (rpow_nonneg xp.le _)
    rw [e1] at k
    rw [show (1:ℝ)+300000=300001 by norm_num] at k
    change 6*P≤_ at k
    linarith only [k,p1]
  have h := mul_le_mul f g (by dsimp only [P];positivity) (rpow_nonneg xp.le _)
  rw [e] at h
  rw [show (4:ℝ)+300001=300005 by norm_num] at h
  have u0 : 0≤u := by dsimp only [u,LateAuxiliaryResidualSites.price,P];positivity
  have b0 := one 300005 (by norm_num)
  have b1 : 2*x^(300005:ℝ)≤x*x^(300005:ℝ) :=
    mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ)≤32).trans d32) (rpow_nonneg xp.le _)
  rw [e1] at b1
  rw [show (1:ℝ)+300005=300006 by norm_num] at b1
  have bu : u≤x^(300006:ℝ) := by
    change (2*R+3)*(5*P+1)+1≤_
    linarith only [h,b0,b1]
  have capA : LateAuxiliaryResidualSites.diagCost N≤x^(300007:ℝ) := by
    change 4*u+1+x^(18000:ℝ)≤_
    have c := one 300006 (by norm_num)
    have a : x^(18000:ℝ)≤x^(300006:ℝ) := sma (by norm_num)
    have k : 6*x^(300006:ℝ)≤x*x^(300006:ℝ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (6:ℝ)≤32).trans d32) (rpow_nonneg xp.le _)
    rw [e1] at k
    rw [show (1:ℝ)+300006=300007 by norm_num] at k
    linarith only [bu,c,a,k]
  have capB : LateAuxiliaryResidualSites.pairCost N≤x^(600013:ℝ) := by
    change 8*(u^2+2)+1+(x^(18000:ℝ))^2≤_
    have u2 := pow_le_pow_left₀ u0 bu 2
    rw [pow_two (x^(300006:ℝ)),e] at u2
    rw [show (300006:ℝ)+300006=600012 by norm_num] at u2
    rw [pow_two (x^(18000:ℝ)),e]
    norm_num only [show (18000:ℝ)+18000=36000 by norm_num]
    have c := one 600012 (by norm_num)
    have a : x^(36000:ℝ)≤x^(600012:ℝ) := sma (by norm_num)
    have k : 26*x^(600012:ℝ)≤x*x^(600012:ℝ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (26:ℝ)≤32).trans d32) (rpow_nonneg xp.le _)
    rw [e1] at k
    rw [show (1:ℝ)+600012=600013 by norm_num] at k
    linarith only [u2,c,a,k]
  exact ⟨capA.trans (sma (by norm_num)),capB.trans (sma (by norm_num))⟩

theorem siteMoments (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      let M := fieldHeight j N
      let m := weightedReference q p o.ask
      avg q M (fun Q t=>siteSum q p Q t.1 t.2 o.ask)≤209*m ∧
      avg q M (fun Q t=>(siteSum q p Q t.1 t.2 o.ask)^2)≤208*m^2 := by
  let ht := AuxiliaryFieldGeometry.heightTop (du j) (scalePos late r).2.1
  filter_upwards [LateAuxiliaryPhysicalCentreL2.prospective rh grh late row ω ω0 1 zero_lt_one,
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0,
    ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall,
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_ge_atTop 1] with N square component M32 Mprice H0 W1
  intro q p inst pp pc cond req o M m
  have mp : 0<m := (exp_pos _).trans_le (component q p pp cond req o)
  have env : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (FifthOwnRationalPopulation.envLower rh M32 Mprice)
  have W0 : 0≤workScale N := mul_nonneg (zero_le_one.trans W1) H0.le
  have q1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos (LateAuxiliaryRows.reservePos j)).le) H0.le)
  have q2 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr W0) (by norm_num : (0:ℝ)≤16))
  have q3 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr W0) (by norm_num : (0:ℝ)≤4))
  have g := square q p pp pc cond req o
  have g' : avg q M (fun Q t=>gapSq q p Q t.1 t.2 o.ask)≤100 := by
    dsimp only [rationalError] at g
    linarith only [g,q1,q2,q3]
  have second (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (_ht : t∈labels q M Q) :
      (siteSum q p Q t.1 t.2 o.ask/m)^2≤8+2*gapSq q p Q t.1 t.2 o.ask := by
    let x := siteSum q p Q t.1 t.2 o.ask/m
    let b := bias M Q
    obtain ⟨b0,b2⟩ := biasCap M32 hQ
    have h : b^2≤(2:ℝ)^2 := pow_le_pow_left₀ b0 b2 2
    change x^2≤8+2*(x-b)^2
    nlinarith only [sq_nonneg ((x-b)-b),h]
  have sec := avgMono (q:=q) (M:=M) second
  rw [avgAdd,avgScale q M 2 (fun Q t=>gapSq q p Q t.1 t.2 o.ask)] at sec
  have sec' : avg q M (fun Q t=>(siteSum q p Q t.1 t.2 o.ask/m)^2)≤208 :=
    sec.trans ((add_le_add (avgConst (by norm_num : (0:ℝ)≤8) env)
      (mul_le_mul_of_nonneg_left g' (by norm_num : (0:ℝ)≤2))).trans_eq (by norm_num))
  have first := avgMono (q:=q) (M:=M) (f:=fun Q t=>siteSum q p Q t.1 t.2 o.ask/m)
    (g:=fun Q t=>1+(siteSum q p Q t.1 t.2 o.ask/m)^2) (fun Q _ t _=>by
      nlinarith only [sq_nonneg (siteSum q p Q t.1 t.2 o.ask/m-1/2)])
  rw [avgAdd] at first
  have first' : avg q M (fun Q t=>siteSum q p Q t.1 t.2 o.ask/m)≤209 :=
    first.trans ((add_le_add (avgConst zero_le_one env) sec').trans_eq (by norm_num))
  have id₁ : (fun Q (t : ℕ×ZMod q)=>siteSum q p Q t.1 t.2 o.ask/m)=
      fun Q t=>(1/m)*siteSum q p Q t.1 t.2 o.ask := by funext Q t;ring
  have id₂ : (fun Q (t : ℕ×ZMod q)=>(siteSum q p Q t.1 t.2 o.ask/m)^2)=
      fun Q t=>(1/m^2)*(siteSum q p Q t.1 t.2 o.ask)^2 := by funext Q t;ring
  rw [id₁,avgScale] at first'
  rw [id₂,avgScale] at sec'
  refine ⟨?_,?_⟩
  · rw [one_div,mul_comm] at first'
    exact (div_le_iff₀ mp).mp (by simpa only [div_eq_mul_inv] using first')
  · rw [one_div,mul_comm] at sec'
    exact (div_le_iff₀ (sq_pos_of_pos mp)).mp (by simpa only [div_eq_mul_inv] using sec')

theorem separated : ∀ᶠ N : ℕ in atTop,
    (3*24*208:ℝ)*LateAuxiliaryResidualSquare.separatedCost N≤(D N)^(-7*B N) := by
  have size₂ := InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop
  filter_upwards [size₂.eventually_ge_atTop 100,Dtop.eventually_ge_atTop 30000] with N big d
  have D1 := (by norm_num : (1:ℝ)≤30000).trans d
  have Dp := zero_lt_one.trans_le D1
  have B2 : 800002≤B N := by
    change 800002≤(10+(N.size.size:ℝ))^3
    have big' : (100:ℝ)≤N.size.size := Nat.cast_le.mpr big
    exact (by norm_num : (800002:ℝ)≤110^3).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [big']) 3)
  let x := (D N)^(-8*B N+800001)
  have x0 : 0≤x := rpow_nonneg Dp.le _
  have h : (D N)^(-8*B N)≤x := rpow_le_rpow_of_exponent_le D1 (by linarith)
  have u : LateAuxiliaryResidualSquare.separatedCost N≤2*x := by
    change x+(D N)^(-8*B N)≤2*x
    linarith only [h]
  calc
    _ ≤ (3*24*208:ℝ)*(2*x) := mul_le_mul_of_nonneg_left u (by norm_num)
    _ ≤ D N*x := by
      rw [show (3*24*208:ℝ)*(2*x)=29952*x by ring]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (29952:ℝ)≤30000).trans d) x0
    _ = (D N)^(-8*B N+800002) := by
      dsimp only [x]
      conv_lhs =>
        arg 1
        rw [←rpow_one (D N)]
      rw [←rpow_add Dp]
      congr 1
      ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le D1 (by linarith only [B2])

end LateAuxiliaryResidualRates
#print axioms LateAuxiliaryResidualRates.polynomial
#print axioms LateAuxiliaryResidualRates.siteMoments
#print axioms LateAuxiliaryResidualRates.separated
