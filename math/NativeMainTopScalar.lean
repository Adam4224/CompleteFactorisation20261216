module

public import FifthChildProxy
public import Batteries.Tactic.OpenPrivate
public import FifthOwnProxyLaw
import all FifthOwnProxyLaw

@[expose] public section

/-! Astra 6.2. The shortened scalar exception estimate on the top window at
the actual marked modulus. The same scalar progression is divided by q. -/
noncomputable section
namespace NativeMainTopScalar
open Filter Real Finset ShortDescent FifthWindowCase FifthRetainedPair
open IntegerInputScales PhysicalGeometricCells ShortScoreDenominator GaussianFibres GaussianSlice
open FifthOwnProxyLaw (threshold exceptional)
open private scales compareCut from FifthOwnProxyLaw
open scoped BigOperators Topology Classical
set_option maxRecDepth 15000
set_option maxHeartbeats 5600000
theorem scalarPrice (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b : ℕ) (t T : ℝ),0<q → q≤childY N → 0<h → (parentV N:ℝ)/2≤b → b≤parentV N →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N → 0<T →
    let X := ShortScorePhysicalWidth.outer N q h b t
    X=FifthRadialDensity.outerWidth N T →
    let τ := ScaleUnitSieve.tau (z N)
    0<U N 2048 ∧ 0<τ ∧ τ<1 ∧ thetaError (T/h)≤1/2 ∧
    X/(childY N:ℝ)^C≤threshold N X ∧
    4*((U N 2048:ℝ)^(-τ)*SmoothEuler.euler (z N) (-1+τ)+2*((U N 2048:ℝ)*z N)*((h:ℝ)/T))+
      2*((h:ℝ)/T+2*threshold N X/T)+8*tail (N.size:ℝ)≤exp (-(75*R N)) := by
  filter_upwards [scales C Cp,geometry,
    ShortScorePhysicalWidth.fittedCells C 1 Cp.le zero_lt_one,
    FifthScoreTail.prices 2048 1 (by norm_num) zero_lt_one,
    FifthScoreTail.actual 2048 1 (by norm_num) zero_lt_one,
    ShortScoreDenominator.prices 2048 1 (by norm_num) zero_lt_one] with N costs geo fits prices raw laws
  intro q h b t T qp qY hp strip box t0 t1 height Tp X scaleId τ
  obtain ⟨jl,r20,_rj,bits,rmesh,radial,tailBound⟩ := costs
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have jp : (0:ℝ)<N.size := by linarith only [jl]
  have Xp : 0<X := by rw [scaleId]; exact mul_pos (mul_pos (by norm_num) (pow_pos jp _)) Tp
  have yp : 1≤(childY N:ℝ) := by exact_mod_cast (show 1≤childY N by unfold childY;exact Nat.one_le_pow _ _ (by decide))
  have Vp : 1≤parentV N := by unfold parentV;exact Nat.one_le_pow _ _ (by decide)
  have det : q*1≤2*childY N*(parentV N)^2 := by
    rw [mul_one]
    exact qY.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ))).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (zero_lt_one.trans_le Vp))))
  let η := exp (-(ShortDescent.meshCost N))
  let len := ShortScorePhysicalWidth.integerLength X η
  have posη : 0<η := exp_pos _
  have top : X/(2*(childY N:ℝ)^C)≤X :=
    div_le_self Xp.le (by linarith only [one_le_rpow yp Cp.le])
  obtain ⟨_,lp,_,_,_,ru,_,_,wb⟩ := fits q h b 1 t X η qp hp (by decide) strip box det
    t0 t1 (ShortScorePhysicalWidth.fieldStrip N h height) top le_rfl (show η/3≤η by linarith only [posη]) le_rfl
  have x0 : (0:ℝ)<⌊X⌋₊ := by exact_mod_cast (fits q h b 1 t X η qp hp (by decide) strip box det
    t0 t1 (ShortScorePhysicalWidth.fieldStrip N h height) top le_rfl (show η/3≤η by linarith only [posη]) le_rfl).1
  have sub : (len:ℝ)≤T := by
    have lenU := (div_le_iff₀ x0).mp ru
    have FF := mul_le_mul_of_nonneg_left (Nat.floor_le Xp.le) (show 0≤2*η by linarith only [posη])
    have rE : η≤1/exp (R N) := by simpa only [one_div,←exp_neg] using exp_le_exp.mpr (neg_le_neg rmesh)
    have bitCap := (le_div_iff₀ (exp_pos (R N))).mp rE
    have prod := mul_le_mul_of_nonneg_left bits posη.le
    change X=8*(N.size:ℝ)^11*T at scaleId
    change (len:ℝ)≤2*η*(⌊X⌋₊:ℝ) at lenU
    have insert : 2*η*(⌊X⌋₊:ℝ)≤2*η*X := FF
    have price : 16*η*(N.size:ℝ)^11≤1 := by nlinarith only [prod,bitCap,mul_nonneg posη.le (pow_nonneg jp.le 11)]
    have follow := lenU.trans insert
    rw [scaleId] at follow
    nlinarith only [follow,mul_le_mul_of_nonneg_right price Tp.le]
  obtain ⟨_zp,Up,τp,_zr,plain,_,_⟩ := prices h len hp lp wb
  have shape := laws h len hp lp wb
  have all := (raw h len hp lp wb).2.2
  let e := exp (-(80*R N))
  have en := (exp_pos (-(80*R N))).le
  have lrp := (Nat.cast_pos.mpr lp : (0:ℝ)<len)
  have flat := (div_le_div_of_nonneg_left hr.le lrp sub).trans plain
  have tiny : e≤1/2 := by
    dsimp [e];rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [Real.add_one_le_exp (80*R N),r20]
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have cost := exp_le_exp.mpr (show -(2*2048*H N+80*R N)≤ -(80*R N) by linarith only [H0])
  have u0 : 0≤(U N 2048:ℝ)^(-τ) := rpow_nonneg (Nat.cast_nonneg _) _
  have eu := mul_le_mul_of_nonneg_left (SmoothEuler.tilted (z N) τp shape.2.1 shape.2.2.1) u0
  have edge := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le lrp sub)
    (mul_nonneg (Nat.cast_nonneg (U N 2048): (0:ℝ)≤U N 2048) (Nat.cast_nonneg (z N)))
  change 2*((U N 2048:ℝ)^(-τ)*(1+1/τ)^(SmoothEuler.tiltConstant 1)+(U N 2048:ℝ)*z N*((h:ℝ)/len))≤_ at all
  have rate : 0≤(U N 2048:ℝ)^(-τ)*SmoothEuler.euler (z N) (-1+τ) :=
    mul_nonneg u0 (SmoothEuler.eulerPos _ (by linarith only [shape.2.1] : -1+τ<0)).le
  change (U N 2048:ℝ)^(-τ)*SmoothEuler.euler (z N) (-1+τ)≤(U N 2048:ℝ)^(-τ)*(1+1/τ)^(SmoothEuler.tiltConstant 1) at eu
  have pair := all.trans cost
  have margin : 32*e≤exp (-(75*R N)) := by
    have gain : (32:ℝ)≤exp (5*R N) := by linarith only [Real.add_one_le_exp (5*R N),r20]
    exact (mul_le_mul_of_nonneg_right gain en).trans_eq (by rw [←exp_add];congr 1;ring)
  have cut : 2*threshold N X/T≤e := by
    change X=8*(N.size:ℝ)^11*T at scaleId
    unfold threshold
    rw [scaleId]
    have bt : 16*(N.size:ℝ)^11≤exp (20*R N) := by
      have g := exp_le_exp.mpr (show R N≤20*R N by linarith only [r20])
      nlinarith only [bits.trans g,pow_nonneg jp.le 11]
    have ee : exp (20*R N)=e*exp (100*R N) := by dsimp [e];rw [←exp_add];congr 1;ring
    rw [ee] at bt
    calc
      _ = (16*(N.size:ℝ)^11)/exp (100*R N) := by field_simp; ring
      _ ≤ e := (div_le_iff₀ (exp_pos _)).mpr bt
  have two : 2≤T/h := (le_div_iff₀ hr).mpr (by
    have z := (div_le_iff₀ Tp).mp (flat.trans tiny)
    linarith only [z])
  refine ⟨Up,τp,lt_of_le_of_lt shape.2.1 (by norm_num),
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2) two).trans GaussianContent.flatTwo,
    compareCut Xp.le radial,?_⟩
  change _≤e at pair flat tailBound
  apply le_trans _ margin
  nlinarith only [pair,edge,eu,flat,cut,tailBound,rate,en]


theorem scalarIdeal (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q n a b : ℕ) (rt : ScalarConditioned.Root), 0<q → q≤childY N → rt.q=(q:ℤ) →
    n+2=mainDegree N → n+2≤N.size → a.Coprime b → a≤b → 0<b →
    (parentV N:ℝ)/2≤b → b≤parentV N → rt.h.natAbs≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ShortScorePhysicalWidth.outer N q rt.h.natAbs b ((a:ℝ)/b)
    |(rt.F:ℝ)/(rt.q:ℝ)|≤X/2 →
    |FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N))
        (ScalarCoefficientPlane.target n (a:ℤ) (b:ℤ)) rt.allowed
        (fun k => exceptional N rt.h.natAbs X (rt.divide k))|≤2*exp (-(75*R N)) := by
  filter_upwards [scales C Cp,scalarPrice C Cp] with N costs price
  intro q n a b rt qp qY rq deg dsmall prim ab bp bLow bV hV X center
  let j := N.size
  let σ := ShortScorePhysicalWidth.sigma N
  have sr := FifthOwnProxyLaw.sigmaBound bV costs.1
  have jr : 2000≤(j:ℝ) := costs.1
  have j1 : (1:ℝ)≤j := by linarith only [jr]
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<j by linarith only [jr])
  have b0 : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have s0 : 0<σ := by
    dsimp only [σ,ShortScorePhysicalWidth.sigma]
    apply Nat.mul_pos
    · apply Nat.pow_pos; unfold parentV; exact Nat.pow_pos (by decide : 0<2)
    · exact Nat.pow_pos jpos
  have ss : (1:ℝ)≤σ := by exact_mod_cast s0
  let t := (a:ℝ)/b
  let h := rt.h.natAbs
  let S := (σ:ℝ)*((b:ℝ)^(n+1)*‖EvaluationPlane.row (n+2) t‖)
  let T := PhysicalScalarException.width rt S
  have hpos := Int.natAbs_pos.mpr rt.hn
  have widthEq : T=S*(h:ℝ)/q := by
    dsimp only [T,PhysicalScalarException.width]
    rw [rq,Int.cast_natCast]
    simp only [h,Nat.cast_natAbs,Int.cast_abs]
  have Tpos : 0<T := by
    rw [widthEq]
    exact div_pos (mul_pos (mul_pos (zero_lt_one.trans_le ss)
      (mul_pos (pow_pos b0 _) (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))) (Nat.cast_pos.mpr hpos)) q0
  have Xeq : X=FifthRadialDensity.outerWidth N T := by
    rw [widthEq]
    dsimp only [X,ShortScorePhysicalWidth.outer,S,t,σ,FifthRadialDensity.outerWidth]
    rw [←deg]
    simp only [show n+2-1=n+1 by omega,h]
    ring
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) b0.le
  have t1 : t≤1 := (div_le_one b0).mpr (Nat.cast_le.mpr ab)
  obtain ⟨Up,τp,τ1,flat,_radial,numeric⟩ := price q h b t T qp qY hpos bLow bV t0 t1 hV Tpos Xeq
  have sBound := FifthOwnProxyLaw.kernelFactor jr dsmall (Nat.cast_nonneg a) (Nat.cast_le.mpr ab) b0 sr
  obtain ⟨u,v,bez⟩ := prim.isCoprime
  have cover : |(rt.F:ℝ)/rt.q|+(j:ℝ)*T≤X := by
    have J := le_self_pow₀ j1 (by decide : (11:ℕ)≠0)
    have pos := pow_nonneg (zero_le_one.trans j1) 11
    have scale := mul_le_mul_of_nonneg_right (show (j:ℝ)≤4*(j:ℝ)^11 by linarith only [J,pos]) Tpos.le
    rw [Xeq] at center ⊢
    dsimp only [FifthRadialDensity.outerWidth] at center ⊢
    linarith only [center,scale]
  have Xpos : 0≤X := by rw [Xeq]; exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) Tpos.le
  have x0 : 0≤threshold N X := div_nonneg Xpos (exp_pos _).le
  have mass := PhysicalScalarException.badMass rt n a b u v (Int.natCast_pos.mpr bp) bez ss (z N) (U N 2048) Up
    j (threshold N X) X (ScaleUnitSieve.tau (z N)) (Nat.cast_nonneg _) x0 τp τ1 sBound.1 flat cover
  simp only [Int.cast_natCast] at mass
  apply mass.trans
  exact (mul_le_mul_of_nonneg_left numeric (by
    apply div_nonneg (pow_nonneg (by linarith only [thetaErrorNonneg (show 0<(σ:ℝ)/sqrt ((a:ℝ)^2+(b:ℝ)^2) by
      exact div_pos (zero_lt_one.trans_le ss) (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos b0))))]) _)
      (pow_pos (sub_pos.mpr sBound.1) _).le)).trans
    (mul_le_mul_of_nonneg_right sBound.2 (exp_pos _).le)

end NativeMainTopScalar
