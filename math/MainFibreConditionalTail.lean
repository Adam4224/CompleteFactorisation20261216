module

public import MainFibreResidualSquare
public import OriginalMainProxyConcentration
public import MainOriginalFibreMoment

@[expose] public section

/-! Astra 6.2. The actual half-mean failure on each sufficiently
populated, sufficiently separated original main fibre. -/
noncomputable section
namespace MainFibreConditionalTail

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalSignedRootTape
open OriginalMainLocalCount OriginalMainProxyMoment
open OriginalUniformBandMix (rootMeanMono rootMeanConst)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12500
set_option maxHeartbeats 5000000

def fail (μ z : ℝ) : ℝ := if μ/2 < |z-μ| then 1 else 0

def thresholdFail (μ z : ℝ) (third : Bool) : ℝ := if μ/(if third then 3 else 2) < |z-μ| then 1 else 0

/-- Pay the centre on the same probability space as the observed count. -/
theorem centered {d j σ : ℕ} (E : Set (Fin d→ℤ)) (jp : 0<j) (sp : 0<σ)
    (ep : 0<finiteMass j σ E) (S : ℝ) (Sp : 0<S)
    (Z A F : (Fin d→ℤ)→ℝ) (decomp : ∀a,Z a=A a+F a) (k : ℕ) (K K' : ℝ)
    (proxyOne : finiteMean j σ E (fun a => |A a/S-1|)≤1/64)
    (proxyHigh : finiteMean j σ E (fun a => |A a/S-1|^k)≤K')
    (res2 : finiteMean j σ E (fun a => (F a/S)^2)≤K) (Ksmall : K≤1/1024) (third : Bool := false) :
    let μ := finiteMean j σ E Z
    finiteMean j σ E (fun a => thresholdFail μ (Z a) third)≤64*K+8^k*K' := by
  intro μ
  let u := fun a : Fin d→ℤ => Z a/S-1
  let b := fun a : Fin d→ℤ => |F a/S|
  let c := fun a : Fin d→ℤ => |A a/S-1|
  have eq : finiteMean j σ E u=μ/S-1 := by
    have f : u=(fun a => (1/S)*Z a+(-1)) := by funext a;dsimp only [u];ring
    rw [f,rootMeanAdd,rootMeanConst E ep,rootMeanScale]
    change (1/S)*μ+(-1)=μ/S-1
    ring
  have tr (a : Fin d→ℤ) : |u a|≤b a+c a := by
    have p : u a=F a/S+(A a/S-1) := by dsimp only [u];rw [decomp];ring
    rw [p]
    exact abs_add_le _ _
  have absB : finiteMean j σ E b≤1/64+16*K := by
    have per (a : Fin d→ℤ) : b a≤1/64+16*(F a/S)^2 := by
      have sq := sq_nonneg (4*b a-1/8)
      have e : (b a)^2=(F a/S)^2 := sq_abs _
      nlinarith only [sq,e]
    have m := rootMeanMono sp jp E ep.le per
    rw [rootMeanAdd,rootMeanConst E ep,rootMeanScale] at m
    exact m.trans (add_le_add_right (mul_le_mul_of_nonneg_left res2 (by norm_num)) _)
  have absU : finiteMean j σ E (fun a => |u a|)≤1/16 := by
    have α := rootMeanMono sp jp E ep.le tr
    rw [rootMeanAdd] at α
    change finiteMean j σ E c≤1/64 at proxyOne
    linarith only [α,absB,proxyOne,Ksmall]
  have center : |μ/S-1|≤1/16 := by
    have l := rootMeanMono sp jp E ep.le (fun a => le_abs_self (u a))
    have r := rootMeanMono sp jp E ep.le (f:=fun a => (-1:ℝ)*u a) (g:=fun a => |u a|)
      (fun a => by simpa only [neg_one_mul] using (neg_le_abs (u a)))
    rw [rootMeanScale,eq] at r
    rw [eq] at l
    exact abs_le.mpr (by constructor <;> linarith only [l,r,absU])
  have μlow : (15/16:ℝ)≤μ/S := by
    have z := (abs_le.mp center).1
    linarith only [z]
  have bad (a : Fin d→ℤ) : thresholdFail μ (Z a) third≤64*(F a/S)^2+(8:ℝ)^k*|A a/S-1|^k := by
    by_cases hit : μ/(if third then 3 else 2) < |Z a-μ|
    · rw [thresholdFail,if_pos hit]
      by_cases bf : (1/8:ℝ)<b a
      · have q := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) bf.le 2
        change (1/8:ℝ)^2≤|F a/S|^2 at q
        rw [sq_abs] at q
        have pos : 0≤(8:ℝ)^k*|A a/S-1|^k := by positivity
        nlinarith only [q,pos]
      · have ac : (1/8:ℝ)<c a := by
          by_contra! h
          have t : |Z a/S-μ/S|≤5/16 := by
            have p := abs_sub_le (Z a/S) 1 (μ/S)
            rw [abs_sub_comm 1 (μ/S)] at p
            have w := tr a
            change |Z a/S-1|≤b a+c a at w
            linarith only [p,w,center,h,le_of_not_gt bf]
          have z : μ/S/(if third then 3 else 2) < |Z a/S-μ/S| := by
            rw [←sub_div,abs_div,abs_of_pos Sp,div_right_comm]
            exact div_lt_div_of_pos_right hit Sp
          cases third <;> simp at z <;> linarith only [t,z,μlow]
        have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) ac.le k)
          (pow_nonneg (by norm_num : (0:ℝ)≤8) k)
        rw [←mul_pow,show (8:ℝ)*(1/8)=1 by norm_num,one_pow] at p
        exact p.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _)))
    · rw [thresholdFail,if_neg hit]
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (abs_nonneg _) _))
  have e := rootMeanMono sp jp E ep.le bad
  rw [rootMeanAdd,rootMeanScale,rootMeanScale] at e
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_left res2 (by norm_num))
    (mul_le_mul_of_nonneg_left proxyHigh (pow_nonneg (by norm_num) _)))

theorem prices (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      1≤OriginalMainProxyConcentration.order N ∧
      2*OriginalMainProxyConcentration.error N≤1/64 ∧
      7*C^2*MainFibreResidualSquare.residualPrice N≤1/1024 ∧
      64*(7*C^2*MainFibreResidualSquare.residualPrice N)+
        (8:ℝ)^OriginalMainProxyConcentration.order N*(2*(OriginalMainProxyConcentration.error N)^OriginalMainProxyConcentration.order N)
        ≤(D N)^(-6*B N) := by
  let K := max 2 (max (1024*7*C^2) (448*C^2+2))
  filter_upwards [Dtop.eventually_ge_atTop K,geometry,IntegerInputScales.schedule 2,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Dtop).eventually_ge_atTop 128,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp Dtop).eventually_ge_atTop 8]
    with N big geo sched q1 p1
  let k := OriginalMainProxyConcentration.order N
  let ε := OriginalMainProxyConcentration.error N
  let r := MainFibreResidualSquare.residualPrice N
  let d := D N
  let B₀ := B N
  have B1 : 1≤B₀ := sched.2.2.2.2.1
  have dp : 0<d := zero_lt_one.trans_le geo.1
  have kB : 1000*B₀≤(k:ℝ) := Nat.le_ceil _
  have k1 : 1≤k := Nat.one_le_cast.mp (show (1:ℝ)≤k by linarith only [B1,kB])
  have e : 2*ε≤1/64 := by
    change 2*d^(-(1/4:ℝ))≤1/64
    rw [rpow_neg dp.le,←one_div]
    have h : (1:ℝ)/d^(1/4:ℝ)≤1/128 := one_div_le_one_div_of_le (by norm_num) q1
    linarith only [h]
  have ksmall : 7*C^2*r≤1/1024 := by
    have rU : r≤d^(-1:ℝ) := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])
    have cp := (le_max_left _ _).trans ((le_max_right _ _).trans big)
    change 1024*7*C^2≤d at cp
    apply (mul_le_mul_of_nonneg_left rU (mul_nonneg (by norm_num) (sq_nonneg C))).trans
    rw [rpow_neg_one,←div_eq_mul_inv,div_le_iff₀ dp]
    linarith only [cp]
  have power : 8*ε≤d^(-(1/5:ℝ)) := by
    have mul := mul_le_mul_of_nonneg_right p1 (rpow_nonneg dp.le (-(1/4:ℝ)))
    change 8*ε≤d^(1/20:ℝ)*d^(-(1/4:ℝ)) at mul
    rwa [←rpow_add dp,show (1/20:ℝ)+ -(1/4:ℝ)= -(1/5:ℝ) by norm_num] at mul
  have kw : (8*ε)^k≤r := by
    have p := pow_le_pow_left₀ (mul_nonneg (by norm_num) (rpow_nonneg dp.le _)) power k
    rw [←rpow_mul_natCast dp.le] at p
    apply p.trans
    exact rpow_le_rpow_of_exponent_le geo.1 (by linarith only [kB,B1])
  have dB : d≤d^B₀ := (rpow_one d).symm.le.trans (rpow_le_rpow_of_exponent_le geo.1 B1)
  have ck : (448*C^2+2)≤d^B₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans big)).trans dB
  refine ⟨k1,e,ksmall,?_⟩
  change 64*(7*C^2*r)+(8:ℝ)^k*(2*ε^k)≤d^(-6*B₀)
  calc
    _ = 448*C^2*r+2*(8*ε)^k := by rw [mul_pow];ring
    _ ≤ (448*C^2+2)*r := by linarith only [kw]
    _ ≤ d^B₀*r := mul_le_mul_of_nonneg_right ck (rpow_nonneg dp.le _)
    _ = _ := by dsimp only [r,MainFibreResidualSquare.residualPrice,d,B₀];rw [←rpow_add dp];congr 1;ring

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) (third : Bool := false) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q : ℕ) [Fact q.Prime],n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := OriginalMainRootedResidual.printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let S := childBox q (y N) (M N) V Q r s
    let f := fieldForm A Q r
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let σ := ShortScorePhysicalWidth.sigma N
    let Z := MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A o.ask Q r s
    let μ := finiteMean N.size σ E Z
    m/2≤(S.card:ℝ) →
    MainInternalRationalGrid.slopeClose N e q Q r s≤m^2/sqrt (ShortDescent.angleBins N:ℝ) →
    finiteMean N.size σ E (fun a => thresholdFail μ (Z a) third)≤(D N)^(-6*B N) := by
  filter_upwards [MainFibreResidualSquare.original rh grh ω ω0,
    OriginalMainProxyConcentration.field rh grh ω ω0,prices (AuxiliaryOuterBand.factor ω),
    OriginalMainRootedResidual.printedStep,MainInternalRational.baseTop.eventually_ge_atTop 3,
    FifthOwnSeparated.coefficientPrices] with N residue proxies price step base3 coeff
  intro n e q prime deg elo ehi qL qU rough θ o A Q hQ r hr s hs V m S f E σ Z μ pop close
  let d := ∑v∈S,density N q Q r o.ask v
  let F := fun a : Fin (n+2)→ℤ => ∑v∈S,
    OriginalMainRootedResidual.residual N (FifthSourceUnit.step Q r v).natAbs o.ask
      (FifthChildPairAtSearch.radius N q Q r v) (FifthChildPointCase.value q Q r f v a)
  let U := fun a : Fin (n+2)→ℤ => ∑v∈S,
    OriginalMainProxyRadial.read N (FifthSourceUnit.step Q r v).natAbs o.ask
      (FifthChildPairAtSearch.radius N q Q r v) (FifthChildPointCase.value q Q r f v a)
  let k := OriginalMainProxyConcentration.order N
  let C := AuxiliaryOuterBand.factor ω
  let K := 7*C^2*MainFibreResidualSquare.residualPrice N
  let K' := 2*(OriginalMainProxyConcentration.error N)^k
  have ⟨Sn,dp,ep,sq⟩ := residue n e q deg elo ehi qL qU rough o A Q hQ r hr s hs pop close
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qL)
  have ⟨θp,θU,ne,_⟩ := step e elo ehi
  have ⟨k1,j₁,small,pay⟩ := price
  have fst := (proxies n e q (y N) deg elo ehi q2 qU θ θp θU ne A Q hQ r hr s hs o 1 k1 Sn).2.2
  have high := (proxies n e q (y N) deg elo ehi q2 qU θ θp θU ne A Q hQ r hr s hs o k le_rfl Sn).2.2
  have j₁' : finiteMean N.size σ E (fun a => |U a/d-1|)≤1/64 := by
    simp only [pow_one] at fst
    exact fst.trans j₁
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have decomp (a : Fin (n+2)→ℤ) : Z a=U a+F a := by
    dsimp only [Z,MainOriginalFibreMoment.hits,U,F]
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun v _ => by unfold OriginalMainProxyRadial.read;ring)
  exact (centered E jp coeff.2.2.1 ep d dp Z U F decomp k K K' j₁' high sq small third).trans pay

end MainFibreConditionalTail
#print axioms MainFibreConditionalTail.original
