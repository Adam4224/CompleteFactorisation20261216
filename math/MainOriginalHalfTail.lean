module

public import MainMarkedGridException
public import MainMarkedFibreIntegration
public import MainWeightedGlobalMean

@[expose] public section

/-! Astra 6.2. Integrate the genuine rooted half-mean event on the
original marked field, explicitly paying every insufficient rational fibre. -/
noncomputable section
namespace MainOriginalHalfTail
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

def indicator {n e q : ℕ} (N : ℕ) (θ : ℝ) (A : BaseFamily N n) (o : Request (next N e θ))
    (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) (third : Bool := false) : ℝ :=
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) s
  let Z := MainOriginalFibreMoment.hits (q:=q) N θ A o Q r s
  let μ := finiteMean N.size (ShortScorePhysicalWidth.sigma N) E Z
  if μ/(if third then 3 else 2) < |Z x-μ| then 1 else 0

theorem fromGood (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) (third : Bool := false) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let u := originalSampler N large sp
    let f := fieldForm A
    let U := fun Q r s x=>indicator (q:=q) N θ A o.ask Q r s x third
    let m₀ := markedMean u (M N) f (fun _ _ (_ : ZMod q) _ => 1)
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      ¬MainMarkedGridException.bad N e q Q r s →
      finiteMean N.size (ShortScorePhysicalWidth.sigma N)
        (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) (U Q r s)≤(D N)^(-6*B N)) →
    let raw := markedMean u (M N) f (fun Q r s xs=>U Q r s (PhysicalFiniteSampler.decode (n+2) xs))
    raw≤(3+MainMarkedGridException.constant)*(D N)^(-6*B N) ∧ raw/m₀≤(D N)^(-3*B N) := by
  let C := MainMarkedGridException.constant
  have cp : 0≤C := by dsimp [C,MainMarkedGridException.constant]; norm_num
  filter_upwards [MainMarkedGridException.original rh grh,MainWeightedGlobalMean.original rh grh ω ω0,
    OriginalMainNearTape.transfer,baseTop.eventually_ge_atTop 3,
    Dtop.eventually_ge_atTop (8*(3+C)),OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1,
    IntegerInputScales.geometry] with N ex mean tape base3 largeD B1 geo
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp u f U m₀ localBound
  letI : Fact q.Prime := ⟨pr⟩
  let bad := MainMarkedGridException.bad N e q
  let δ := (D N)^(-6*B N)
  let bp := fun Q r (s : ZMod q) => if bad Q r s then (1:ℝ) else 0
  let E := fun Q r (s : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let raw := markedMean u (M N) f (fun Q r s xs=>U Q r s (PhysicalFiniteSampler.decode (n+2) xs))
  have dp := zero_lt_one.trans_le geo.1
  have dpos : 0≤δ := (rpow_pos_of_pos dp _).le
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have data := mean n e q deg elo ehi pr qlo qhi rough o A large sp
  have mpos : 0<m₀ := lt_of_lt_of_le (by norm_num) data.1
  have cost := ex n e q deg elo ehi qlo qhi large sp f
  have bd := MainMarkedFibreIntegration.compare large sp f U
    (fun Q r s _=>bp Q r s+δ*1) (by
      intro Q hQ r hr s hs
      have t := tape n q Q r deg ((by decide : 2<3).trans_le (base3.trans qlo))
        (qhi.trans (Nat.pow_le_pow_right (by decide) ehi)) (f Q r) s hs (fun _=>0) (by simp)
      have rp : 0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) (E Q r s) :=
        (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr pr.pos))).trans_le t.1
      refine ⟨rp,?_⟩
      rw [OriginalUniformBandMix.rootMeanConst _ rp,mul_one]
      by_cases h : bad Q r s
      · have unit (x : Fin (n+2)→ℤ) : U Q r s x≤1 := by dsimp only [U,indicator]; split_ifs <;> norm_num
        have prob := OriginalUniformBandMix.rootMeanMono sp jp (E Q r s) rp.le unit
        rw [OriginalUniformBandMix.rootMeanConst _ rp] at prob
        exact prob.trans (by simp [bp,h,dpos])
      · simpa only [bp,if_neg h,zero_add] using localBound Q hQ r hr s hs h)
  have bb : raw ≤ markedMean u (M N) f (fun Q r s _=>bp Q r s)+δ*m₀ := by
    change raw≤markedMean u (M N) f (fun Q r s _=>bp Q r s+δ*1) at bd
    rwa [addOnMarks,scaleOnMarks] at bd
  have b8 := rpow_le_rpow_of_exponent_le geo.1 (show (-8:ℝ)*B N≤-6*B N by linarith only [B1])
  have ab : raw≤(3+C)*δ := by
    apply bb.trans
    have eprice : markedMean u (M N) f (fun Q r s _=>bp Q r s)≤C*δ :=
      cost.trans (mul_le_mul_of_nonneg_left b8 cp)
    have mprice : δ*m₀≤δ*3 := mul_le_mul_of_nonneg_left data.2.1 dpos
    exact (add_le_add eprice mprice).trans_eq (by ring)
  have x : raw/m₀≤(8*(3+C))*δ := by
    apply (div_le_iff₀ mpos).mpr
    apply ab.trans
    have mprice := mul_le_mul_of_nonneg_left data.1 (mul_nonneg (show 0≤3+C by linarith only [cp]) dpos)
    linarith only [mprice]
  have k : 8*(3+C)≤(D N)^(3*B N) := largeD.trans ((rpow_one (D N)).ge.trans
    (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])))
  refine ⟨ab,?_⟩
  apply x.trans
  calc
    _ ≤ (D N)^(3*B N)*δ := mul_le_mul_of_nonneg_right k dpos
    _ = _ := by dsimp only [δ]; rw [←rpow_add dp]; congr 1; ring

end MainOriginalHalfTail
#print axioms MainOriginalHalfTail.fromGood
