module

public import OriginalMainProxyConcentration

@[expose] public section

/-! Astra 6.2. The main scalar proxy concentration on an arbitrary finite subset of the physical child box. The pointwise proof in OriginalMainProxyConcentration.field is applied only to the selected carriers. -/
noncomputable section
namespace NativeMainProxySubset
open OriginalMainProxyConcentration

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalSignedRootTape
open OriginalMainLocalCount FifthChildAlgebra OriginalMainProxyMoment
open OriginalUniformBandMix (rootMeanMono rootMeanSum rootMeanConst)
open FifthOwnRationalPopulation (rootScale workScale scaleTop)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem finiteSubset (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q y : ℕ) [Fact q.Prime],n+2=mainDegree N →
    baseBits N≤e → e≤firstBits N → 2<q → q≤2^e → ∀θ : ℝ,0<θ → θ≤69/20 → next N e θ≤e →
    ∀(A : BaseFamily N n) (Q : ℕ),Q∈fieldPrimes (M N) →
    ∀r : ℕ,r∈offsets (M N) → ∀s : ZMod q,admissible q Q r s →
    ∀o : Mode e (next N e θ) ω ω0,∀k≤order N,
    ∀S : Finset (ℕ×ℕ),S⊆childBox q y (M N) (internalWidth N e) Q r s →
    let f := fieldForm A Q r
    let σ := ShortScorePhysicalWidth.sigma N
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
    let X := fun v : ℕ×ℕ => FifthChildPairAtSearch.radius N q Q r v
    let δ := fun v : ℕ×ℕ => density N q Q r o.ask v
    let U := fun (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) =>
      OriginalMainProxyRadial.read N (h v) o.ask (X v) (FifthChildPointCase.value q Q r f v a)
    S.Nonempty → 0<finiteMass N.size σ E ∧ 0<(∑v∈S,δ v) ∧
    finiteMean N.size σ E (fun a => |(∑v∈S,U v a)/(∑v∈S,δ v)-1|^k)≤2*(error N)^k := by
  filter_upwards [OriginalMainScalarTypical.arithmetic rh grh ω ω0,OriginalMainScalarBad.original,
    OriginalMainCalibration.outerReference rh grh ω ω0,OriginalMainProxyCap.point rh ω ω0,
    OriginalMainPhysicalVolume.integerSize,OriginalMainProxyMoment.prices,reserve,
    FifthOwnSeparated.coefficientPrices,InputDegreeScale.sizeTop.eventually_ge_atTop 1,geometry]
    with N typical bad den clips integer prices reserve coeff big geo
  intro n e q y prime deg elo ehi q2 qU θ θp θU ne A Q hQ r hr s hs o k km S subset f σ E h X δ U Sn
  let V := internalWidth N e
  let badm := fun v : ℕ×ℕ => fun a : Fin (n+2)→ℤ =>
    OriginalMainScalarBad.test N (h v) (X v) (FifthChildPointCase.value q Q r f v a)
  have nonempty := Sn
  obtain ⟨v₀,vS⟩ := Sn
  have ep : 0<finiteMass N.size σ E := (bad n e q y deg elo ehi q2 qU θ θp θU ne A Q hQ r hr s hs v₀ (subset vS)).1
  have ⟨cap1,paid⟩ := reserve k km
  have site (v : ℕ×ℕ) (vm : v∈S) :
      0<δ v ∧ finiteMean N.size σ E (fun a => |U v a/δ v-1|^k)≤2*(error N)^k := by
    let t := (v.1:ℝ)/v.2
    have vm' : v∈childBox q y (M N) V Q r s := subset vm
    have vd : PointData q y (M N) V Q r s v := by
      with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr v vm'
    have hp : 0<h v := Int.natAbs_pos.mpr (stepPositive vd).ne'
    have hV := stepBound vd
    have bU := denominatorLe vd.denominator
    have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
    have t1' : t≤1 := t1.trans (by norm_num)
    have vp : 0<V := ((Nat.zero_le _).trans_lt vd.below).trans_le bU
    have kcap : 1≤2*V^2 := by have z : 0<V^2 := Nat.pow_pos vp;omega
    have hN := (integer e (h v) 1 θ elo ehi θp θU ne hp hV (by decide) kcap).1
    have dL := (den e q (h v) v.2 θ t o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1').2.1
    have δp : 0<δ v := (exp_pos _).trans_le dL
    have poly := (prices e q (h v) v.2 θ t elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1').2.2.2
    have bd := (bad n e q y deg elo ehi q2 qU θ θp θU ne A Q hQ r hr s hs v vm').2
    change finiteMean N.size σ E (badm v)≤_ at bd
    have per (a : Fin (n+2)→ℤ) : |U v a/δ v-1|^k≤(error N)^k+(cap N)^k*badm v a := by
      let m := FifthChildPointCase.value q Q r f v a
      change _≤_+(cap N)^k*OriginalMainScalarBad.test N (h v) (X v) m
      rw [badIndicator]
      by_cases ex : OriginalMainScalarTypical.bad N (h v) (X v) m
      · rw [if_pos ex,mul_one]
        have h := (clips e q (h v) v.2 θ t o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1' m).2
        have H0 : 0≤U v a := h.1
        have hcap : U v a≤exp (9000*L N)*δ v := h.2.trans (mul_le_mul_of_nonneg_right poly δp.le)
        have u0 := div_nonneg H0 δp.le
        have ub := (div_le_iff₀ δp).mpr hcap
        have cabs : |U v a/δ v-1|≤cap N := abs_le.mpr (by
          have u := exp_pos (9000*L N)
          constructor <;> linarith only [u0,ub,cap1,u.le])
        exact (pow_le_pow_left₀ (abs_nonneg _) cabs k).trans
          (le_add_of_nonneg_left (pow_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) _))
      · rw [if_neg ex,mul_zero,add_zero]
        have b := typical e q (h v) v.2 θ t o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1' m ex
        change |U v a-δ v|≤error N*δ v at b
        have near : |U v a/δ v-1|≤error N := by
          rw [show U v a/δ v-1=(U v a-δ v)/δ v by field_simp [δp.ne'],abs_div,abs_of_pos δp]
          exact (div_le_iff₀ δp).mpr b
        exact pow_le_pow_left₀ (abs_nonneg _) near k
    have t := rootMeanMono coeff.2.2.1 big E ep.le per
    rw [rootMeanAdd,rootMeanConst E ep,rootMeanScale] at t
    have h := (mul_le_mul_of_nonneg_left bd (pow_nonneg (exp_pos (9001*L N)).le k)).trans paid
    change (cap N)^k*finiteMean N.size σ E (badm v)≤(error N)^k at h
    change _≤(error N)^k+(cap N)^k*finiteMean N.size σ E (badm v) at t
    exact ⟨δp,t.trans (by linarith only [h])⟩
  refine ⟨ep,sum_pos (fun v vm => (site v vm).1) nonempty,?_⟩
  exact jensen E big coeff.2.2.1 S δ U k (2*(error N)^k) ep.le (fun v vm => (site v vm).1) nonempty
    (fun v vm => (site v vm).2)

end NativeMainProxySubset
