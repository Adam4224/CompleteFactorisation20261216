module

public import NativeLateMainProxyMoment

@[expose] public section

/-! Astra 6.2. The late main scalar proxy on the full q=1 finite tape,
with its genuine exhaustion probability and arbitrary retained points. -/
noncomputable section
namespace NativeLateMainUnmarkedProxy

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule NativeLateMainGeometry NativeLateMainIncoming
open NativeLateMainDenominator (outer outerLog pointRadius)
open OriginalMainScalarBad (test rate)
open FifthOwnRationalPopulation (fieldHeight)
open OriginalMainCalibration (Mode)
open OriginalMainProxyConcentration (order error cap reserve badIndicator jensen)
open OriginalSignedRootTape (finiteMean finiteMass)
open OriginalMainProxyMoment (rootMeanAdd rootMeanScale)
open OriginalUniformBandMix (rootMeanMono rootMeanConst)
open PhysicalPointTest (Request ref refNonneg)
open FifthChildAlgebra (PointData pointData stepPositive stepBound)
open FifthIncomingPublic (BaseFamily)
open NativeLateMainProxyMoment (proxy density clipPrice)
open scoped Classical BigOperators Topology
set_option maxRecDepth 22000
set_option maxHeartbeats 9700000

theorem completion : ∀ᶠ N : ℕ in atTop,∀d,d≤N.size → ∀σ,0<σ →
    let w := finiteMass N.size σ (Set.univ : Set (Fin d→ℤ))
    0<w ∧ 1/2≤w ∧ w≤1 := by
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N b
  intro d hd σ sp w
  have jp := (by decide : 0<64).trans_le b
  have c := FifthOwnFieldCount.completionLeOne (d:=d) sp jp
  have ex := FifthOwnFieldCount.exhaustionBound σ N.size d b sp hd
  have jR : (64:ℝ)≤(N.size:ℝ) := Nat.cast_le.mpr b
  have j := le_self_pow₀ (show 1≤(N.size:ℝ) by linarith only [jR]) (by decide : (10:ℕ)≠0)
  have e : exp (-(N.size:ℝ)^10)≤1/4 := by
    rw [←log_le_log_iff (exp_pos _) (by norm_num : (0:ℝ)<1/4),log_exp]
    have l := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    rw [show (1/4:ℝ)=(4:ℝ)⁻¹ by ring,log_inv]
    linarith only [l,j,jR]
  have exactMass : w=FifthOwnFieldCount.finiteMean σ N.size d (fun _=>1) := by
    simp only [w,finiteMass,Set.indicator_univ,FifthOwnFieldCount.finiteMean]
  rw [exactMass]
  exact ⟨by linarith only [ex,e],by linarith only [ex,e],c⟩

theorem rawMean {σ j d : ℕ} (F : (Fin d→ℤ)→ℝ)
    (pos : 0<finiteMass j σ (Set.univ : Set (Fin d→ℤ))) :
    FifthOwnFieldCount.finiteMean σ j d F=
      finiteMass j σ (Set.univ : Set (Fin d→ℤ))*finiteMean j σ Set.univ F := by
  simp only [finiteMean,FifthOwnFieldCount.finiteMean,Set.indicator_univ]
  field_simp [pos.ne']

theorem unmarked {k : ℕ} (late : 15≤k) (i : Fin 5)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n y Q r : ℕ), n+2=mainDegree N →
      1≤childCeiling k N i →
      Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
      ∀(B₂ : Polynomial (ZMod 2)) (base : BaseFamily N n (fieldHeight N) B₂)
        (s : ZMod 1),
      ∀ (o : Mode (sourceExponent k N i) (childExponent k N i) ω ω0)
        (j : ℕ),j≤order N →
      ∀S : Finset (ℕ×ℕ),(∀v∈S,PointData 1 y (fieldHeight N) (sourceWidth k N i) Q r s v) →
      let f := base.form Q r
      let E : Set (Fin (n+2)→ℤ) := Set.univ
      let σ := sigma k N
      let d := density k N 1 Q r o.ask
      let U := proxy k N 1 Q r o.ask f
      0<finiteMass N.size σ E ∧ finiteMass N.size σ E≤1 ∧
      (S.Nonempty → 0<(∑v∈S,d v) ∧
        finiteMean N.size σ E (fun x=>|(∑v∈S,U v x)/(∑v∈S,d v)-1|^j)≤3*(error N)^j) := by
  let valid := PhysicalLateMainCalibration.actual rh grh late i
  filter_upwards [NativeLateMainScalarTypical.arithmetic rh grh late i ω ω0,
    NativeLateMainScalarBad.original late,valid.bandFloor 0 ω (by norm_num) ω0,
    PhysicalLateMainProxyCap.point rh grh late i ω ω0,PhysicalLateMainMargins.integers late,
    clipPrice,completion,OriginalMainProxyConcentration.reserve,
    FifthOwnSeparated.coefficientPrices,geometry] with
    N typical bad den clips integers price tape budget coeff geo
  intro n y Q r deg qY hQ hr B₂ base s o j jm S subset f E σ d U
  let q : ℕ := 1
  have qp : 0<q := Nat.one_pos
  have N0 : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have σp : 0<σ := NativeLateMainRootTape.sigmaPos k coeff.1
  have mat := tape (n+2) (by omega : n+2≤N.size) σ σp
  have ep : 0<finiteMass N.size σ E := mat.1
  obtain ⟨cap1,paid⟩ := budget j jm
  let V := sourceWidth k N i
  let X := fun v : ℕ×ℕ => pointRadius k N q Q r v
  let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
  let m := fun v (x : Fin (n+2)→ℤ) => FifthChildPointCase.value q Q r f v x
  let badm := fun v x => test N (h v) (X v) (m v x)
  have site (v : ℕ×ℕ) (vm : v∈S) :
      0<d v ∧ finiteMean N.size σ E (fun a => |U v a/d v-1|^j)≤3*(error N)^j := by
    let t := (v.1:ℝ)/v.2
    have vd := subset v vm
    have hp : 0<h v := Int.natAbs_pos.mpr (stepPositive vd).ne'
    have hV := stepBound vd
    have hL := AuxiliaryOriginalPair.stepLower vd
    have bU := denominatorLe vd.denominator
    have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
    have t1' : t≤1 := t1.trans (by norm_num)
    have vp : 0<V := ((Nat.zero_le _).trans_lt vd.below).trans_le bU
    have kcap : 1≤2*V^2 := Nat.mul_pos (by decide) (Nat.pow_pos vp)
    have hN := (integers i (h v) 1 1 hp hV (by decide) kcap (by decide) (Nat.pow_pos (by decide))).1
    have Xp := (outerLog (k:=k) (t:=t) coeff.1 hp ((Nat.zero_le _).trans_lt vd.below) qp).1
    have bot : X v/(2*(((2^childExponent k N i:ℕ):ℝ)^(0:ℝ)))≤X v := by
      rw [rpow_zero,mul_one]
      exact div_le_self Xp.le (by norm_num)
    have lower := (den q (h v) v.2 t (X v) o qp qY hp hL hV bL bU t0 t1' bot le_rfl).2
    have δp : 0<d v := (exp_pos _).trans_le lower
    have bd := bad i n q y Q r deg (Or.inl rfl) qY hQ hr B₂ base s (Or.inl rfl) v vd
    change PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N σ f s (badm v)≤_ at bd
    have bd' : FifthOwnFieldCount.finiteMean σ N.size (n+2) (badm v)≤53*exp (-rate N) := by
      rw [PhysicalLateMainLaw.finite,if_pos (show q=1 from rfl)] at bd
      exact bd
    have per (a : Fin (n+2)→ℤ) : |U v a/d v-1|^j≤(error N)^j+(cap N)^j*badm v a := by
      change _≤_+(cap N)^j*test N (h v) (X v) (m v a)
      rw [badIndicator]
      by_cases ex : OriginalMainScalarTypical.bad N (h v) (X v) (m v a)
      · rw [if_pos ex,mul_one]
        have clip := (clips q (h v) v.2 t o qp qY hp hL hV bL bU t0 t1' (m v a)).2
        have u0 : 0≤U v a := clip.1
        have uCap : U v a≤exp (9000*L N)*d v := clip.2.2.trans (mul_le_mul_of_nonneg_right (price (h v) hN) δp.le)
        have lo := div_nonneg u0 δp.le
        have hi := (div_le_iff₀ δp).mpr uCap
        have bnd : |U v a/d v-1|≤cap N := abs_le.mpr (by
          have u := exp_pos (9000*L N)
          constructor <;> linarith only [lo,hi,cap1,u.le])
        exact (pow_le_pow_left₀ (abs_nonneg _) bnd j).trans
          (le_add_of_nonneg_left (pow_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) _))
      · rw [if_neg ex,mul_zero,add_zero]
        have b := typical q (h v) v.2 t o qp qY hp hL hV bL bU t0 t1' (m v a) ex
        change |U v a-d v|≤error N*d v at b
        have near : |U v a/d v-1|≤error N := by
          rw [show U v a/d v-1=(U v a-d v)/d v by field_simp [δp.ne'],abs_div,abs_of_pos δp]
          exact (div_le_iff₀ δp).mpr b
        exact pow_le_pow_left₀ (abs_nonneg _) near j
    have t := rootMeanMono σp N0 E ep.le per
    rw [rootMeanAdd,rootMeanConst E ep,rootMeanScale] at t
    have bd'' : finiteMean N.size σ E (badm v)≤2*(53*exp (-rate N)) := by
      have eq : finiteMean N.size σ E (badm v)=
          FifthOwnFieldCount.finiteMean σ N.size (n+2) (badm v)/finiteMass N.size σ E := by
        apply (eq_div_iff ep.ne').mpr
        rw [mul_comm]
        exact (rawMean (badm v) ep).symm
      rw [eq]
      apply (div_le_iff₀ ep).mpr
      have h := mul_le_mul_of_nonneg_left mat.2.1 (show 0≤2*(53*exp (-rate N)) by positivity)
      exact bd'.trans (by linarith only [h])
    have bound := (mul_le_mul_of_nonneg_left bd'' (show 0≤(cap N)^j from pow_nonneg (exp_pos _).le _)).trans_eq
      (show (cap N)^j*(2*(53*exp (-rate N)))=2*((cap N)^j*(53*exp (-rate N))) by ring)
    have bound' := bound.trans (mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ)≤2))
    change _≤(error N)^j+(cap N)^j*finiteMean N.size σ E (badm v) at t
    exact ⟨δp,t.trans (by linarith only [bound'])⟩
  refine ⟨ep,mat.2.2,?_⟩
  intro nonempty
  refine ⟨sum_pos (fun v vm => (site v vm).1) nonempty,?_⟩
  exact jensen E N0 σp S d U j (3*(error N)^j) ep.le (fun v vm => (site v vm).1)
    nonempty (fun v vm => (site v vm).2)

end NativeLateMainUnmarkedProxy
