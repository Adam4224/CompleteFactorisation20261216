module

public import LateInternalCalibration
public import LateInternalScalarTypical
public import LateInternalScalarBad
public import LateInternalProxyCap
public import OriginalMainProxyConcentration
public import AuxiliaryEnvelopeAtPoint

@[expose] public section

/-! Astra 6.2. The growing scalar-proxy moment on each actual retained
point subset at a late main affine root. No independence across sites. -/
noncomputable section
namespace LateInternalProxyMoment

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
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
open scoped Classical BigOperators Topology
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

theorem clipPrice : ∀ᶠ N : ℕ in atTop,∀ h≤N,
    2*(h.size:ℝ)*exp (4+32*257*L N)≤exp (9000*L N) := by
  filter_upwards [OriginalMainProxyRadial.sizePrice,Ltop.eventually_ge_atTop 16] with N price L16
  intro h hn
  have h' : (h.size:ℝ)≤exp (3*L N) := (Nat.cast_le.mpr (Nat.size_le_size hn)).trans price
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by norm_num)) (exp_pos _).le).trans
  rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,←exp_add,exp_le_exp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),L16]

def density {e : ℕ} (k N q Q r : ℕ) (o : Request e) (v : ℕ×ℕ) : ℝ :=
  ref o ⌊pointRadius k N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs

def proxy {e n : ℕ} (k N q Q r : ℕ) (o : Request e) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) : ℝ :=
  OriginalMainProxyRadial.read N (FifthSourceUnit.step Q r v).natAbs o (pointRadius k N q Q r v)
    (FifthChildPointCase.value q Q r f v x)

theorem rooted {k : ℕ} (late : 15≤k) (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n y Q r : ℕ), n+2=mainDegree N →
      ∀q : Incoming k N,q.val≤2^e₀ N →
      Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
      ∀(B₂ : Polynomial (ZMod 2)) (base : BaseFamily N n (fieldHeight N) B₂)
        (s : ZMod q.val),admissible q.val Q r s →
      ∀ (o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0)
        (j : ℕ),j≤order N →
      ∀S : Finset (ℕ×ℕ),(∀v∈S,PointData q.val y (fieldHeight N) (width k N (e₀ N)) Q r s v) →
      let f := base.form Q r
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let σ := sigma k N
      let d := density k N q.val Q r o.ask
      let U := proxy k N q.val Q r o.ask f
      0<finiteMass N.size σ E ∧ (q.val:ℝ)*finiteMass N.size σ E≤3 ∧
      (S.Nonempty → 0<(∑v∈S,d v) ∧
        finiteMean N.size σ E (fun x=>|(∑v∈S,U v x)/(∑v∈S,d v)-1|^j)≤2*(error N)^j) := by
  let valid := LateInternalCalibration.actual rh grh late e₀ fit
  filter_upwards [LateInternalScalarTypical.arithmetic rh grh late e₀ fit ω ω0,
    LateInternalScalarBad.original late,valid.bandFloor 0 ω (by norm_num) ω0,
    LateInternalProxyCap.point rh grh late e₀ fit ω ω0,LateInternalProfile.integers late,
    clipPrice,NativeLateMainRootTape.finite late,OriginalMainProxyConcentration.reserve,
    FifthOwnSeparated.coefficientPrices,geometry,fit] with
    N typical bad den clips integers price tape budget coeff geo elig
  intro n y Q r deg req qY hQ hr B₂ base s hs o j jm S subset f E σ d U
  let q := req.val
  letI : Fact q.Prime := ⟨(incomingData req).1⟩
  have qp := (incomingData req).1.pos
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have N0 : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have σp : 0<σ := NativeLateMainRootTape.sigmaPos k coeff.1
  have mat := tape n deg req coeff.1 Q r f s hs (fun _=>0) (by simp)
  have ep : 0<finiteMass N.size σ E := (div_pos zero_lt_one (mul_pos (by norm_num) q0)).trans_le mat.1
  obtain ⟨cap1,paid⟩ := budget j jm
  let V := width k N (e₀ N)
  let X := fun v : ℕ×ℕ => pointRadius k N q Q r v
  let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
  let m := fun v (x : Fin (n+2)→ℤ) => FifthChildPointCase.value q Q r f v x
  let badm := fun v x => test N (h v) (X v) (m v x)
  have site (v : ℕ×ℕ) (vm : v∈S) :
      0<d v ∧ finiteMean N.size σ E (fun a => |U v a/d v-1|^j)≤2*(error N)^j := by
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
    have hN := (integers (e₀ N) elig (h v) 1 1 hp hV (by decide) kcap (by decide) (Nat.pow_pos (by decide))).1
    have Xp := (outerLog (k:=k) (t:=t) coeff.1 hp ((Nat.zero_le _).trans_lt vd.below) qp).1
    have bot : X v/(2*(((2^cut k N (e₀ N):ℕ):ℝ)^(0:ℝ)))≤X v := by
      rw [rpow_zero,mul_one]
      exact div_le_self Xp.le (by norm_num)
    have lower := (den q (h v) v.2 t (X v) o qp qY hp hL hV bL bU t0 t1' bot le_rfl).2
    have δp : 0<d v := (exp_pos _).trans_le lower
    have bd := bad (e₀ N) n q y Q r deg (Or.inr ⟨req,rfl⟩) elig qY hQ hr B₂ base s (Or.inr hs) v vd
    change PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N σ f s (badm v)≤_ at bd
    have bd' : finiteMean N.size σ E (badm v)≤53*exp (-rate N) := by
      simpa only [PhysicalLateMainLaw.finite,if_neg (incomingData req).1.ne_one,E] using bd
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
    have bound := (mul_le_mul_of_nonneg_left bd' (pow_nonneg (exp_pos (9001*L N)).le j)).trans paid
    change (cap N)^j*finiteMean N.size σ E (badm v)≤(error N)^j at bound
    change _≤(error N)^j+(cap N)^j*finiteMean N.size σ E (badm v) at t
    exact ⟨δp,t.trans (by linarith only [bound])⟩
  refine ⟨ep,mat.2.1,?_⟩
  intro nonempty
  refine ⟨sum_pos (fun v vm => (site v vm).1) nonempty,?_⟩
  exact jensen E N0 σp S d U j (2*(error N)^j) ep.le (fun v vm => (site v vm).1)
    nonempty (fun v vm => (site v vm).2)

end LateInternalProxyMoment



#print axioms LateInternalProxyMoment.rooted
