module

public import NativeLateMainFixedSite
public import NativeLateMainFixedCount
public import NativeLateMainUnmarkedProxy
public import NativeMainEarlyIncomingProxy
import all NativeMainEarlyIncomingProxy

@[expose] public section

/-! Astra 6.2. The own-source proxy's square and strong tail on the
completed contribution of the original q=1 coefficient draw. -/
noncomputable section
namespace NativeLateMainFixedProxy

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards sigma)
open NativeLateMainGeometry (sourceExponent childExponent)
open NativeLateMainFixedCount
open NativeLateMainFixedTag (rationalPoints)
open FifthIncomingNormalization (M y)
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (fieldHeight)
open MainRoutedSchedule (Tagged)
open MainRoutedRational (lowEdge)
open OriginalSignedRootTape (finiteMean finiteMass)
open OriginalMainProxyConcentration (order error)
open NativeMainEarlyIncomingProxy (fails prices)
open private markov from NativeMainEarlyIncomingProxy
open scoped Classical Topology BigOperators
set_option maxRecDepth 21000
set_option maxHeartbeats 2800000

theorem localMoments {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀i p,Tagged N i p → ∀n,n+2=mainDegree N →
      ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂),
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      let σ:=sigma k N
      let S:=densitySum k N i p Q r
      let U:=proxySum k N i p Q r (base.form Q r)
      FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x=>fails S (U x))≤3*(D N)^(-7*B N) ∧
      FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x=>(U x-S)^2)≤3*(error N)^2*S^2 := by
  have all := (eventually_all_finset (univ : Finset (Fin 5))).mpr
    (fun i _ => NativeLateMainUnmarkedProxy.unmarked late i rh grh 1 zero_lt_one)
  filter_upwards [all,actualGuards late,prices,FifthOwnSeparated.coefficientPrices,
    IntegerInputScales.schedule 2,geometry] with N moment guard prices size sched geo
  intro i p tag n deg B₂ base Q hQ r hr σ S U
  let o : OriginalMainCalibration.Mode (sourceExponent k N i) (childExponent k N i) 1 zero_lt_one := .ordinary
  let X := rationalPoints k N i p Q r
  let E : Set (Fin (n+2)→ℤ) := Set.univ
  obtain ⟨pp,s,band,inTag⟩:=tag
  have g:=guard i s band
  have active (v : ℕ×ℕ) (hv : v∈X) :
      FifthChildAlgebra.PointData 1 (2*lowEdge s) (M N) (sourceWidth k N i) Q r (0:ZMod 1) v := by
    with_reducible exact @NativeLateMainFixedSite.pointData k N p Q r s i g pp inTag hQ hr v hv
  have jge : 2≤order N := by
    have h : 1000*B N≤(order N:ℝ) := Nat.le_ceil _
    exact_mod_cast (show (2:ℝ)≤order N by linarith only [h,sched.2.2.2.2.1])
  have tape j (jle : j≤order N) :=
    moment i (mem_univ _) n (2*lowEdge s) Q r deg (Nat.pow_pos (by decide)) hQ hr B₂ base 0 o j jle X active
  obtain ⟨ep,upper,square⟩ := tape 2 jge
  have pos : 0<finiteMass N.size σ E := ep
  have up : finiteMass N.size σ E≤1 := upper
  have raw {F : (Fin (n+2)→ℤ)→ℝ} {G : ℝ} (G0 : 0≤G) (ineq : finiteMean N.size σ E F≤G) :
      FifthOwnFieldCount.finiteMean σ N.size (n+2) F≤G := by
    rw [NativeLateMainUnmarkedProxy.rawMean F pos]
    exact (mul_le_mul_of_nonneg_left ineq pos.le).trans (mul_le_of_le_one_left G0 up)
  by_cases h : X.Nonempty
  · have sv : 0<S := (square h).1
    have sq : finiteMean N.size σ E (fun x=>|U x/S-1|^2)≤3*(error N)^2 := (square h).2
    have tip : finiteMean N.size σ E (fun x=>|U x/S-1|^order N)≤3*(error N)^order N :=
      ((tape (order N) le_rfl).2.2 h).2
    have t := markov E ((by decide : 0<64).trans_le size.1) (NativeLateMainRootTape.sigmaPos k size.1) pos.le S sv U _ tip
    have b := mul_le_mul_of_nonneg_left prices (by norm_num : (0:ℝ)≤3/2)
    have bound : (64:ℝ)^order N*(3*(error N)^order N)≤3*(D N)^(-7*B N) := by linarith only [b]
    refine ⟨raw (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) (t.trans bound),?_⟩
    have h := NativeRoutedMomentTools.scaleSquare E S sv U _ sq
    have G0 : 0≤3*(error N)^2*S^2:=mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    exact raw G0 h
  · have hz : X=∅ := not_nonempty_iff_eq_empty.mp h
    have z : S=0 := by change (∑v∈X,_)=0;rw [hz,sum_empty]
    have u (x : Fin (n+2)→ℤ) : U x=0 := by change (∑v∈X,_)=0;rw [hz,sum_empty]
    have e : (fun x=>fails S (U x))=(fun _=>0) := by funext x;simp [z,u,fails]
    have zero : FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun _=>0)=0 := by
      have h := FifthOwnFieldCount.meanScale σ N.size (n+2) 0 (fun _=>1)
      simpa only [zero_mul] using h
    refine ⟨?_,?_⟩
    · rw [e,zero]
      exact mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
    · simp only [z,u,sub_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
      exact zero.le
end NativeLateMainFixedProxy
