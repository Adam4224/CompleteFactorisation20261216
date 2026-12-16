module

public import LateInternalSufficient
public import LateInternalCountError
public import LateInternalProxyTail
public import NativeLateMainFibre
public import FiniteRealizedTail
public import NativeRoutedRelativeEnergy
import all LateInternalCountError

@[expose] public section

/-! Astra 6.2. Third-mean tail at a genuine sufficient internal root fibre,
on the actual completed finite coefficient law. -/
noncomputable section
namespace LateInternalTailAtFibre
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming
open LateInternalGeometry LateInternalProfile
open LateInternalReferenceBudget (scale K Kp)
open LateInternalSufficient (selected)
open LateInternalProxyAverage (siteSum proxySum)
open LateInternalCountError (observed potential hits)
open private parts from LateInternalCountError
open NativeLateMainFibre (original decoded wordOnSupport)
open OriginalMainProxyConcentration (error order)
open FifthChildAlgebra (PointData pointData)
open OriginalSignedRootTape (finiteMass)
open OriginalFieldLaw FiniteExpectation
open OriginalMainCalibration (Mode)
open PhysicalPointTest (Request)
open FifthIncomingPublic (BaseFamily)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def remainder {q n : ℕ} (k N e : ℕ) (o : Request (cut k N e))
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) : ℝ :=
  ∑v∈childBox q (y N) (M N) (width k N e) Q r s,
    LateInternalConditional.residualValue (q:=q) (Q:=Q) (r:=r) k N e o f v x

def residualPrice : ℝ := 8192*(8*K^2)^2

private theorem enoughProxy : ∀ᶠ N : ℕ in atTop,2*error N≤1/64 := by
  filter_upwards [NativeRoutedRelativeEnergy.small 4 ((1/64:ℝ)^2) (by norm_num),geometry] with N enough geo
  have d0 := zero_le_one.trans geo.1
  have eq : (error N)^2=(D N)^(-(1/2:ℝ)) := by
    unfold error
    rw [←rpow_natCast,←rpow_mul d0]
    norm_num
  have t : (2*error N)^2≤(1/64:ℝ)^2 := by
    rw [mul_pow,eq,show (2:ℝ)^2=4 by norm_num]
    exact enough
  exact ((le_sqrt (mul_nonneg (by norm_num) (rpow_nonneg d0 _)) (sq_nonneg (1/64:ℝ))).mpr t).trans_eq
    (sqrt_sq (by norm_num))

theorem selected (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N →
    ∀q : Incoming k N,q.val≤(2:ℕ)^e₀ N →
    ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,
    ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂),
    ∀(large : 64≤N.size) (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) → IsUnit (Q:ZMod N) →
    ∀s : ZMod q.val,admissible q.val Q r s →
    childReference q.val (y N) (M N) (width k N (e₀ N))/2≤
      ((childBox q.val (y N) (M N) (width k N (e₀ N)) Q r s).card:ℝ) →
    let e := e₀ N
    let f := base.form Q r
    let P := original k N Q r large f s
    let Z := observed k N e o.ask f Q r s
    let T := fun xs=>remainder k N e o.ask f Q r s (PhysicalFiniteSampler.decode (n+2) xs)
    let c := scale k N e q.val o.ask
    P.prob (fun xs=>FiniteRealizedTail.failure (1/3) (P.mean Z) (Z xs))≤
      2*(D N)^(-7*B N)+residualPrice*P.mean (fun xs=>(T xs/c)^2) := by
  filter_upwards [LateInternalProxyMoment.rooted late e₀ fit rh grh ω ω0,
    LateInternalSufficient.selected rh grh late e₀ fit ω ω0,
    LateInternalProxyTail.prices,enoughProxy,geometry,IntegerInputScales.schedule 2] with N prox slo long tight geo budget
  intro n deg q qc o B₂ base large Q r hQ hr unit s ad enough e f P Z T c
  let S := siteSum k N e o.ask Q r s
  let J := childBox q.val (y N) (M N) (width k N e) Q r s
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let U := fun xs=>proxySum k N e o.ask f Q r s (PhysicalFiniteSampler.decode (n+2) xs)
  have points (v : ℕ×ℕ) (hv : v∈J) : PointData q.val (y N) (M N) (width k N e) Q r s v :=
    pointData s hQ hr hv
  obtain ⟨cp,floor⟩ := slo q qc o Q r hQ hr s
  have a0 : 0<8*K^2 := mul_pos (by norm_num) (sq_pos_of_pos Kp)
  have low : c/(8*K^2)≤S := floor enough
  have Sp : 0<S := (div_pos cp a0).trans_le low
  have live : J.Nonempty := by
    by_contra z
    have emp : J=∅ := Finset.not_nonempty_iff_eq_empty.mp z
    have h : S=∑v∈J,LateInternalProxyMoment.density k N q.val Q r o.ask v := rfl
    rw [emp,sum_empty] at h
    exact Sp.ne' h
  have big : 1≤order N := by
    have h : 1000*B N≤(order N:ℝ) := Nat.le_ceil _
    have b : 1≤B N := budget.2.2.2.2.1
    exact Nat.one_le_cast.mp (by linarith only [h,b] : (1:ℝ)≤order N)
  have core := prox n (y N) Q r deg q qc hQ hr B₂ base s ad o (order N) le_rfl J points
  have ep : 0<finiteMass N.size (sigma k N) E := core.1
  have mom (j : ℕ) (hj : j≤order N) : P.mean (fun xs=>|U xs/S-1|^j)≤2*(error N)^j := by
    let a := fun x : Fin (n+2)→ℤ=>|(proxySum k N e o.ask f Q r s x)/S-1|^j
    change P.mean (fun xs=>a (PhysicalFiniteSampler.decode (n+2) xs))≤_
    rw [decoded large f s ep a]
    exact ((prox n (y N) Q r deg q qc hQ hr B₂ base s ad o j hj J points).2.2 live).2
  have first : P.mean (fun xs=>|U xs/S-1|)≤1/64 :=
    (by simpa only [pow_one] using mom 1 big : P.mean (fun xs=>|U xs/S-1|)≤2*error N).trans tight
  have tail : P.prob (fun xs=>S/64< |U xs-S|)≤2*(D N)^(-7*B N) := by
    have p := P.mono (g:=fun xs=>(800:ℝ)^order N*|U xs/S-1|^order N) (fun xs _=>by
      change (if S/64< |U xs-S| then (1:ℝ) else 0)≤_
      split
      · rename_i gap
        have near : (1/800:ℝ)≤|U xs/S-1| := by
          rw [show U xs/S-1=(U xs-S)/S by field_simp [Sp.ne'],abs_div,abs_of_pos Sp]
          exact (le_div_iff₀ Sp).mpr (by linarith only [gap,Sp])
        change 1≤(800:ℝ)^order N*|U xs/S-1|^order N
        rw [←mul_pow]
        simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1)
          (show (1:ℝ)≤800*|U xs/S-1| by linarith only [near]) (order N))
      · exact mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤800) _) (pow_nonneg (abs_nonneg _) _))
    rw [P.mean_scale] at p
    have cost := (mul_le_mul_of_nonneg_left (mom (order N) le_rfl) (pow_nonneg (by norm_num : (0:ℝ)≤800) _)).trans long
    have shrink := rpow_le_rpow_of_exponent_le geo.1 (show -125*B N≤ -7*B N by linarith only [budget.2.2.2.2.1])
    exact p.trans (cost.trans (mul_le_mul_of_nonneg_left shrink (by norm_num)))
  have identity (xs : List (Option ℤ)) (hxs : xs∈P.support) : Z xs=U xs+T xs := by
    obtain ⟨_,mark⟩ := wordOnSupport large f s ad ep hxs
    change observed k N e o.ask f Q r s xs=_
    rw [observed,if_pos unit,potential,if_neg mark.2.1,parts]
    exact add_comm _ _
  let R := fun xs=>U xs+T xs
  have meanR : P.mean Z=P.mean R := P.congr identity
  have failEq : P.prob (fun xs=>FiniteRealizedTail.failure (1/3) (P.mean Z) (Z xs))=
      P.prob (fun xs=>FiniteRealizedTail.failure (1/3) (P.mean R) (R xs)) := by
    rw [meanR]
    apply P.congr
    intro xs hxs
    change (if FiniteRealizedTail.failure (1/3) (P.mean R) (Z xs) then (1:ℝ) else 0)=
      (if FiniteRealizedTail.failure (1/3) (P.mean R) (R xs) then 1 else 0)
    rw [identity xs hxs]
  have num (xs : List (Option ℤ)) : (T xs/S)^2≤(8*K^2)^2*(T xs/c)^2 := by
    have a := div_le_div_of_nonneg_left (abs_nonneg (T xs)) (div_pos cp a0) low
    have eq : |T xs|/(c/(8*K^2))=(8*K^2)*(|T xs|/c) := by
      field_simp [cp.ne',Kp.ne'] <;> ring
    rw [eq] at a
    have w := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) Sp.le) a 2
    have eS : (|T xs|/S)^2=(T xs/S)^2 := by rw [div_pow,div_pow,sq_abs]
    have eD : (|T xs|/c)^2=(T xs/c)^2 := by rw [div_pow,div_pow,sq_abs]
    rw [eS,mul_pow,eD] at w
    exact w
  have b := P.mono (fun xs _=>num xs)
  rw [P.mean_scale] at b
  rw [failEq]
  apply (FiniteRealizedTail.centered P R U T Sp (fun _=>rfl) first).trans
  apply add_le_add tail
  unfold residualPrice
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by norm_num)
end LateInternalTailAtFibre
set_option linter.hashCommand false in
#print axioms LateInternalTailAtFibre.selected
