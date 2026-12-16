module

public import LateInternalCalibration
public import LateInternalDenominatorSpread
public import PrintedMainWeightScale

@[expose] public section

/-! Astra 6.2. The common physical envelope, positive true reference and
well-scaled denominator weights of the varying main internal count. -/
noncomputable section
namespace LateInternalReferenceBudget

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile
open LateInternalBandReference (weight weakMask)
open LateInternalDenominator (edge)
open NativeLateMainDenominator (outer pointRadius)
open AuxiliaryOuterReferences (Site)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open scoped Classical Topology BigOperators
set_option maxHeartbeats 8800000
set_option maxRecDepth 21000

def K : ℝ := exp 161

theorem Kp : 0<K := exp_pos _
theorem K1 : 1≤K := one_le_exp_iff.mpr (by norm_num)

def scale (k N e q : ℕ) (o : Request (cut k N e)) :=
  NativeWeightedPooledCentre.scale q (M N) (childNumerators q (y N) (M N) (width k N e))
    (childDenominatorsAt q (width k N e)) (weight k N e q o)

def anchor (k N e q : ℕ) (o : Request (cut k N e)) :=
  weight k N e q o (width k N e)

def ceiling (k N e q : ℕ) (o : Request (cut k N e)) :=
  2*K*anchor k N e q o

def normalized (k N e q : ℕ) (o : Request (cut k N e)) (b : ℕ) :=
  weight k N e q o b/(K*anchor k N e q o)

theorem selected (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k)
    (e₀ : ℕ→ℕ) (eligibleAt : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q : ℕ) (o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0),
      q.Prime → 2^lower k N≤q → q≤2^e₀ N →
      let e:=e₀ N
      let V:=width k N e
      let m:=childReference q (y N) (M N) V
      let v:=scale k N e q o.ask
      let b:=ceiling k N e q o.ask
      0<anchor k N e q o.ask ∧ 0<v ∧ exp ((4/1000:ℝ)*H N)≤m*b ∧
      m*b≤2*K^2*v ∧
      (∀u∈childDenominatorsAt q V,1/K^2≤normalized k N e q o.ask u ∧ normalized k N e q o.ask u≤1) ∧
      ∀v : Site (M N) V,ref o.ask ⌊outer k N q v.h v.b v.t⌋₊ v.h≤b := by
  have valid := LateInternalCalibration.actual rh grh late e₀ eligibleAt
  filter_upwards [valid.bandFloor 0 ω (by norm_num) ω0,eligibleAt,
    LateInternalDenominatorSpread.across rh late ω ω0,LateInternalBandReference.siteSharp late rh grh ω 1 ω0 (by norm_num),
    LateInternalRational.referenceFloor late rh,LateInternalProfile.actual late,integers late,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N floor good cross site rfloor geo costs many
  intro q o qp qlo qhi e V m v b
  let c:=anchor k N e q o.ask
  have step := (geo e good).1
  have Mp : 0<M N := (by decide : 0<32).trans_le many.1
  have Vp : 0<V := Nat.pow_pos (by decide)
  let make (b : ℕ) (lo : (V:ℝ)/2≤b) (hi : b≤V) : Site (M N) V :=
    ⟨M N*V,b,0,Nat.mul_pos Mp Vp,
      (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num : (1:ℝ)≤8)).trans_eq
        (Nat.cast_mul _ _).symm,le_rfl,lo,hi,le_rfl,zero_le_one⟩
  let C:=make V (div_le_self (Nat.cast_nonneg _) (by norm_num)) le_rfl
  have floorC := floor q C.h C.b C.t (edge k N e q V) o qp.pos qhi C.pos C.low C.high
    C.left C.right C.t0 C.t1 (by
      rw [rpow_zero,mul_one]
      exact div_le_self (by unfold PhysicalPairedVolume.extent; positivity) (by norm_num)) le_rfl
  have cpow : exp (-(966/1000:ℝ)*H N)≤c := floorC.2.trans (weakMask _ _ _)
  have cp : 0<c := (exp_pos _).trans_le cpow
  have mpower := rfloor e q good.1 good.2 qp qlo qhi
  have mp : 0<m := (exp_pos _).trans_le mpower
  have monotone (v w : Site (M N) V) : weight k N e q o.ask w.b≤K*weight k N e q o.ask v.b :=
    cross e q v w o good.1 good.2 step qp.pos qhi
  have uniform (u : ℕ) (hu : u∈childDenominatorsAt q V) :
      c≤K*weight k N e q o.ask u ∧ weight k N e q o.ask u≤K*c := by
    have v := (mem_filter.mp hu).1
    have bL : (V:ℝ)/2≤u := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by exact_mod_cast (show V≤u*2 by have d:=(denominatorData v).2.1;omega))
    let U:=make u bL (denominatorLe v)
    exact ⟨monotone U C,monotone C U⟩
  have wl (u : ℕ) (hu : u∈childDenominatorsAt q V) : c/K≤weight k N e q o.ask u :=
    (div_le_iff₀ Kp).mpr ((uniform u hu).1.trans_eq (mul_comm _ _))
  have al : (c/K)*m≤v :=
    PrintedMainWeightScale.scaleLower qp.pos Mp (div_nonneg cp.le Kp.le) _ wl
  have vp : 0<v := (mul_pos (div_pos cp Kp) mp).trans_le al
  have pow : exp ((4/1000:ℝ)*H N)≤m*b := by
    have w := mul_le_mul mpower cpow (exp_pos _).le mp.le
    rw [←exp_add] at w
    have eq : (97/100:ℝ)*H N + -(966/1000:ℝ)*H N = (4/1000:ℝ)*H N := by ring
    rw [eq] at w
    have w1 : 1≤2*K := K1.trans (le_mul_of_one_le_left Kp.le (by norm_num))
    exact w.trans ((le_mul_of_one_le_left (mul_nonneg mp.le cp.le) w1).trans_eq
      (by change 2*K*(m*c)=m*(2*K*c); ring))
  have price : m*b≤2*K^2*v := by
    have h := mul_le_mul_of_nonneg_left al (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg K))
    have eq : 2*K^2*(c/K*m)=m*b := by
      change 2*K^2*(c/K*m)=m*(2*K*c)
      field_simp [Kp.ne']
    exact eq ▸ h
  refine ⟨cp,vp,pow,price,?_,?_⟩
  · intro u hu
    change 1/K^2≤weight k N e q o.ask u/(K*c) ∧ weight k N e q o.ask u/(K*c)≤1
    have pc := mul_pos Kp cp
    refine ⟨(le_div_iff₀ pc).mpr ((show (1/K^2)*(K*c)=c/K by field_simp [Kp.ne'] <;> ring).le.trans (wl u hu)),
      (div_le_one pc).mpr (uniform u hu).2⟩
  · intro u
    have kfit : 1≤2*V^2 := Nat.mul_pos (by decide : (0:ℕ)<2) (Nat.pow_pos Vp)
    have hn := (costs e good u.h 1 1 u.pos u.high (by decide) kfit (by decide) (Nat.pow_pos (by decide))).1
    have h := site e q u o good.1 good.2 step qp.pos qhi hn
    rw [one_mul] at h
    let B := weight k N e q o.ask u.b
    change |ref o.ask ⌊outer k N q u.h u.b u.t⌋₊ u.h-B|≤B at h
    have HB : ref o.ask ⌊outer k N q u.h u.b u.t⌋₊ u.h≤2*B := by linarith only [(abs_le.mp h).2]
    exact HB.trans ((mul_le_mul_of_nonneg_left (monotone C u) (by norm_num)).trans_eq
      (by change 2*(K*c)=2*K*c; rw [mul_assoc]))

end LateInternalReferenceBudget
#print axioms LateInternalReferenceBudget.selected
