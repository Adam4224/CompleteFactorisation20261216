module

public import LateRecursiveWholeLevel
public import LateRecursiveRates
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. Uniform growth and error for a step of the literal, same-tape, limiting main recursion. -/
noncomputable section
namespace LateRecursiveContraction
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule LateInternalProfile LateInternalGeometry LateInternalPhysicalExchange
open NativeLateMainRootTape LateRecursiveAccounting LateRecursiveBandAssembly LateRecursiveWholeLevel
open MainPrivateGenusLimit (Rough)
open FifthIncomingPublic (BaseFamily markedMean)
open private markedZero from FifthIncomingPublic
open scoped Classical Topology BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

theorem nonneg {k N n : ℕ} (e : ℕ) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Bad k N) :
    0≤total e u f bad := by
  unfold total MainPrintedCapPartition.bandMass
  apply sum_nonneg
  intro p _
  by_cases hp:p∈NativeLateMainIncoming.pool k N
  · let q : NativeLateMainIncoming.Incoming k N:=⟨p,hp⟩
    letI : NeZero p := ⟨(NativeLateMainIncoming.incomingData q).1.ne_zero⟩
    simp only [label,dif_pos hp,MainPrintedDirectFailure.mass]
    apply div_nonneg _ (Nat.cast_nonneg p)
    apply (markedZero (q:=p) u (M N) f).symm.le.trans
    apply FifthIncomingPublic.orderedOnMarks
    intros
    split <;> norm_num
  · simp [label,hp]

theorem algebra {d m r a b c f h l v : ℝ} (d8 : 8≤d) (m0 : 0≤m) (r0 : 0≤r)
    (a1 : a≤d*r) (_b0 : 0≤b) (b1 : b≤d*r) (c0 : 0≤c) (c1 : c≤d*r)
    (f0 : 0≤f) (f1 : f≤d) (h0 : 0≤h) (h1 : h≤d^3)
    (l0 : 0≤l) (l1 : l≤d^3) (_v0 : 0≤v) (v1 : v≤d^3) :
    m+a+b*h+v*(f*d^23*(3*m+6*c*l))≤d^40*m+d^40*r := by
  have d1 : 1≤d := by linarith only [d8]
  have d0 := zero_le_one.trans d1
  have bh := mul_le_mul b1 h1 h0 (mul_nonneg d0 r0)
  have inner := add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left c1 (by norm_num : (0:ℝ)≤6)) l1 l0
    (mul_nonneg (by norm_num) (mul_nonneg d0 r0))) (3*m)
  have side := mul_le_mul_of_nonneg_right f1 (pow_nonneg d0 23)
  have i0 : 0≤3*m+6*c*l := add_nonneg (mul_nonneg (by norm_num) m0)
    (mul_nonneg (mul_nonneg (by norm_num) c0) l0)
  have main := mul_le_mul side inner i0 (mul_nonneg d0 (pow_nonneg d0 23))
  have full := mul_le_mul v1 main (mul_nonneg (mul_nonneg f0 (pow_nonneg d0 _)) i0)
    (pow_nonneg d0 3)
  have side1 : 1+3*d^27≤d^40 := by
    have h27:=one_le_pow₀ (n := 27) d1
    have h28 := mul_le_mul_of_nonneg_right d8 (pow_nonneg d0 27)
    calc
      _ ≤ d^28 := by nlinarith only [h27,h28]
      _ ≤ _ := pow_le_pow_right₀ d1 (by decide)
  have side2 : d+d^4+6*d^31≤d^40 := by
    have h1p : d≤d^31 := by simpa using (pow_le_pow_right₀ d1 (by decide : 1≤31))
    have h4p:=pow_le_pow_right₀ d1 (by decide : 4≤31)
    have h32:=mul_le_mul_of_nonneg_right d8 (pow_nonneg d0 31)
    calc
      _ ≤ d^32 := by nlinarith only [h1p,h4p,h32]
      _ ≤ _ := pow_le_pow_right₀ d1 (by decide)
  have result := add_le_add (mul_le_mul_of_nonneg_right side1 m0) (mul_le_mul_of_nonneg_right side2 r0)
  nlinarith only [a1,bh,full,result]

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀j : ℕ,let e:=levelBits k N (j+1)
    ∀[NeZero N],Odd N → Rough N → ∀n,n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(F : BaseFamily N n (M N) b) (large : 64≤N.size),0<envSize (M N) → ∀bad : Bad k N,
    let u:=originalSampler k N large
    total e u F.form (extend e large F.form bad)≤
      (D N)^40*total (cut k N e) u F.form bad+(D N)^(-(13/4:ℝ)*B N) := by
  filter_upwards [LateRecursiveWholeLevel.original late rh grh,LateRecursiveRates.original,logs,
    reserveReady late,LateInternalDepths.all late,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 160]
    with N whole bounds logsAt ready levels B160
  intro j e nz odd rough n dn b irr mon bd F large env bad u
  let d:=D N
  have d1 : 1≤d := by linarith only [bounds.1]
  have dp:=zero_lt_one.trans_le d1
  have step:=stepDrop late ready.1 (levels j).1 ready.2.1
  have etop : e≤topBits N := (levels j).2.trans ready.2.2.2.2.1
  have eLog:=logsAt e etop
  have cLog:=logsAt (cut k N e) (step.2.1.trans etop)
  have H0 (t : ℕ) : 0≤harmonicAt t := add_nonneg zero_le_one
    (log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_pow' _ 1)))
  have three : d^(3:ℝ)=d^3 := rpow_natCast d 3
  have twentythree : d^(23:ℝ)=d^23 := rpow_natCast d 23
  have vals := algebra bounds.1 (nonneg (cut k N e) u F.form bad) (rpow_nonneg dp.le _)
    bounds.2.2.1 (abs_nonneg _) bounds.2.2.2.1 (sqrt_nonneg _) bounds.2.2.2.2
    factorNonneg bounds.2.1 (H0 e) (eLog.2.trans_eq three) (H0 (cut k N e)) (cLog.2.trans_eq three)
    (Nat.cast_nonneg (e-cut k N e)) ((Nat.cast_le.mpr (Nat.sub_le e _)).trans (eLog.1.trans_eq three))
  have price : d^40*LateRecursiveRates.tail N≤d^(-(13/4:ℝ)*B N) := by
    rw [LateRecursiveRates.tail,show d^40=d^(40:ℝ) from (rpow_natCast d 40).symm,←rpow_add dp]
    exact rpow_le_rpow_of_exponent_le d1 (by linarith only [B160])
  have actual := whole j odd rough n dn irr mon bd F large env bad
  unfold inherited at actual
  rw [show (D N)^(23:ℝ)=_ from twentythree] at actual
  exact (actual.trans vals).trans (add_le_add_right price _)
end LateRecursiveContraction
set_option linter.hashCommand false in
#print axioms LateRecursiveContraction.original
