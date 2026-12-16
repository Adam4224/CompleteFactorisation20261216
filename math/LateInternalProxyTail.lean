module

public import LateInternalProxyAverage
public import PhysicalLateCountArithmetic

@[expose] public section

/-! Astra 6.2. The high-moment tail of the proxy relative to the sum
of all native site references, including empty root fibres. -/
noncomputable section
namespace LateInternalProxyTail

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open LateInternalProxyAverage (siteSum proxySum)
open OriginalMainCalibration (Mode)
open FifthIncomingPublic (BaseFamily)
open OriginalSignedRootTape (finiteMean finiteMass)
open OriginalMainProxyConcentration (error order)
open FifthChildAlgebra (pointData PointData)
open FifthChildRationalGrid (markedMean markedMono markedConst)
open PhysicalLateCountArithmetic (exceeds)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 15000000
set_option maxRecDepth 23000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem prices : ∀ᶠ N : ℕ in atTop,
    (800:ℝ)^order N*(2*(error N)^order N)≤2*(D N)^(-125*B N) := by
  filter_upwards [geometry,((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp Dtop).eventually_ge_atTop 800]
    with N geo wide
  have d := zero_lt_one.trans_le geo.1
  have kB : 1000*B N≤(order N:ℝ) := Nat.le_ceil _
  have power : 800*error N≤(D N)^(-(1/8:ℝ)) := by
    change (800:ℝ)≤(D N)^(1/8:ℝ) at wide
    have h := mul_le_mul_of_nonneg_right wide (rpow_nonneg d.le (-(1/4:ℝ)))
    change 800*error N≤_ at h
    rwa [←rpow_add d,show (1/8:ℝ)+ -(1/4:ℝ)= -(1/8:ℝ) by norm_num] at h
  have k := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤800) (rpow_nonneg d.le _)) power (order N)
  rw [←rpow_mul_natCast d.le] at k
  have v : (800*error N)^order N≤(D N)^(-125*B N) :=
    k.trans (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [kB]))
  calc
    _ = 2*(800*error N)^order N := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v (by norm_num)

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N →
      ∀q : Incoming k N,q.val≤2^e₀ N →
      ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,
      ∀{B₂ : Polynomial (ZMod 2)} (A : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let S := siteSum k N (e₀ N) o.ask (q:=q.val)
      let f := A.form
      let ν := FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) (M N) f (q:=q.val)
      ν (fun Q r (s : ZMod q.val) xs=>exceeds (S Q r s/800)
          (proxySum k N (e₀ N) o.ask (f Q r) Q r s (PhysicalFiniteSampler.decode (n+2) xs)-S Q r s))≤
        6*(D N)^(-125*B N) := by
  filter_upwards [LateInternalProxyMoment.rooted late e₀ fit rh grh ω ω0,
    prices,FifthIncomingPooledBudget.parentDenominatorLower rh,geometry] with N point paid many geo
  intro n dn q qc o B₂ A large S f ν
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let σ := sigma k N
  let V := width k N (e₀ N)
  let E := fun Q r (s : ZMod q.val)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let J := fun Q r (s : ZMod q.val)=>childBox q.val (y N) (M N) V Q r s
  let U := fun Q r (s : ZMod q.val) (x : Fin (n+2)→ℤ) => proxySum k N (e₀ N) o.ask (f Q r) Q r s x
  let F := fun Q r (s : ZMod q.val) (x : Fin (n+2)→ℤ) => exceeds (S Q r s/800) (U Q r s x-S Q r s)
  let W := fun Q r s => (q.val:ℝ)*finiteMass N.size σ (E Q r s)
  let price := 2*(D N)^(-125*B N)
  have price0 : 0≤price := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have sp := NativeLateMainRootTape.sigmaPos k large
  have per (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q.val) (hs : admissible q.val Q r s) :
      0<finiteMass N.size σ (E Q r s) ∧ W Q r s≤3 ∧ finiteMean N.size σ (E Q r s) (F Q r s)≤price := by
    have Sdata (v : ℕ×ℕ) (hv : v∈J Q r s) : PointData q.val (y N) (M N) V Q r s v :=
      pointData s hQ hr hv
    obtain ⟨mass,massU,localBound⟩ := point n (y N) Q r dn q qc hQ hr B₂ A s hs o (order N) le_rfl (J Q r s) Sdata
    refine ⟨mass,massU,?_⟩
    by_cases emp : (J Q r s).Nonempty
    · obtain ⟨S0,accuracy⟩ := localBound emp
      have Sp : 0<S Q r s := S0
      have ae : finiteMean N.size σ (E Q r s)
          (fun x=>|U Q r s x/S Q r s-1|^order N)≤2*(error N)^order N := accuracy
      have go (x : Fin (n+2)→ℤ) : F Q r s x≤(800:ℝ)^order N*|U Q r s x/S Q r s-1|^order N := by
        change exceeds (S Q r s/800) (U Q r s x-S Q r s)≤_
        unfold exceeds
        split
        · rename_i far
          have near : (1/800:ℝ)≤|U Q r s x/S Q r s-1| := by
            rw [show U Q r s x/S Q r s-1=(U Q r s x-S Q r s)/S Q r s by field_simp [Sp.ne'],
              abs_div,abs_of_pos Sp]
            exact (le_div_iff₀ Sp).mpr (by linarith only [far.le])
          rw [←mul_pow]
          simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1)
            (show (1:ℝ)≤800*|U Q r s x/S Q r s-1| by linarith only [near]) (order N))
        · exact mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤800) _) (pow_nonneg (abs_nonneg _) _)
      have l := OriginalUniformBandMix.rootMeanMono sp jp (E Q r s) mass.le go
      rw [OriginalMainProxyMoment.rootMeanScale] at l
      exact l.trans ((mul_le_mul_of_nonneg_left ae (pow_nonneg (by norm_num : (0:ℝ)≤800) _)).trans paid)
    · have empty : childBox q.val (y N) (M N) (width k N (e₀ N)) Q r s=∅ := Finset.not_nonempty_iff_eq_empty.mp emp
      simp only [F,U,S,siteSum,proxySum,empty,sum_empty,zero_div,sub_zero,abs_zero,lt_self_iff_false,if_false,exceeds]
      have mass' : 0<finiteMass N.size σ (E Q r s) := mass
      rw [OriginalUniformBandMix.rootMeanConst _ mass']
      exact price0
  have contact (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q.val) (hs : admissible q.val Q r s) : 0<finiteMass N.size σ (E Q r s) :=
    (per Q hQ r hr s hs).1
  change FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) (M N) f
    (fun Q r s xs=>F Q r s (PhysicalFiniteSampler.decode (n+2) xs))≤_
  rw [NativeLateMainRootTape.publicTape large f F,←OriginalMainLocalCount.sameTape E F contact]
  have all := markedMono q.val (M N)
    (fun Q r s=>W Q r s*finiteMean N.size σ (E Q r s) (F Q r s))
    (fun _ _ _=>3*price)
    (fun Q hQ r hr s hs=>by
      have v := per Q hQ r hr s hs
      have w0 : 0≤W Q r s := mul_nonneg (Nat.cast_nonneg _) v.1.le
      change W Q r s*finiteMean N.size σ (E Q r s) (F Q r s)≤3*price
      rw [mul_comm (W Q r s),mul_comm (3:ℝ)]
      exact mul_le_mul v.2.2 v.2.1 w0 price0)
  have c := markedConst q.val (M N) many.2.2.1 (mul_nonneg (by norm_num : (0:ℝ)≤3) price0)
  exact all.trans (c.trans (by change 3*(2*(D N)^(-125*B N))≤_; ring_nf; rfl))

end LateInternalProxyTail
#print axioms LateInternalProxyTail.original
