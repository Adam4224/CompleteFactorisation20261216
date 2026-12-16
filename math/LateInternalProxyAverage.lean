module

public import LateInternalProxyMoment
public import LateInternalReferenceBudget
public import LateInternalPopulation
public import MainGlobalCountMoment

@[expose] public section

/-! Astra 6.2. Integration of the native scalar proxy on the original
finite affine tape at a varying main internal parent. -/
noncomputable section
namespace LateInternalProxyAverage

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open LateInternalProxyMoment (density proxy)
open OriginalMainCalibration (Mode)
open FifthIncomingPublic (BaseFamily)
open OriginalSignedRootTape (finiteMean finiteMass)
open PhysicalPointTest (Request)
open OriginalMainProxyConcentration (error order)
open FifthChildAlgebra (pointData PointData)
open MainInternalRationalMoment (boxCount)
open FifthChildRationalGrid (markedMean markedMono markedScale)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 14000000
set_option maxRecDepth 21000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def siteSum {q : ℕ} (k N e : ℕ) (o : Request (cut k N e)) (Q r : ℕ) (s : ZMod q) :=
  ∑v∈childBox q (y N) (M N) (width k N e) Q r s,density k N q Q r o v

def proxySum {n q : ℕ} (k N e : ℕ) (o : Request (cut k N e)) (f : FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) :=
  ∑v∈childBox q (y N) (M N) (width k N e) Q r s,proxy k N q Q r o f v x

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N →
      ∀q : Incoming k N,q.val≤2^e₀ N →
      ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,
      ∀{B₂ : Polynomial (ZMod 2)} (A : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let m := childReference q.val (y N) (M N) (width k N (e₀ N))
      let b := LateInternalReferenceBudget.ceiling k N (e₀ N) q.val o.ask
      let f := A.form
      FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) (M N) f
        (fun Q r (s : ZMod q.val) xs =>
          (proxySum k N (e₀ N) o.ask (f Q r) Q r s (PhysicalFiniteSampler.decode (n+2) xs)-
            siteSum k N (e₀ N) o.ask Q r s)^2)≤66*(error N)^2*(m*b)^2 := by
  filter_upwards [LateInternalProxyMoment.rooted late e₀ fit rh grh ω ω0,
    LateInternalPopulation.rationalPrices late rh grh,
    LateInternalReferenceBudget.selected rh grh late e₀ fit ω ω0,fit] with N point rational reserve good
  intro n dn q qhi o B₂ A large m b f
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let σ := sigma k N
  let V := width k N (e₀ N)
  let E := fun Q r (s : ZMod q.val)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let J := fun Q r (s : ZMod q.val)=>childBox q.val (y N) (M N) V Q r s
  let F := fun Q r (s : ZMod q.val) (x : Fin (n+2)→ℤ) =>
    (proxySum k N (e₀ N) o.ask (f Q r) Q r s x-siteSum k N (e₀ N) o.ask Q r s)^2
  let W := fun Q r s => (q.val:ℝ)*finiteMass N.size σ (E Q r s)
  let ξ := 2*(error N)^2
  have ξ0 : 0≤ξ := mul_nonneg (by norm_num) (sq_nonneg _)
  obtain ⟨pr,qlo,_⟩ := incomingData q
  have refs := reserve q.val o pr qlo.le qhi
  have ord : 2≤order N := by
    unfold order B
    have ceil := Nat.le_ceil (1000*(10+(N.size.size:ℝ))^3)
    have b0 : (0:ℝ)≤N.size.size := Nat.cast_nonneg _
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10)
      (by linarith only [b0] : (10:ℝ)≤10+(N.size.size:ℝ)) 3
    norm_num at a
    have lower : (2:ℝ)≤(⌈1000*(10+(N.size.size:ℝ))^3⌉₊:ℝ) := by linarith only [a,ceil]
    exact_mod_cast lower
  have per (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q.val) (hs : admissible q.val Q r s) :
      0<finiteMass N.size σ (E Q r s) ∧ W Q r s≤3 ∧
      finiteMean N.size σ (E Q r s) (F Q r s)≤ξ*b^2*((J Q r s).card:ℝ)^2 := by
    have Sdata (v : ℕ×ℕ) (hv : v∈J Q r s) : PointData q.val (y N) (M N) V Q r s v :=
      pointData s hQ hr hv
    obtain ⟨mass,massU,localBound⟩ := point n (y N) Q r dn q qhi hQ hr B₂ A s hs o 2 ord (J Q r s) Sdata
    refine ⟨mass,massU,?_⟩
    by_cases emp : (J Q r s).Nonempty
    · obtain ⟨S0,accuracy⟩ := localBound emp
      let S := siteSum k N (e₀ N) o.ask Q r s
      change 0<S at S0
      have ae : finiteMean N.size σ (E Q r s)
          (fun x=>|proxySum k N (e₀ N) o.ask (f Q r) Q r s x/S-1|^2)≤ξ := accuracy
      have eq (x : Fin (n+2)→ℤ) :
          (proxySum k N (e₀ N) o.ask (f Q r) Q r s x-S)^2=
            S^2*|proxySum k N (e₀ N) o.ask (f Q r) Q r s x/S-1|^2 := by
        rw [sq_abs]
        field_simp [S0.ne']
      have Sb : S≤b*((J Q r s).card:ℝ) := by
        calc
          _ ≤ ∑_v∈J Q r s,b := sum_le_sum (fun v hv =>
            refs.2.2.2.2.2 (AuxiliaryEnvelopeAtPoint.site (Sdata v hv)))
          _ = _ := by simp [mul_comm]
      change finiteMean N.size σ (E Q r s)
        (fun x=>(proxySum k N (e₀ N) o.ask (f Q r) Q r s x-S)^2)≤_
      simp_rw [eq]
      rw [OriginalMainProxyMoment.rootMeanScale]
      calc
        _ ≤ S^2*ξ := mul_le_mul_of_nonneg_left ae (sq_nonneg _)
        _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ S0.le Sb 2) ξ0).trans_eq (by ring)
    · have blank : J Q r s=∅ := Finset.not_nonempty_iff_eq_empty.mp emp
      have empty : childBox q.val (y N) (M N) (width k N (e₀ N)) Q r s=∅ := blank
      simp only [F,proxySum,siteSum,empty,sum_empty,sub_zero,zero_pow (by decide : 2≠0)]
      have mass' : 0<finiteMass N.size σ (E Q r s) := mass
      rw [OriginalUniformBandMix.rootMeanConst _ mass']
      simp only [blank,card_empty,Nat.cast_zero,zero_pow (by decide : 2≠0),mul_zero,le_refl]
  have contact (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q.val) (hs : admissible q.val Q r s) : 0<finiteMass N.size σ (E Q r s) :=
    (per Q hQ r hr s hs).1
  change FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) (M N) f
    (fun Q r s xs=> F Q r s (PhysicalFiniteSampler.decode (n+2) xs))≤_
  rw [NativeLateMainRootTape.publicTape large f F,←OriginalMainLocalCount.sameTape E F contact]
  let count := boxCount q.val (y N) (M N) V
  have all := markedMono q.val (M N)
    (fun Q r s=>W Q r s*finiteMean N.size σ (E Q r s) (F Q r s))
    (fun Q r s=>(3*(ξ*b^2))*(count Q r s)^2)
    (fun Q hQ r hr s hs=>by
      have v := per Q hQ r hr s hs
      have w0 : 0≤W Q r s := mul_nonneg (Nat.cast_nonneg _) v.1.le
      have p0 : 0≤ξ*b^2*(count Q r s)^2 := mul_nonneg (mul_nonneg ξ0 (sq_nonneg _)) (sq_nonneg _)
      change W Q r s*finiteMean N.size σ (E Q r s) (F Q r s)≤3*(ξ*b^2)*(count Q r s)^2
      rw [mul_comm (W Q r s)]
      exact (mul_le_mul v.2.2 v.2.1 w0 p0).trans_eq (by dsimp only [count,boxCount,J]; ring))
  rw [markedScale] at all
  have total := (rational (e₀ N) q.val good.1 good.2 pr qlo.le qhi).2.1
  exact all.trans ((mul_le_mul_of_nonneg_left total
    (mul_nonneg (by norm_num) (mul_nonneg ξ0 (sq_nonneg b)))).trans_eq (by dsimp only [ξ];ring))

end LateInternalProxyAverage
#print axioms LateInternalProxyAverage.original
