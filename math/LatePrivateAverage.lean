module

public import MainPrivateThreeWayAverage

@[expose] public section

/-! Astra 6.2. Combine the actual raw cap, counter ledger and shared-class distribution with fresh coins for the public continuation reached by the private epoch. -/
noncomputable section
namespace LatePrivateAverage
open Finset MainRoutedSchedule MainPrivateScreenReports MainPrivateScreenScan
open MainPrivateStoppedDriver MainPrivateObservedLedger MainPrivateStoppedClassLaw
open MainPrivateJointSign MainPrivateEpochSuccess MainPrivatePostQuota MainPrivateEpochProbability
open MainPrivateSharedDraw
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open KalaiAdaptiveTranscript RamifiedTranslation
open scoped Classical BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000
open MainPrivateThreeWayAverage (good_mass)
open MainPrivateQuotaRun (profitable)
set_option synthInstance.maxSize 4096
variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

variable {FieldIndex Aux B Payload : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]
variable {Pre : Type*} [Fintype Pre] {Coin : Pre→Type*} [∀ a,Fintype (Coin a)]

theorem fromReached {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v))
    (S : Finset (Reduced (u*v))) (raw : ℕ) (man : Caps) (tapes : Pre→PublicTapes u v Payload)
    (post : ∀ a, Coin a → Continuation (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux) (B:=B)
      (K:=K) (Atom:=Atom) (Probe:=Probe) raw)
    (w : Pre→ℝ) (vW : ∀ a,Coin a→ℝ)
    (wn : ∀ a,0≤w a)
    (vn : ∀ a z,0≤vW a z) (v1 : ∀ a,(∑ z,vW a z)=1)
    (p q : ℝ) (p0 : 0≤p) (q0 : 0≤q) (q1 : q≤1)
    (reached : ∀ I,GoodShared S I → p≤∑ a,w a*physicalEventMass hK
      (fun t : Fin raw→Classes u v=>profitable (recorded raw man (tapes a) I (endpointClasses I t)).result))
    (postRate : ∀ I,GoodShared S I → ∀ a (t : Fin raw→Classes u v),
      let L := recorded _ man (tapes a) I (endpointClasses I t)
      L.result=.rows → q≤∑ z,if ReplySuccess (post a z L) then vW a z else 0) :
    (1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ))*(p*q/2) ≤
      ∑ a,w a*(∑ z,vW a z*physicalEventMass hK (fun t : Fin (raw+1)→Classes u v =>
        (execute (post a z) man (tapes a) (t 0) (fun i=>t i.succ)).isSome)) := by
  let E := Fin raw → Classes u v
  let V (a : Pre) (z : Coin a) (I : Classes u v) := physicalEventMass hK
    (fun t : E => (execute (post a z) man (tapes a) I t).isSome)
  let hit (I : Classes u v) (a : Pre) := physicalEventMass hK
    (fun t : E=>profitable (recorded raw man (tapes a) I (endpointClasses I t)).result)
  let T:=p*q/2
  have posT : 0≤T := div_nonneg (mul_nonneg p0 q0) (by norm_num)
  have per (I : Classes u v) (good : GoodShared S I) : T ≤ ∑ a,w a*(∑ z,vW a z*V a z I) := by
    have point (a : Pre) : q*hit I a/2≤∑z,vW a z*V a z I :=
      fresh_post (post a) (vW a) (vn a) (v1 a) man (tapes a) hK cop I q q1 (postRate I good a)
    have moved : (∑a,w a*(q*hit I a/2))=q*(∑a,w a*hit I a)/2 := by
      rw [mul_sum,sum_div]
      apply sum_congr rfl
      intro a _
      ring
    have total:=sum_le_sum (s:=univ) (fun a _=>mul_le_mul_of_nonneg_left (point a) (wn a))
    rw [moved] at total
    have r : p≤∑a,w a*hit I a := reached I good
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right r q0) (by norm_num : (0:ℝ)≤2)).trans
      (by simpa only [mul_comm q (∑a,w a*hit I a)] using total)
  have allI : T*singleMass hK (GoodShared S) ≤
      ∑ I : Classes u v, pointWeight hK I*(∑ a,w a*(∑ z,vW a z*V a z I)) := by
    unfold singleMass
    rw [mul_sum]
    apply sum_le_sum
    intro I _
    by_cases h : GoodShared S I
    · simp only [if_pos h]
      change T*pointWeight hK I≤_
      rw [mul_comm T]
      exact mul_le_mul_of_nonneg_left (per I h) (pointWeight_nonneg hK I)
    · simp only [if_neg h,mul_zero]
      exact mul_nonneg (pointWeight_nonneg hK I) (sum_nonneg (fun a _=>mul_nonneg (wn a)
        (sum_nonneg (fun z _=>mul_nonneg (vn a z) (mass_nonneg hK _)))))
  have order (a : Pre) (z : Coin a) :
      physicalEventMass hK (fun t : Fin (raw+1)→Classes u v =>
        (execute (post a z) man (tapes a) (t 0) (fun i=>t i.succ)).isSome) =
      ∑ I : Classes u v,pointWeight hK I*V a z I :=
    original_joint hK (fun I t => (execute (post a z) man (tapes a) I t).isSome)
  change _ ≤ ∑ a,w a*(∑ z,vW a z*physicalEventMass hK (fun t : Fin (raw+1)→Classes u v =>
    (execute (post a z) man (tapes a) (t 0) (fun i=>t i.succ)).isSome))
  refine (mul_le_mul_of_nonneg_right (good_mass hK S) posT).trans ?_
  rw [mul_comm (singleMass hK (GoodShared S))]
  apply allI.trans
  simp_rw [order,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro I _
  simp only [V]
  exact le_of_eq (by ring)

theorem averaged {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v))
    (S : Finset (Reduced (u*v))) (raw : ℕ) (man : Caps) (tapes : Pre→PublicTapes u v Payload)
    (post : ∀ a, Coin a → Continuation (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux) (B:=B)
      (K:=K) (Atom:=Atom) (Probe:=Probe) raw)
    (w : Pre→ℝ) (vW : ∀ a,Coin a→ℝ)
    (wn : ∀ a,0≤w a) (w1 : (∑ a,w a)=1)
    (vn : ∀ a z,0≤vW a z) (v1 : ∀ a,(∑ z,vW a z)=1)
    (δ ε q : ℝ) (valid : 0≤1-(δ+ε)) (q0 : 0≤q) (q1 : q≤1)
    (native : ∀ I,GoodShared S I → ∀ a,
      1-(δ+physicalEventMass hK (fun t : Fin raw→Classes u v =>
        ¬MainPrivateQuotaRun.GoodTape (tapes a) (covered S) (endpointClasses I t) [])) ≤
        physicalEventMass hK (fun t=>profitable (recorded raw man (tapes a) I (endpointClasses I t)).result))
    (preRate : ∀ I,GoodShared S I →
      (∑ a,w a*physicalEventMass hK (fun t : Fin raw→Classes u v =>
        ¬MainPrivateQuotaRun.GoodTape (tapes a) (covered S) (endpointClasses I t) []))≤ε)
    (postRate : ∀ I,GoodShared S I → ∀ a (t : Fin raw→Classes u v),
      let L := recorded _ man (tapes a) I (endpointClasses I t)
      L.result=.rows → q≤∑ z,if ReplySuccess (post a z L) then vW a z else 0) :
    (1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ))*((1-(δ+ε))*q/2) ≤
      ∑ a,w a*(∑ z,vW a z*physicalEventMass hK (fun t : Fin (raw+1)→Classes u v =>
        (execute (post a z) man (tapes a) (t 0) (fun i=>t i.succ)).isSome)) := by
  apply fromReached hK cop S raw man tapes post w vW wn vn v1 (1-(δ+ε)) q valid q0 q1 _ postRate
  intro I good
  let F (a : Pre):=physicalEventMass hK (fun t : Fin raw→Classes u v=>
    ¬MainPrivateQuotaRun.GoodTape (tapes a) (covered S) (endpointClasses I t) [])
  have h:=sum_le_sum (s:=univ) (fun a _=>mul_le_mul_of_nonneg_left (native I good a) (wn a))
  have moved : (∑a,w a*(1-(δ+F a)))=1-δ-(∑a,w a*F a) := by
    calc
      _=∑a,(w a*(1-δ)-w a*F a) := by apply sum_congr rfl;intro a _;ring
      _=_ := by rw [sum_sub_distrib,←sum_mul,w1,one_mul]
  have left : 1-(δ+ε)≤∑a,w a*(1-(δ+F a)) := by rw [moved];linarith only [preRate I good]
  exact left.trans h

end LatePrivateAverage
set_option linter.hashCommand false in
#print axioms LatePrivateAverage.averaged
