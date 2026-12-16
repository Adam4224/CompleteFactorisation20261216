module

public import MainPrivateEpochProbability

@[expose] public section

/-! Astra 6.2. Original finite measures before and after the row quota,
with a post-quota coin space indexed by the realized pre-quota tape. -/
noncomputable section
namespace MainPrivateThreeWayAverage
open Finset MainRoutedSchedule MainPrivateScreenReports MainPrivateScreenScan
open MainPrivateStoppedDriver MainPrivateObservedLedger MainPrivateStoppedClassLaw
open MainPrivateJointSign MainPrivateEpochSuccess MainPrivatePostQuota MainPrivateEpochProbability
open MainPrivateSharedDraw
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open KalaiAdaptiveTranscript RamifiedTranslation
open scoped Classical BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000
attribute [local irreducible] printedRaw printedCounter
variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem good_mass {k : ℕ} (hK : cap (u*v)≤2^k) (S : Finset (Reduced (u*v))) :
    1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ) ≤ singleMass hK (GoodShared S) := by
  let pos := positive (u:=u) (v:=v)
  letI := MainFivePrivateClasses.quadraticDomain pos
  letI := finiteClasses pos
  have size : (MainPrivateSharedClass.torsion (G (u*v))).card = MainPrivateGenusLimit.squareMapCard (u*v) := by
    rw [MainPrivateGenusLimit.squareMapCard_eq pos,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun x : G (u*v) => x^2=1)).symm
  change _ ≤ singleMass hK (fun c : Classes u v => classEquiv.symm c∈good pos S)
  rw [mass_reduced,←size]
  exact (joint pos hK S).1

variable {FieldIndex Aux B Payload : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]
variable {Pre : Type*} [Fintype Pre] {Coin : Pre→Type*} [∀ a,Fintype (Coin a)]

theorem averaged {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v))
    (S : Finset (Reduced (u*v))) (pages : ℕ) (tapes : Pre→PublicTapes u v Payload)
    (post : ∀ a, Coin a → Continuation (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux) (B:=B)
      (K:=K) (Atom:=Atom) (Probe:=Probe) (printedRaw (u*v)))
    (w : Pre→ℝ) (vW : ∀ a,Coin a→ℝ)
    (wn : ∀ a,0≤w a) (w1 : (∑ a,w a)=1)
    (vn : ∀ a z,0≤vW a z) (v1 : ∀ a,(∑ z,vW a z)=1)
    (δ ε q : ℝ) (valid : 0≤1-(δ+ε)) (q0 : 0≤q) (q1 : q≤1)
    (bounds : ∀ (j : Fin 5) p,Tagged (u*v) j p → p≤cutoff (u*v) j)
    (native : ∀ I,GoodShared S I → ((printedCaps (u*v) pages).rows:ℝ)<slotsMean hK S I ∧
      rowDebit hK S I (printedCaps (u*v) pages).rows+((∑ j,windowDebit hK I j)+launchDebit hK I)≤δ)
    (preRate : ∀ I,GoodShared S I →
      (∑ a,w a*physicalEventMass hK (fun t : Fin (printedRaw (u*v))→Classes u v =>
        ¬MainPrivateQuotaRun.GoodTape (tapes a) (covered S) (endpointClasses I t) []))≤ε)
    (postRate : ∀ I,GoodShared S I → ∀ a (t : Fin (printedRaw (u*v))→Classes u v),
      let L := recorded _ (printedCaps (u*v) pages) (tapes a) I (endpointClasses I t)
      L.result=.rows → q≤∑ z,if ReplySuccess (post a z L) then vW a z else 0) :
    (1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ))*((1-(δ+ε))*q/2) ≤
      ∑ a,w a*(∑ z,vW a z*physicalEventMass hK (fun t : Fin (printedRaw (u*v)+1)→Classes u v =>
        (execute (post a z) (printedCaps (u*v) pages) (tapes a) (t 0) (fun i=>t i.succ)).isSome)) := by
  let man := printedCaps (u*v) pages
  let E := Fin (printedRaw (u*v)) → Classes u v
  let V (a : Pre) (z : Coin a) (I : Classes u v) := physicalEventMass hK
    (fun t : E => (execute (post a z) man (tapes a) I t).isSome)
  let F (a : Pre) (I : Classes u v) := physicalEventMass hK
    (fun t : E => ¬MainPrivateQuotaRun.GoodTape (tapes a) (covered S) (endpointClasses I t) [])
  let T := (1-(δ+ε))*q/2
  have posT : 0≤T := div_nonneg (mul_nonneg valid q0) (by norm_num)
  have per (I : Classes u v) (good : GoodShared S I) : T ≤ ∑ a,w a*(∑ z,vW a z*V a z I) := by
    have point (a) : q*(1-(δ+F a I))/2 ≤ ∑ z,vW a z*V a z I := by
      have rate := quota hK S pages (tapes a) I bounds (native I good).1
      have debit := add_le_add_left (native I good).2 (F a I)
      have reach := (sub_le_sub_left debit 1).trans rate
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left reach q0) (by norm_num)).trans
        (fresh_post (post a) (vW a) (vn a) (v1 a) man (tapes a) hK cop I q q1 (postRate I good a))
    have weighted := sum_le_sum (s:=Finset.univ) (fun a _=>mul_le_mul_of_nonneg_left (point a) (wn a))
    have eq : (∑ a,w a*(q*(1-(δ+F a I))/2)) = q*((1-δ)-(∑ a,w a*F a I))/2 := by
      calc
        _ = ∑ a,(q*(w a*(1-δ)-w a*F a I))/2 := by
          apply sum_congr rfl
          intro a _
          ring
        _ = _ := by rw [←sum_div,←mul_sum,sum_sub_distrib,←sum_mul,w1,one_mul]
    rw [eq] at weighted
    have sub : 1-(δ+ε)≤(1-δ)-(∑ a,w a*F a I) := by linarith only [preRate I good]
    have lo := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sub q0) (by norm_num : (0:ℝ)≤2)
    rw [mul_comm q (1-(δ+ε))] at lo
    exact lo.trans weighted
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
      physicalEventMass hK (fun t : Fin (printedRaw (u*v)+1)→Classes u v =>
        (execute (post a z) man (tapes a) (t 0) (fun i=>t i.succ)).isSome) =
      ∑ I : Classes u v,pointWeight hK I*V a z I :=
    original_joint hK (fun I t => (execute (post a z) man (tapes a) I t).isSome)
  change _ ≤ ∑ a,w a*(∑ z,vW a z*physicalEventMass hK (fun t : Fin (printedRaw (u*v)+1)→Classes u v =>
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

end MainPrivateThreeWayAverage
