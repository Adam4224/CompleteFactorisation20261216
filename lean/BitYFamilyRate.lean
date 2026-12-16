module

public import BitYFamilyEstimate

@[expose] public section

/-! The physical visit estimate for all slots, on every finite comparison word.
The parameters C,p bound the address, D,q bound each report, and L,j bound
the four projections from the initialized tables. -/
namespace BitYFamily
open BitYProbe BitYProbeCount BitYCost BitXCode
open Filter IntegerInputScales
open BitProbePaidCursor (fieldCap)
open LateOpenedFamilyBudget (levels)
open LateOpenedFieldColumns (Seed)
open LateOpenedProbePayoff (Data)
open LateAuxiliarySchedule (fieldDegree fieldHeight)
open FifthWindowCase (mainDegree)
open FifthIncomingNormalization (M)
open FifthIncoming (envSize)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)

set_option maxHeartbeats 3900000
set_option maxRecDepth 24000

theorem rate {k : ℕ} (late : 15 ≤ k) (C p D₀ q₀ L j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (A : ℕ)
      (F : (i : FieldSlot N.size) → FieldIncidences.Form (levels n m i+2))
      (a : FieldSlot N.size → ProbeNumbers)
      (same : ∀ i,F i=(D.P i).form)
      (cert : ∀ i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))
      (ok : Correct) (d p' f y : T),
      A ≤ C*(N.size+1)^p →
      Resident D.P F same a cert ok A d p' f y (L*(N.size+1)^j) (D₀*(N.size+1)^q₀) →
      ∀ (ρ : T) (bits : List Bool), ∃ v z,
        Within (driver reportProgram) (env reportProgram ρ N N.size d p' f y A bits) v z ∧
        RRun (Lookups (Q D.P) (access N.size+15))
          (BitProbePaidCursor.family D.P F same a cert ok A bits) v ∧
        (z:ℝ) ≤ Real.exp ((1/2)*H N) := by
  have late' : 12≤k := by omega
  obtain ⟨V,r,fees⟩ := price_poly C p 220 D₀ q₀
  obtain ⟨W,s,source⟩ := field_poly C p
  let poly := fun (c i : ℕ) (N : ℕ) => c*(N.size+1)^i
  have hpoly (c i : ℕ) : Poly Nat.size (poly c i) := ⟨c,i,fun _ => le_rfl⟩
  obtain ⟨K,q,co⟩ := coarse_poly (hpoly L j) (hpoly V r) (hpoly W s)
  obtain ⟨pos,gap⟩ := aux_rate late'
  filter_upwards [LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le,
    factorial_poly (by norm_num : (0:ℝ)<83/100) (by norm_num) (by norm_num : (83/100:ℝ)/3<1/2)
      K q,
    factorial_poly pos (by linarith only [gap]) gap K q] with N hm ha dm da fm fa
  intro inst n m dn du D A F a same cert ok d p f y addr resident ρ bits
  let t := max (mainDegree N).factorial (fieldDegree k N).factorial
  have ht : 1≤t := le_trans (Nat.factorial_pos _) (le_max_left _ _)
  have bound : ((K*(N.size+1)^q*t : ℕ):ℝ) ≤ Real.exp ((1/2)*H N) := by
    unfold t
    rcases le_total (mainDegree N).factorial (fieldDegree k N).factorial with he | he
    · rw [max_eq_right he]
      exact fa
    · rw [max_eq_left he]
      exact fm
  have both (i : FieldSlot N.size) :
      fieldPrice N (levels n m i) A (F i) (a i) 220 (D₀*(N.size+1)^q₀) ≤ poly V r N*t ∧
      fieldCap A N (F i) (a i) ≤ poly W s N*t := by
    have dh : 2*(levels n m i+2)≤N.size := by
      cases i with
      | none => change 2*(n+2)≤N.size; rw [dn]; exact dm
      | some j => change 2*(m+2)≤N.size; rw [du]; exact da
    have coeff : ∀ j,((D.P i).form j).natAbs≤N := by
      intro j
      cases i with
      | none => exact hm n dn D.main D.large D.env D.z.val D.z.property j
      | some l => exact ha m du D.auxSeed D.positiveBits D.auxEnv (D.aux l).val (D.aux l).property j
    have small : (levels n m i+2).factorial ≤ t := by
      cases i with
      | none => change (n+2).factorial≤t; rw [dn]; exact le_max_left _ _
      | some j => change (m+2).factorial≤t; rw [du]; exact le_max_right _ _
    exact ⟨(fees (D.P i) _ _ _ _ addr D.large dh coeff le_rfl (same i) (cert i)).trans
      (Nat.mul_le_mul_left _ small),
      (source (D.P i) _ _ _ _ addr D.large dh coeff le_rfl (same i) (cert i)).trans
      (Nat.mul_le_mul_left _ small)⟩
  obtain ⟨v,hv,rel⟩ := run D.P F same a cert ok A resident (fun i => (both i).1)
    (fun i => (both i).2) ρ bits
  exact ⟨v,_,hv,rel,le_trans (Nat.cast_le.mpr
    ((full_le N _ (poly V r N) (poly W s N) t ht).trans (Nat.mul_le_mul_right _ (co N)))) bound⟩

end BitYFamily
set_option linter.hashCommand false in
#print axioms BitYFamily.rate
