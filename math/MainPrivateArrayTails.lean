module

public import MainPrivateOriginalMoments

@[expose] public section

/-! Astra 6.2. Markov and the exact variance bound control the
actual proposed class array before the finite driver truncates it. -/
noncomputable section
namespace MainPrivateArrayTails
open Finset KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open KalaiPhysicalPrivateRow MainPrivateJointSign MainPrivateOriginalMoments MainPrivateStoppedClassLaw
open MainPrivateCounterReserve
open scoped Classical BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

theorem mass_univ {n k : ℕ} (hK : cap (u*v)≤2^k) :
    physicalEventMass (ι:=Fin n) hK (fun _ => True)=1 := by
  rw [event_mean]
  simp only [debit,if_true,Nat.cast_one,mean_const]

theorem mass_not {n k : ℕ} (hK : cap (u*v)≤2^k) (A : (Fin n→Classes u v)→Prop) :
    physicalEventMass hK (fun t => ¬A t) = 1-physicalEventMass hK A := by
  have m := mass_disjoint hK A (fun t => ¬A t) (fun t h h' => h' h)
  have all : (fun t => A t ∨ ¬A t) = (fun _ => True) := by
    funext t
    exact propext (iff_true_intro (Classical.em (A t)))
  rw [all,mass_univ] at m
  linarith only [m]

theorem mass_or {n k : ℕ} (hK : cap (u*v)≤2^k) (A B : (Fin n→Classes u v)→Prop) :
    physicalEventMass hK (fun t => A t ∨ B t)≤physicalEventMass hK A+physicalEventMass hK B := by
  simp only [event_mean,←mean_add]
  apply mean_mono hK
  intro t
  by_cases h : A t <;> by_cases g : B t <;> simp [debit,h,g]

theorem mass_exists {α : Type*} [Fintype α] {n k : ℕ}
    (hK : cap (u*v)≤2^k) (A : α→(Fin n→Classes u v)→Prop) :
    physicalEventMass hK (fun t => ∃ i,A i t)≤∑ i,physicalEventMass hK (A i) := by
  unfold physicalEventMass
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  by_cases h : ∃ i,A i t
  · obtain ⟨j,hj⟩ := h
    rw [if_pos ⟨j,hj⟩]
    have e := single_le_sum (s := (univ : Finset α))
      (f:=fun i => if A i t then arrayMass hK t else 0)
      (fun i _ => by by_cases hi : A i t <;> simp [hi,array_nonneg hK t])
      (mem_univ j)
    simpa only [if_pos hj] using e
  · rw [if_neg h]
    exact sum_nonneg (fun i _ => by by_cases hi : A i t <;> simp [hi,array_nonneg hK t])

theorem too_many {n k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop) (threshold : ℕ) :
    physicalEventMass hK (fun t : Fin n→Classes u v => threshold<MainPrivateQuotaRun.count p t) ≤
      (n:ℝ)*singleMass hK p/((threshold:ℝ)+1) := by
  let aboveThreshold (t : Fin n→Classes u v) : Prop := threshold<MainPrivateQuotaRun.count p t
  have bound := mean_mono hK (f:=fun t => ((threshold:ℝ)+1)*(debit (aboveThreshold t):ℝ))
    (g:=fun t => (MainPrivateQuotaRun.count p t:ℝ)) (by
      intro t
      by_cases h : aboveThreshold t
      · have e : threshold+1 ≤ MainPrivateQuotaRun.count p t := h
        simp only [debit,if_pos h,Nat.cast_one,mul_one]
        exact_mod_cast e
      · simp [debit,h])
  rw [mean_mul,←event_mean,count_first] at bound
  exact (le_div_iff₀ (by positivity : (0:ℝ)<(threshold:ℝ)+1)).mpr (by simpa only [mul_comm] using bound)

theorem too_few {n k : ℕ} (hK : cap (u*v)≤2^k) (p : Classes u v→Prop) (threshold : ℕ)
    (space : (threshold:ℝ)<(n:ℝ)*singleMass hK p) :
    physicalEventMass hK (fun t : Fin n→Classes u v => MainPrivateQuotaRun.count p t<threshold) ≤
      ((n:ℝ)*singleMass hK p*(1-singleMass hK p))/((n:ℝ)*singleMass hK p-(threshold:ℝ))^2 := by
  let under (t : Fin n→Classes u v) : Prop := MainPrivateQuotaRun.count p t<threshold
  let m := (n:ℝ)*singleMass hK p
  let c := (m-(threshold:ℝ))^2
  have nz : 0<c := sq_pos_of_pos (sub_pos.mpr space)
  have bound := mean_mono hK (f:=fun t => c*(debit (under t):ℝ))
    (g:=fun t => ((MainPrivateQuotaRun.count p t:ℝ)-m)^2) (by
      intro t
      by_cases h : under t
      · simp only [debit,if_pos h,Nat.cast_one,mul_one]
        have more : (MainPrivateQuotaRun.count p t:ℝ) < threshold := by exact_mod_cast h
        have e : 0≤m-(threshold:ℝ) := (sub_pos.mpr space).le
        change (m-(threshold:ℝ))^2 ≤ _
        rw [←neg_sq ((MainPrivateQuotaRun.count p t:ℝ)-m)]
        gcongr
        linarith
      · simp [debit,h,sq_nonneg])
  rw [mean_mul,←event_mean] at bound
  have e := count_second_centered hK p n
  change mean hK (fun t : Fin n→Classes u v => ((MainPrivateQuotaRun.count p t:ℝ)-m)^2)=_ at e
  rw [e] at bound
  exact (le_div_iff₀ nz).mpr (by simpa only [mul_comm] using bound)

end MainPrivateArrayTails
