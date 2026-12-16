module

public import BitYPrivateCaps
public import BitYBackendRate

@[expose] public section

/-! The cost of constructing the private draw and the screen caps has
rate zero. The outer retry count itself has rate zero as well. -/
noncomputable section
namespace BitYPrivate

open Filter BitYBackend
open BitSeedSelection.IntegerSchedule (mainTime)
open BitPrivateInitializedSlot (raw caps counter)
open BitPrivateCachedOutput (drawLimits)
open BitYArithmetic (size_add size_mul)

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

variable {X : ℕ→Type}

theorem main_time_rate : Rate (X := X) 0 (fun N _ => mainTime N) := by
  obtain ⟨d,h⟩ := (BitYSeed.time BitYSeed.natural).small
  exact ((Rate.bits.add (Rate.c 2)).pow d).mono (Eventually.of_forall fun N _ => h N)

theorem private_counter_size_le (k N : ℕ) (j : Fin 6) : (counter k N j).size≤4*mainTime N+1 := by
  change (2^counterExponent ⟨k,N,j⟩ : ℕ).size ≤ _
  rw [Nat.size_pow]
  exact Nat.add_le_add_right (counter_exp_le _) 1

theorem raw_le_first_counter (k N : ℕ) : raw k N ≤ counter k N 0 := by
  unfold raw counter BitPrivateInitializedSlot.units
  apply Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have positive : 0≤BitPrivateNumberSchedule.reserve k := (LateInternalCounterQuotas.reservePos k).le
  norm_num
  linarith only [positive]

theorem raw_size_le (k N : ℕ) : (raw k N).size≤4*mainTime N+1 :=
  (Nat.size_le_size (raw_le_first_counter k N)).trans (private_counter_size_le k N 0)

theorem private_counter_width_rate (k : ℕ) (j : ∀ N,X N→Fin 6) :
    Rate 0 (fun N x => (counter k N (j N x)).size) :=
  (((Rate.c 4).left main_time_rate).add (Rate.c 1)).mono
    (Eventually.of_forall fun N x => private_counter_size_le k N (j N x))

theorem raw_width_rate (k : ℕ) : Rate (X := X) 0 (fun N _ => (raw k N).size) :=
  (((Rate.c 4).left main_time_rate).add (Rate.c 1)).mono
    (Eventually.of_forall fun N _ => raw_size_le k N)

def drawLimitsPrice (N fuel : ℕ) : ℕ := (N.size+fuel.size+2)^BitYSeed.exp draw_limits_fast+15

theorem draw_limits_rate {fuel : Cost X} (width : Rate 0 (fun N x => (fuel N x).size)) :
    Rate 0 (fun N x => drawLimitsPrice N (fuel N x)) :=
  ((((Rate.bits.add width).add (Rate.c 2)).pow _).add (Rate.c 15))

theorem raw_draw_limits_rate (k : ℕ) : Rate (X := X) 0 (fun N _ => drawLimitsPrice N (raw k N)) :=
  draw_limits_rate (raw_width_rate k)

theorem class_scale_le (N : ℕ) : KalaiOuterAcceptance.scale N ≤ N.size+3 := by
  have lg := (Nat.clog_le_iff_le_pow (by decide : 1<(2:ℕ))).mpr
    (Nat.lt_size_self (Nat.sqrt (4*N))).le
  have u := lg.trans (Nat.size_le_size (Nat.sqrt_le_self (4*N)))
  exact u.trans (by simpa only [show (4:ℕ).size=3 from rfl, Nat.add_comm] using size_mul 4 N)

theorem class_scale_rate : Rate (X := X) 0 (fun N _ => KalaiOuterAcceptance.scale N) :=
  (Rate.bits.add (Rate.c 3)).mono (Eventually.of_forall fun N _ => class_scale_le N)

theorem class_precision_rate {fuel : Cost X} (width : Rate 0 (fun N x => (fuel N x).size)) :
    Rate 0 (fun N x => BoundedClassVector.precisionBits (KalaiOuterAcceptance.scale N) (fuel N x+1)) := by
  have extra := (Rate.c (X := X) 19).add ((Rate.c 4).left class_scale_rate)
  refine (((Rate.c 2).add (width.add (Rate.c 2))).add extra).mono (Eventually.of_forall fun N x => ?_)
  have a := size_add (fuel N x) 1
  rw [Nat.size_one] at a
  have b := Nat.size_le.mpr (Nat.lt_two_pow_self (n := 19+4*KalaiOuterAcceptance.scale N))
  unfold BoundedClassVector.precisionBits
  omega

theorem draw_outer_rate {fuel : Cost X} (width : Rate 0 (fun N x => (fuel N x).size)) :
    Rate 0 (fun N x => (drawLimits N (fuel N x)).outer) :=
  (((Rate.c 896).left ((class_precision_rate width).add (Rate.c 1))).left
    ((class_scale_rate.add (Rate.c 1)).pow 3))

theorem raw_draw_outer_rate (k : ℕ) : Rate (X := X) 0 (fun N _ => (drawLimits N (raw k N)).outer) :=
  draw_outer_rate (raw_width_rate k)

theorem counter_apply_rate (k : ℕ) : Rate (X := X) 0 (fun N _ => counterPrice k N) :=
  ((((Rate.c k).add Rate.bits).add (Rate.c 2)).pow _).add (Rate.c 10)

theorem caps_apply_rate (k : ℕ) {columns : Cost X} (width : Rate 0 (fun N x => (columns N x).size)) :
    Rate 0 (fun N x => capsPrice k N (columns N x)) :=
  ((counter_apply_rate k).add ((width.add (Rate.c 2)).pow _)).add (Rate.c 55)

theorem caps_rows_size_le (k N c : ℕ) : (caps k N c).rows.size≤c.size+5 := by
  change (2^Nat.clog 2 (8*c) : ℕ).size≤_
  rw [Nat.size_pow]
  have h := (Nat.clog_le_iff_le_pow (by decide : 1<(2:ℕ))).mpr (Nat.lt_size_self (8*c)).le
  have b := size_mul 8 c
  change (8*c).size≤4+c.size at b
  omega

theorem caps_rows_width_rate (k : ℕ) {columns : Cost X} (width : Rate 0 (fun N x => (columns N x).size)) :
    Rate 0 (fun N x => (caps k N (columns N x)).rows.size) :=
  (width.add (Rate.c 5)).mono (Eventually.of_forall fun N x => caps_rows_size_le k N (columns N x))

theorem caps_launch_width_rate (k : ℕ) (columns : Cost X) :
    Rate 0 (fun N x => (caps k N (columns N x)).launches.size) := private_counter_width_rate k (fun _ _ => 5)

theorem caps_visit_width_rate (k : ℕ) (columns : Cost X) (i : ∀ N,X N→Fin 5) :
    Rate 0 (fun N x => ((caps k N (columns N x)).visits (i N x)).size) :=
  private_counter_width_rate k (fun N x => ⟨(i N x).val,Nat.lt_succ_of_lt (i N x).isLt⟩)

end BitYPrivate
