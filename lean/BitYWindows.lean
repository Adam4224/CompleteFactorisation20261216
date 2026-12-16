module

public import BitYFraction
public import BitYMetadataNat

@[expose] public section

/-! Polynomial envelopes for the two branches of the public width schedule.
A common invariant bounds every reachable exponent, including small N. -/
namespace BitYSeed
open BitXCode BitYFeasible BitSeedSelection.IntegerSchedule
set_option maxHeartbeats 2900000
variable {S : Type} {e : S → T} {w n d : S → ℕ}

theorem time (hn : Num e w n) : Bounded e w (fun s => mainTime (n s)) :=
  (Bounded.mk (main hn) (degree_small hn (fun _ => 83) (fun _ => 100))).mul
    ⟨hn.size.size,hn.size.width⟩

theorem baseCost (hn : Num e w n) : Bounded e w (fun s => mainBase (n s)) :=
  (((Fraction.const (9614997/10000000) (by norm_num)).mul (.nat (time hn))).div
    (83/100) (by norm_num)).ceil

theorem top (hn : Num e w n) : Bounded e w (fun s => mainTop (n s)) :=
  (((Bounded.mk hn.size hn.width).sub (.const 5)).div
    ((Num.const 2).mul ((((Num.const 359).mul (main hn)).add (.const 414)).div
      (.const 415)))).sub (.const 1)

theorem proposed (hn : Num e w n) (hd : Bounded e w d) (q : ℚ) (p : 0 ≤ q) :
    Bounded e w (fun s => mainProposed (n s) (d s) q) := by
  have x : Fraction e w _ := (Fraction.const (5001/10000) (by norm_num)).mul (.nat hd)
  have y := (Fraction.const (5099/10000) (by norm_num)).mul (.nat (baseCost hn))
  have z := (Fraction.const interiorQ (by norm_num [interiorQ])).mul (.nat (time hn))
  exact (baseCost hn).max ((((x.add y).add z).div q p).ceil)

theorem level (hn : Num e w n) (i : ℕ) :
    Bounded e w (fun s => mainLevel (n s) i) := by
  induction i with
  | zero => exact top hn
  | succ i ih => exact proposed hn ih (61/50) (by norm_num)

theorem box (hn : Num e w n) (hd : Bounded e w d) :
    Num e w (fun s => mainBox (n s) (d s)) :=
  (((((Bounded.const 5001).mul hd).add
    ((Bounded.const 5099).mul (baseCost hn))).add (.const 9999)).div (.const 10000)).power

theorem root (hd : Num e w d) : Num e w (fun s => ceilSqrt (d s)) := by
  have sq := hd.sqrt.power 2
  apply (sq.branch hd (hd.branch sq hd.sqrt (hd.sqrt.add (.const 1))) (hd.sqrt.add (.const 1))).eq
  intro s
  unfold ceilSqrt
  split_ifs <;> omega

theorem step (hn : Num e w n) (hd : Bounded e w d) :
    Num e w (fun s => mainStep (n s) (d s)) := by
  apply (hd.num.branch ((root (main hn)).mul (time hn).num)
    (proposed hn hd (69/20) (by norm_num)).num (proposed hn hd (61/50) (by norm_num)).num).eq
  intro s
  unfold mainStep
  split_ifs <;> omega

def cap (N d : ℕ) := max d (10*(mainBase N+mainTime N))

theorem closed (N d z : ℕ) (h : z ≤ cap N d) : mainStep N z ≤ cap N d := by
  have ht : 10*(mainBase N+mainTime N) ≤ cap N d := le_max_right _ _
  have p : (z:ℚ) ≤ cap N d := by exact_mod_cast h
  have r : 10*((mainBase N:ℚ)+mainTime N) ≤ cap N d := by exact_mod_cast ht
  unfold mainStep mainProposed
  split <;> apply max_le (by omega) <;> apply Nat.ceil_le.mpr <;>
    norm_num [interiorQ] <;>
    linarith [Nat.cast_nonneg (α:=ℚ) (mainBase N),Nat.cast_nonneg (α:=ℚ) (mainTime N)]

end BitYSeed
set_option linter.hashCommand false in
#print axioms BitYSeed.closed
