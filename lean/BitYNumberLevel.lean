module

public import BitYScreenThreshold
public import BitYScale
public import BitYSourceSchedule

@[expose] public section

noncomputable section
namespace BitYNumber
open BitXCode BitYFeasible BitYSeed
open BitPrivateNumberSchedule (baseBits baseRat high proposed step level width rational inverse)
open BitSeedSelection.IntegerSchedule (mainTime mainTop mainDegree mainHeight ceilSqrt)
open BitPrivateNumberSchedule (reserve interior)
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
variable {S : Type} {e : S → T} {w n k d j : S → ℕ}

abbrev Den (w k : S → ℕ) := Small w (fun s => 2^k s)
theorem reserveCost (hk : Bounded e w k) (h : Den w k) :
    Fraction e w (fun s => reserve (k s)) := by
  have a := BitYScreen.fracDiv (Fraction.const (e:=e) 1 (by norm_num)) (Bounded.mk hk.power h)
  simpa only [reserve,LateInternalCounterQuotas.reserveQ,pow_two] using a.mul a

theorem baseCost (hk : Bounded e w k) (hn : Num e w n) :
    Bounded e w (fun s => baseBits (k s) (n s)) := betaCost hk hn

theorem addition (hk : Bounded e w k) (h : Den w k) (hn : Num e w n) :
    Fraction e w (fun s => interior (k s)*mainTime (n s)) :=
  ((Fraction.const ((1+(5001/10000)/(359/415))*(83/100:ℚ)⁻¹^3) (by norm_num)).add
    (reserveCost hk h)).mul (.nat (time hn))

theorem proposal (hk : Bounded e w k) (h : Den w k) (hn : Num e w n)
    (hd : Bounded e w d) (θ : ℚ) (p : 0 ≤ θ) :
    Bounded e w (fun s => BitPrivateNumberSchedule.proposed (k s) (n s) (d s) θ) := by
  have x := (Fraction.const (5001/10000) (by norm_num)).mul (.nat hd)
  have y := (Fraction.const (5099/10000) (by norm_num)).mul (.nat (baseCost hk hn))
  exact (baseCost hk hn).max ((((x.add y).add (addition hk h hn)).div θ p).ceil)

theorem singleStep (hk : Bounded e w k) (h : Den w k) (hn : Num e w n)
    (hd : Bounded e w d) :
    Num e w (fun s => BitPrivateNumberSchedule.step (k s) (n s) (d s)) := by
  apply (hd.num.branch ((root (main hn)).mul (time hn).num)
    (proposal hk h hn hd (69/20) (by norm_num)).num (proposal hk h hn hd (61/50) (by norm_num)).num).eq
  intro s
  unfold BitPrivateNumberSchedule.step high
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

def cap (k N : ℕ) := max (mainTop N) (10*(baseBits k N+⌈interior k*mainTime N⌉₊))

theorem closed (k N j : ℕ) : BitPrivateNumberSchedule.level k N j ≤ cap k N := by
  induction j with
  | zero => exact le_max_left _ _
  | succ j ih =>
    have ht : 10*(baseBits k N+⌈interior k*mainTime N⌉₊) ≤ cap k N := le_max_right _ _
    have p : (BitPrivateNumberSchedule.level k N j:ℚ) ≤ cap k N := by exact_mod_cast ih
    have r : 10*((baseBits k N:ℚ)+⌈interior k*mainTime N⌉₊) ≤ cap k N := by exact_mod_cast ht
    have z := Nat.le_ceil (interior k*(mainTime N:ℚ))
    rw [BitPrivateNumberSchedule.level]
    unfold BitPrivateNumberSchedule.step BitPrivateNumberSchedule.proposed
    split <;> apply max_le (by omega) <;> apply Nat.ceil_le.mpr <;>
      linarith only [p,r,z,Nat.cast_nonneg (α:=ℚ) (baseBits k N),Nat.cast_nonneg (α:=ℚ) ⌈interior k*mainTime N⌉₊]

theorem levels (hk : Bounded e w k) (h : Den w k) (hn : Num e w n) (hj : Bounded e w j) :
    Bounded e w (fun s => BitPrivateNumberSchedule.level (k s) (n s) (j s)) := by
  have m : Small w (fun s => cap (k s) (n s)) :=
    ((top hn).max ((Bounded.const 10).mul ((baseCost hk hn).add (addition hk h hn).ceil))).small
  refine ⟨?_,m.mono (fun s => closed _ _ _)⟩
  refine Num.recursion (x:=fun s => BitPrivateNumberSchedule.level (k s) (n s)) hj.num hj.small m.bits
    (fun s i _ => Nat.size_le_size (closed _ _ _)) (top hn).num ?_
  intro c _ curr
  let r := fun t : Index j => t.1
  exact singleStep ⟨hk.num.bind r c,hk.small.pull r⟩ (h.pull r) (hn.bind r c)
    ⟨curr,(m.pull r).mono (fun t => closed _ _ _)⟩

end BitYNumber
#print axioms BitYNumber.levels
