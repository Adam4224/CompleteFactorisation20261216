module

public import BitYExact

@[expose] public section

/-! The integer clock computations and their uniform visit bounds. -/
namespace BitYParameters
open BitYFeasible BitXCode LatePrivateCutoffs BitYCutoff
open LateAuxiliarySchedule (denominator)
open FifthWindowCase (timeBits)
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {S : Type} {w k n : S → ℕ} {e : S → T}

theorem top_fast (a : Num e w k) (h : Small w k) (t : ℕ) :
    Num e w (fun s => top (k s) t) := by
  have d := digit_fast a h
  have b := den_fast a h
  have E := (Num.const 2).pow a h
  have v := (((Num.const 2).mul d).mul (E.power 3)).add (b.mul (E.power 2))
  have q := (v.add (((Num.const 3).mul b).mul E)).add ((Num.const 6).mul d)
  exact ((Num.const t).mul q).add (b.mul (E.power 2))

theorem bottom_fast (a : Num e w k) (h : Small w k) (t : ℕ) :
    Num e w (fun s => bottom (k s) t) :=
  (((Num.const t).mul (den_fast a h)).mul (((Num.const 2).pow a h).power 3)).mul (.const 83)

theorem power_fast (a : Num e w k) (h : Small w k) (b : Num e w n)
    (pos : ∀ s, 0 < n s) (t : ℕ) :
    Num e w (fun s => power (k s) t (n s)) := by
  have num := ((top_fast a h t).mul (.const 100)).mul (time_fast b pos)
  have den := bottom_fast a h t
  exact (((num.add den).sub (.const 1)).div den)

theorem clock (a : Num e w k) (h : Small w k) (b : Num e w n)
    (pos : ∀ s, 0 < n s) (t : ℕ) (ht : 0 < t) :
    Num e w (fun s => units (pivotQ (k s) + eQ (k s)/t) (n s)) := by
  have lim := ((Small.const 16).mul (time_small b pos)).mono
    (fun s => power_le (k s) t (n s) ht)
  apply ((Num.const 2).pow (power_fast a h b pos t) lim).eq
  intro s
  rw [power_eq _ _ _ ht,units]

theorem allowance (a : Num e w k) (h : Small w k) (b : Num e w n)
    (pos : ∀ s, 0 < n s) : Num e w (fun s => f (k s) (n s)) := by
  simpa only [f,Nat.cast_ofNat] using clock a h b pos 2 (by decide)

theorem batch (a : Num e w k) (h : Small w k) (b : Num e w n)
    (pos : ∀ s, 0 < n s) : Num e w (fun s => g (k s) (n s)) := by
  simpa only [g,Nat.cast_ofNat] using clock a h b pos 4 (by decide)

end BitYParameters
#print axioms BitYParameters.allowance
#print axioms BitYParameters.batch
