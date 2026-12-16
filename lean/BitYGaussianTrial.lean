module

public import BitYGaussianRead
public import BitYRatioCoin
public import BitYAffineRoute
public import RoughDyadicCoefficientCursor

@[expose] public section

/-! Dyadic Gaussian trial, with the acceptance word read only when the
proposal is in range. In particular a short second word is fatal exactly
on those calls on which the source reads it. -/
namespace BitYGaussian
open BitXCode BitYCost BitYFeasible BitYMetadata BitYPre
open RoughDyadicCoefficientCursor DyadicCoefficientDraw FiniteGaussianCost
open KalaiExactCoin (readWord value)
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
variable {S : Type} {w σ j : S → ℕ} {e : S → T} {xs : S → List Bool} {z : S → ℤ}

def reply (a : Option ℤ) (t : List Bool) := packetScanTree integer (some (a,t))

def accept (σ j : ℕ) (z : ℤ) (a : ℕ) (t : List Bool) :=
  if a+1 ≤ coins σ j z then reply (some z) t else reply none t

def flip (σ j : ℕ) (z : ℤ) (xs : List Bool) : T :=
  match readWord (bits j) xs with
  | none => .nil
  | some (b,t) => accept σ j z (value (bits j) b) t

def proposal (σ j i : ℕ) (t : List Bool) : T :=
  if i+1 ≤ 2*radius σ j+1 then flip σ j (addressed σ j i) t else reply none t

theorem flip_fast (q : Num e w σ) (n : Num e w j) (low : Small w j) (v : Signed e w z)
    (b : Fast e w (fun s => .bits (xs s))) :
    Fast e w (fun s => flip (σ s) (j s) (z s) (xs s)) := by
  have c := BitYRatio.numerator q n low v
  obtain ⟨a,m⟩ := (BitYRatio.budgets n low).1
  refine (read (f:=fun s => accept (σ s) (j s) (z s)) a m b ?_).output_eq ?_
  swap
  ·
    intro s
    unfold route flip
    cases readWord (bits (j s)) (xs s) <;> rfl
  obtain ⟨env,idx,tail⟩ := data e m
  have cmp := (idx.add (.const 1)).le_test (c.bind Draw.s env)
  have y := (v.bind Draw.s env).fast.pair (.const .nil)
  exact BitYAffine.branch cmp ((y.pair tail).pair (.const .nil))
    (((Fast.const .nil).pair tail).pair (.const .nil))

theorem trial (q : Num e w σ) (n : Num e w j) (low : Small w j)
    (b : Fast e w (fun s => .bits (xs s))) :
    Fast e w (fun s => packetScanTree integer (trialCursor (σ s) (j s) (xs s))) := by
  have rad := q.mul (n.power 10)
  have k := (Num.const 2).mul rad
  have run : Fast e w (route (fun s => rankWidth (σ s) (j s)) xs
      (fun s => proposal (σ s) (j s))) := by
    apply read k.size k.width b
    obtain ⟨env,idx,tail⟩ := data e k.width
    have cmp := (idx.add (.const 1)).le_test ((k.bind Draw.s env).add (.const 1))
    have z := (BitYMetadata.cast idx).sub (BitYMetadata.cast (rad.bind Draw.s env))
    have toss := flip_fast (q.bind Draw.s env) (n.bind Draw.s env) (low.pull Draw.s) z tail
    exact BitYAffine.branch cmp toss (((Fast.const .nil).pair tail).pair (.const .nil))
  apply run.output_eq
  intro s
  unfold route trialCursor
  rcases readWord (rankWidth (σ s) (j s)) (xs s) with _ | ⟨a,t⟩
  · rfl
  dsimp only [Option.bind,proposal]
  by_cases hi : value (rankWidth (σ s) (j s)) a < 2*radius (σ s) (j s)+1
  · rw [ite_eq_left hi,ite_eq_left (show value (rankWidth (σ s) (j s)) a + 1 ≤ _ from hi)]
    unfold flip
    rcases readWord (bits (j s)) t with _ | ⟨d,u⟩
    · rfl
    dsimp only [Option.map,accept]
    simp only [Nat.succ_le_iff]
    split <;> rfl
  · rw [ite_eq_right hi,ite_eq_right (show ¬ value (rankWidth (σ s) (j s)) a + 1 ≤ _ from hi)]
    rfl

end BitYGaussian
#print axioms BitYGaussian.trial
