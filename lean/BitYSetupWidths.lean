module

public import BitYSetupFinalize
public import BitYBasePrice

@[expose] public section

/-! Bit widths at the guard boundary. These estimates apply even on
unlucky choices of the rational ranks. -/
namespace BitYSetup.Field
open BitXCode BitYFeasible BitOrderedBaseSeed BitYDigit
open BitOrderedBinarySeed (word)
open BitYProbeCount (access)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
noncomputable section

def baseForm (N n q r : ℕ) :=
  FifthSourcePairCase.fixed n q r (digits q r (n+2) N)
    (correction (n+2) r (digits q r (n+2) N) (word (n+2)))

def formBits (N n q r : ℕ) := bits q r (n+2) N + q.size + r.size + 4
def allBits (N n q r σ : ℕ) := formBits N n q r + (FiniteGaussianCost.radius σ N.size).size

theorem base_bound (N n q r : ℕ) (i : Fin (n+2+1)) :
    (baseForm N n q r i).natAbs.size ≤ formBits N n q r := by
  let c := digits q r (n+2) N
  let g := correction (n+2) r c (word (n+2))
  have binary (j : ℕ) : (g j).natAbs.size ≤ 1 := by
    unfold g correction
    rw [Int.natAbs_natCast]
    exact Nat.size_le.mpr (ZMod.val_lt _)
  let lo := if i.val=0 then (0:ℤ) else g (i.val-1)
  have l : lo.natAbs.size ≤ 1 := by
    unfold lo
    split
    · decide
    · exact binary _
  have a : (c i.val).natAbs.size ≤ bits q r (n+2) N := (at_index q r (n+2) N .nil i).2
  have b := BitYBird.int_size_mul (q:ℤ) lo
  have d := BitYBird.int_size_mul (r:ℤ) (g i.val)
  have u := BitYBird.int_size_add (c i.val) ((q:ℤ)*lo)
  have v := BitYBird.int_size_add (c i.val+(q:ℤ)*lo) (-((r:ℤ)*g i.val))
  rw [Int.natAbs_neg] at v
  rw [Int.natAbs_natCast] at b d
  have := binary i
  change (c i.val+(q:ℤ)*lo-(r:ℤ)*g i.val).natAbs.size ≤ _
  rw [sub_eq_add_neg]
  unfold formBits
  omega

theorem widths {S : Type} {w N n q r σ : S → ℕ}
    (input : Small w (fun s => (N s).size)) (deg : Small w n)
    (modulus : Small w (fun s => (q s).size)) (arg : Small w (fun s => (r s).size))
    (scale : Small w (fun s => (σ s).size)) :
    Small w (fun s => allBits (N s) (n s) (q s) (r s) (σ s)) := by
  let d := deg.add (.const 2)
  have span := (((((modulus.add arg).add d).add input).add d).add (.const 2))
  have z := span.pow (Classical.choose BitYDigit.widths.width)
  have rad : Small w (fun s => (FiniteGaussianCost.radius (σ s) (N s).size).size) :=
    (scale.add (input.pow 10).bits).mono (fun s => BitYArithmetic.size_mul _ _)
  exact (((z.add modulus).add arg).add (.const 4)).add rad

theorem charge_small {S : Type} {w N n q r A D K B : S → ℕ}
    (input : Small w (fun s => (N s).size)) (deg : Small w n)
    (modulus : Small w (fun s => (q s).size)) (arg : Small w (fun s => (r s).size))
    (a : Small w A) (d : Small w D) (k : Small w K) (b : Small w B) :
    Small w (fun s => charge (N s) (n s) (q s) (r s) (A s) (D s) (K s) (B s)) := by
  let C := Small.const (w:=w)
  have h := deg.add (C 3)
  have fetch := (h.mul (((C 15).mul h.bits).add (C 30))).add (C 20)
  have build := ((((deg.add fetch).add (C 2)).pow (BitYSeed.exp fast)).add (C 10)).add (C 85)
  have z := (((((((input.add deg).add modulus).add arg).add (deg.add (C 2))).add k).add b).add (C 2))
  exact (((((a.add d).add (C 24)).add (z.pow Guard.exponent)).add build).add (C 170)).add (C 15)

end
end BitYSetup.Field
#print axioms BitYSetup.Field.base_bound
#print axioms BitYSetup.Field.charge_small
