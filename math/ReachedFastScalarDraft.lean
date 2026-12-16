module

public import ReachedProductMeanDraft
public import SmallFactorFairBlocks
public import FastEllipticBits

@[expose] public section

/-! Exact weighted law of stopping at the first accepted binary word in the
literal fast elliptic scalar draw, including exhaustion. -/
noncomputable section
namespace ReachedFastScalarDraft

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorFairBlocks
open FastEllipticBits

def draw (a b : ℕ) : ℕ → Reader (Option (Fin a))
  | 0 => .done none
  | s+1 => (digit b).bind fun d =>
      if h : d.val<a then .done (some ⟨d.val,h⟩) else draw a b s

theorem draw_mean (a b s : ℕ) (pay : Option (Fin a) → ℝ) :
    (draw a b s).mean pay =
      avg (fun t : Blocks (2^b) s => pay (scalar a (2^b) s t)) := by
  induction s with
  | zero => simp only [draw, scalar, mean, avg_const]
  | succ s ih =>
    let arm (u : Fin (2^b)) (t : Blocks (2^b) s) :=
      if h : u.val<a then some (⟨u.val,h⟩ : Fin a) else scalar a (2^b) s t
    have conditional (u : Fin (2^b)) :
        (if h : u.val<a then Reader.done (some (⟨u.val,h⟩ : Fin a))
          else draw a b s).mean pay = avg (fun t => pay (arm u t)) := by
      by_cases h : u.val<a
      · simp only [dif_pos h, mean, arm, avg_const]
      · simp only [dif_neg h, arm]
        exact ih
    rw [draw, mean_bind, digit_mean]
    change avg (fun d : Fin (2^b) => (if h : d.val<a then Reader.done (some (⟨d.val,h⟩ : Fin a))
      else draw a b s).mean pay) = _
    simp_rw [conditional]
    calc
      _ = avg (fun z : Fin (2^b) × Blocks (2^b) s => pay (arm z.1 z.2)) :=
        (avg_prod (fun d t => pay (arm d t))).symm
      _ = _ := by
        let e := (LiteralClassVector.separate s (Fin (2^b))).symm
        have hs (z : Fin (2^b) × Blocks (2^b) s) :
            arm z.1 z.2 = scalar a (2^b) (s+1) (e z) := by
          simp [arm, scalar, e, LiteralClassVector.separate, LiteralClassVector.pack]
        simp_rw [hs]
        exact avg_equiv e (fun t => pay (scalar a (2^b) (s+1) t))

end ReachedFastScalarDraft

set_option linter.hashCommand false in
#print axioms ReachedFastScalarDraft.draw_mean
