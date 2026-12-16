module

public import ReachedProductMeanDraft
public import SmallFactorStreamedWalk
public import MainExecutedRationalGate

@[expose] public section

/-! Weighted equality between the native genus-two product book and the
sequential cofactor reader. No local outcome-distribution premise is supplied. -/
noncomputable section
namespace ReachedGenusTwoMeanDraft

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorDispatcher SmallFactorPreparation SmallFactorBranch
open SmallFactorFairTree SmallFactorFairBlocks
set_option maxHeartbeats 1700000

def afterBook (B y L h : ℕ) {a : ℕ} (fit : a≤B) (o : Outcome a)
    (l r : Coins B y L h) : SmallPart.Tree a :=
  match o with
  | .one eq => eq ▸ SmallPart.Tree.one
  | .prime prime => .prime a (checkedPrime prime)
  | .exhausted big => .exhausted a big
  | .divide d =>
    joined d
      (run B y L h d.val (by have := d.property.1; omega) (d.property.2.1.le.trans fit) l)
      (run B y L h (a/d.val) (by have := (divideFacts d).1; omega)
        ((divideFacts d).2.1.le.trans fit) r)
  | .compress w => powered w
    (run B y L h w.base (by have := w.base_ge; omega) (w.base_lt.le.trans fit) l)

theorem walk_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (B y L h a : ℕ)
    (positive : 0<a) (fit : a≤B) (pay : SmallPart.Tree a → ℝ) :
    (walk rh grh y L h a positive).mean pay =
      avg (fun w : Coins B y L h => pay (run B y L h a positive fit w)) := by
  induction h generalizing a with
  | zero => simp only [walk, run, mean, avg_const]
  | succ h ih =>
    by_cases one : a=1
    · subst a
      rw [walk, dite_eq_left rfl]
      have runOne (w : Coins B y L (h+1)) : run B y L (h+1) 1 positive fit w = SmallPart.Tree.one := by
        rcases w with ⟨packet,left,right⟩
        simp [run,SmallFactorDispatcher.next,prepare]
      simp only [mean,runOne,avg_const]
    · let key : Fin (B+1) := ⟨a,Nat.lt_succ_of_le fit⟩
      let value (p : Blocks a y L) (lr : Coins B y L h × Coins B y L h) : ℝ :=
        pay (afterBook B y L h fit (SmallFactorDispatcher.next a y L positive p) lr.1 lr.2)
      have localLaw (p : Blocks a y L) :
          (after (walk rh grh y L h) (SmallFactorLiteralPrepare.next rh grh a y L positive p)).mean pay =
            avg (value p) := by
        rw [SmallFactorLiteralPrepare.next_eq]
        dsimp only [value]
        cases SmallFactorDispatcher.next a y L positive p with
        | one eq => exact (one eq).elim
        | prime hp => simp only [after, afterBook, mean, avg_const]
        | exhausted ha => simp only [after, afterBook, mean, avg_const]
        | compress w =>
          simp only [after, afterBook, FairCursorLaw.map_mean]
          rw [avg_fst (fun l => pay (powered w
            (run B y L h w.base (by have := w.base_ge; omega) (w.base_lt.le.trans fit) l)))]
          exact ih w.base (by have := w.base_ge; omega) (w.base_lt.le.trans fit) (pay ∘ powered w)
        | divide d =>
          simp only [after, afterBook, mean_bind, FairCursorLaw.map_mean]
          rw [avg_prod (fun l r => pay (joined d
            (run B y L h d.val (by have := d.property.1; omega) (d.property.2.1.le.trans fit) l)
            (run B y L h (a/d.val) (by have := (divideFacts d).1; omega)
              ((divideFacts d).2.1.le.trans fit) r)))]
          have inner (l : SmallPart.Tree d.val) :
              (walk rh grh y L h (a/d.val) (by have := (divideFacts d).1; omega)).mean
                (fun r => pay (joined d l r)) =
              avg (fun w : Coins B y L h => pay (joined d l
                (run B y L h (a/d.val) (by have := (divideFacts d).1; omega)
                  ((divideFacts d).2.1.le.trans fit) w))) :=
            ih (a/d.val) (by have := (divideFacts d).1; omega)
              ((divideFacts d).2.1.le.trans fit) (fun r => pay (joined d l r))
          simp_rw [inner]
          exact ih d.val (by have := d.property.1; omega) (d.property.2.1.le.trans fit) _
      rw [walk,dif_neg one,mean_bind,SmallFactorFairBlocks.block_mean]
      change avg (fun p => (after (walk rh grh y L h)
        (SmallFactorLiteralPrepare.next rh grh a y L positive p)).mean pay) = _
      simp_rw [localLaw]
      calc
        _ = avg (fun g : Local B y L => avg (value (g key))) :=
          (avg_pi_at (K := fun i : Fin (B+1) => Blocks i.val y L) key
            (fun p => avg (value p))).symm
        _ = avg (fun z : Local B y L × (Coins B y L h × Coins B y L h) =>
              value (z.1 key) z.2) :=
          (avg_prod (A:=Local B y L) (B:=Coins B y L h × Coins B y L h)
            (fun g lr => value (g key) lr)).symm
        _ = _ := by
          apply congrArg avg
          funext z
          rcases z with ⟨g,l,r⟩
          dsimp only [value,run]
          cases SmallFactorDispatcher.next a y L positive (g key) <;> rfl

/-- The actual public rational report on a reached positive argument. -/
theorem report (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N y a : ℕ)
    (positive : 0<a) (fit : a≤N^3) (pay : FifthPrintedGateWiring.TreeResult a → ℝ) :
    (walk rh grh y N.size (N^3) a positive).mean (fun t => pay ⟨some t,none⟩) =
      avg (fun w : MainExecutedRationalGate.Tape N y =>
        pay (MainExecutedRationalGate.report N y a w)) := by
  simpa only [MainExecutedRationalGate.report, dif_pos (And.intro positive fit)] using
    walk_mean rh grh (N^3) y N.size (N^3) a positive fit (fun t => pay ⟨some t,none⟩)

end ReachedGenusTwoMeanDraft

set_option linter.hashCommand false in
#print axioms ReachedGenusTwoMeanDraft.report
