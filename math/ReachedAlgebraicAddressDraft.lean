module

public import ReachedProductMeanDraft
public import LateInternalExecutedAlgebraic

@[expose] public section

/-! The actual late internal algebraic book exposes one level and one branch. -/
noncomputable section
namespace ReachedAlgebraicAddressDraft

open ReachedProductMeanDraft
open LateInternalGeometry FifthPrintedGateWiring
open LateInternalExecutedAlgebraic

theorem project (k N i a : ℕ) (high : Bool) (room : i≤upper k N)
    (pay : TreeResult a → ℝ) :
    avg (fun t : Coins k N => pay (report k N i high a t)) =
      avg (fun t : Pair k N i => pay (localReport k N i high a t)) := by
  simpa only [report, dif_pos room] using
    (avg_pi_at (K:=fun j : Index k N => Pair k N j.val)
      ⟨i,Nat.lt_succ_of_le room⟩ (fun t => pay (localReport k N i high a t)))

theorem low (k N i a : ℕ) (room : i≤upper k N) (pay : TreeResult a → ℝ) :
    avg (fun t : Coins k N => pay (report k N i false a t)) =
      avg (fun t : Low N i => pay (MainExecutedRationalGate.report N (2^i) a t)) := by
  rw [project k N i a false room pay]
  simpa only [localReport, Bool.false_eq_true, if_false] using
    (avg_fst (B:=High k N i) (fun t : Low N i => pay (MainExecutedRationalGate.report N (2^i) a t)))

theorem high (k N i a : ℕ) (room : i≤upper k N) (fit : 0<a ∧ a≤N^3)
    (pay : TreeResult a → ℝ) :
    avg (fun t : Coins k N => pay (report k N i true a t)) =
      avg (fun t : High k N i => pay (FastEllipticTreeGate.report (fun v => decide v.Prime)
        (N^3) N.size (2^lower k N) (2^i) N.size a fit.1 fit.2 t)) := by
  rw [project k N i a true room pay]
  let weight (t : High k N i) := pay (FastEllipticTreeGate.report (fun v => decide v.Prime)
    (N^3) N.size (2^lower k N) (2^i) N.size a fit.1 fit.2 t)
  change avg (fun t : Pair k N i => pay (localReport k N i true a t)) = avg weight
  simp only [localReport, if_true, dif_pos fit]
  change avg (fun t : Low N i × High k N i => weight t.2) = avg weight
  calc
    _ = avg (fun (_ : Low N i) => avg weight) :=
      avg_prod (fun (_ : Low N i) t => weight t)
    _ = _ := avg_const (Low N i) (avg weight)

end ReachedAlgebraicAddressDraft

set_option linter.hashCommand false in
#print axioms ReachedAlgebraicAddressDraft.low
set_option linter.hashCommand false in
#print axioms ReachedAlgebraicAddressDraft.high
