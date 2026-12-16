module

public import PrivateExecutedNumerical
public import Mathlib.Data.Nat.Size
public import FastEllipticTargetTree

@[expose] public section

/-! Astra 6.2. The actual private norm residuals have the same finite
two-stage confidence from the central elliptic target estimate alone. -/
noncomputable section
namespace PrivateExecutedTargetElliptic
open PrivateExecutedNumerical FastEllipticTargetOnly
open Filter Finset FifthWindowCase MainRoutedSchedule MainPrivateScreenReports
open PrivateWindowPopulations PrivateWindowMinimum CantorPointCountFibres
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
theorem price (rh : RiemannHypothesis) (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c)
    (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀(mask : Mask N)(z : KalaiClassLaw.Reduced N),z∈represented mask →
    ∀(j : Fin 5)(a : ℕ)(ap : 0<a),a∣z.a →
    2^(128*N.size)*((univ : Finset (Coins N j)).filter (fun t=>¬ Safe (positiveReport N j a ap t))).card
      ≤(4*N.size)*Fintype.card (Coins N j) := by
  obtain ⟨bmin,ymin,law⟩:=FastEllipticTargetTree.combinedDyadic rh (publishedFibres lpp) cp models
  filter_upwards [domain (max bmin ymin),eventually_ge_atTop (4:ℕ)] with N cuts large
  intro mask z hz j a ap div
  have zn : z.a≤N := by
    have sq : z.a^2≤4*N := z.leading_square_bound
    by_contra! h
    nlinarith only [sq,Nat.mul_le_mul large (Nat.le_refl N),Nat.mul_self_lt_mul_self h]
  have fit := (Nat.le_of_dvd z.positive div).trans zn
  have lo := (le_max_left bmin ymin).trans (cuts j)
  have baseLe : baseCutoff N j≤cutoff N j := min_le_right _ _
  have hi := ((le_max_right bmin ymin).trans (cuts j)).trans baseLe
  let test := fun p : ℕ=>decide p.Prime
  have tail := law N N.size (baseCutoff N j) (cutoff N j) N.size a ap fit lo hi baseLe
    (Nat.size_pos.mpr (by omega)) (fun q qp _ qd _=>ordinary mask z hz q qp (qd.trans div)) test (fun _=>rfl)
  have same (t : Coins N j) : Safe (positiveReport N j a ap t) ↔
      SmallPart.safe (cutoff N j) (FastEllipticTreeGate.combined test N N.size (baseCutoff N j) (cutoff N j) N.size a ap fit t) := by
    have eq : Merged (positiveReport N j a ap t)=FastEllipticTreeGate.combined test N N.size (baseCutoff N j) (cutoff N j) N.size a ap fit t := by
      simp only [positiveReport,dif_pos fit]
      rfl
    rw [←eq]
    exact (FastEllipticMergedReport.completeness baseLe _ _).symm
  have eqCount : ((univ : Finset (Coins N j)).filter (fun t=>¬Safe (positiveReport N j a ap t))).card =
      SmallFactorTreePrice.count (fun t=>¬SmallPart.safe (cutoff N j) (FastEllipticTreeGate.combined test N N.size (baseCutoff N j) (cutoff N j) N.size a ap fit t)) := by
    unfold SmallFactorTreePrice.count
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and,same]
  rw [eqCount]
  exact tail.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.size_le_size fit)))

end PrivateExecutedTargetElliptic
#print axioms PrivateExecutedTargetElliptic.price
