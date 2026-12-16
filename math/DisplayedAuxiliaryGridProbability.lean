module

public import AuxiliaryRationalGridException
public import AuxiliaryRationalCells

@[expose] public section

/-! Astra 6.2. A simultaneous squared-population bound on the actual
two-coordinate grid, under the original law of all twenty boxes. -/
noncomputable section
namespace DisplayedAuxiliaryGridProbability
open AuxiliaryGridMoment
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryTaggedPopulation
open AuxiliaryTaggedEnergy AuxiliaryTaggedGrid AuxiliaryOriginalMoment RationalGridEnergy
open AuxiliaryFieldGeometry AuxiliaryActualBudget
open scoped Topology Classical BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests r N q p →
    let M := height d N
    let V := alphabet d (value r.width) N
    let y := alphabet mainD a N
    let j := mesh N
    avg q M (AuxiliaryRationalGridException.bad (q:=q) p y j M V)≤exp (-(70/100:ℝ)*H N) := by
  obtain ⟨C,C0,integrate⟩ := AuxiliaryTaggedGrid.integrated grh
  have m := heightTop d constants.1
  filter_upwards [AuxiliaryFieldAllowance.actual row C0,AuxiliaryActualBudget.actual rh row,
    AuxiliaryActualBudget.trueReference rh row,requestCaps row,m.eventually_ge_atTop 32,m.eventually priceSmall,
    AuxiliaryActualBudget.space d (value r.width) constants.1 (realRow row).1,
    AuxiliaryActualBudget.space mainD 2048 constants.2.2.1 (by norm_num),
    AuxiliaryActualBudget.space mainD a constants.2.2.1 constants.2.1,
    AuxiliaryRationalCells.numerators rh row,AuxiliaryRationalCells.denominators rh row,
    MainInternalRationalCells.meshLog (show (0:ℝ)<1/1000 by norm_num),meshRanges,timeTop.eventually_gt_atTop 0]
    with N allow paid floor caps mp pm Vc cap ac An Bn meshL meshInfo Hn
  intro q p inst pp pc cond req M V y j
  have jp : 0<j := (by decide : 0<2).trans_le meshInfo.1
  have jr : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have j2 := pow_pos jr 2
  have z := caps q p (NeZero.pos q) pp req
  have sh := max_le (max_le (z.2.2.trans cap.2) (z.2.1.trans cap.2)) (max_le ac.2 Vc.2)
  have e0 : 0<envSize M := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le mp) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le mp))))).trans_le (envLower rh mp pm)
  have small : (j:ℝ)^2≤exp ((1/100:ℝ)*H N) := by
    apply (log_le_log_iff j2 (exp_pos _)).mp
    rw [log_pow,log_exp]
    change log (j:ℝ)≤1/1000*H N at meshL
    norm_num only [Nat.cast_ofNat]
    linarith only [meshL,Hn]
  have proj : (j:ℝ)^2≤ref r N q p := small.trans ((exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num : (1/100:ℝ)≤72/100) Hn.le)).trans (floor q p pp cond req))
  have kind := cond.imp_right And.left
  have energy := normalized (by omega : 0<3*M/4) e0 (integrate q p y j M V jp (Nat.pow_pos (by decide))
    ((by decide : 0<32).trans_le mp) pp kind pc sh)
  apply AuxiliaryRationalGridException.finite (C:=C) jp ((exp_pos _).trans_le (floor q p pp cond req))
  · intro Q hQ t _ i _ k _
    exact cellUpper kind mp hQ C0 (An q p pp z.2.2 cond i) (Bn q p k)
      ((one_le_div j2).mpr proj) (allow q p (NeZero.pos q) z.2.1 Q hQ) t

  · have j4:=pow_pos jr 4
    have grow : (j:ℝ)^4≤exp ((1/100:ℝ)*H N) := by
      apply (log_le_log_iff j4 (exp_pos _)).mp
      rw [log_pow,log_exp]
      change log (j:ℝ)≤1/1000*H N at meshL
      norm_num only [Nat.cast_ofNat]
      linarith only [meshL,Hn]
    have bill : exp (-(71/100:ℝ)*H N)*(j:ℝ)^4≤exp (-(70/100:ℝ)*H N) :=
      (mul_le_mul_of_nonneg_left grow (exp_pos _).le).trans_eq (by rw [←exp_add];congr 1;ring)
    apply energy.trans ((paid q p pp cond req).trans ((le_div_iff₀ j4).mpr ?_))
    calc
      _ = (exp (-(71/100:ℝ)*H N)*(j:ℝ)^4)*(ref r N q p)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bill (sq_nonneg _)

end DisplayedAuxiliaryGridProbability
set_option linter.hashCommand false in
#print axioms DisplayedAuxiliaryGridProbability.actual
