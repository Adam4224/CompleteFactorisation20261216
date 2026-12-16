module

public import PhysicalRectangleRatio
public import NativeClassProposal
public import ClassSamplerPrecision
public import KalaiOuterAcceptance

@[expose] public section

/-! Astra 6.2. The unconditional per-class proposal bounds for the
actual algorithm, including its ordered binary prefix and root cursor. -/
noncomputable section
namespace ExactClassProposalBounds
open KalaiClassLaw KalaiOuterAcceptance KalaiDyadicProposal
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open ClassSamplerPrecision
open scoped BigOperators Classical

def ideal (K : ℕ) : ℝ := 1/(4*denominator K)

private theorem loss (K r n : ℕ) (acc : 2≤r) :
    let L:=PhysicalRectangleRatio.limits K r n
    (1-eps r)^(K+1)*(1-3*eps r)^K≤LiteralRootPhase.debit L.blocks L.trials K := by
  let b:=(PhysicalRectangleRatio.limits K r n).blocks
  have rb : r≤b := by dsimp [b,PhysicalRectangleRatio.limits,FairKalaiRelativeAtoms.blocks];omega
  have e : (1/2:ℝ)^b≤eps r := pow_le_pow_of_le_one (by norm_num) (by norm_num) rb
  have gr : 1-eps r≤FiniteKalaiDistortion.good b := sub_le_sub_left e 1
  have hr : 1-3*eps r≤LiteralRootTables.chance b r := by
    apply le_trans _ (le_max_right _ _)
    change 1-3*eps r≤1-2*(1/2:ℝ)^b-eps r
    linarith only [e]
  have ep:=range acc
  have gp : 0≤1-eps r := by linarith only [ep.2]
  have hp : 0≤1-3*eps r := by linarith only [ep.2]
  have P:=mul_le_mul (pow_le_pow_left₀ gp gr (K+1)) (pow_le_pow_left₀ hp hr K)
    (pow_nonneg hp _) (pow_nonneg (FiniteKalaiDistortion.range_good b).1 _)
  exact P.trans_eq (mul_comm _ _)

theorem native (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N r n : ℕ)
    (large : 3≤scale N) (acc : 2≤r) :
    let K:=scale N
    let L:=PhysicalRectangleRatio.limits K r n
    ∃q, fits q (KalaiBinaryClassCursor.propose rh grh N L) ∧ ∀x : Reduced N,
      lower K r*ideal K≤q.mean (hit x) ∧ q.mean (hit x)≤upper r*ideal K := by
  let K:=scale N
  let L:=PhysicalRectangleRatio.limits K r n
  obtain ⟨q,conn,point⟩:=NativeClassProposal.native rh grh N L
  refine ⟨q,conn,fun x=>?_⟩
  let W:ℝ:=KalaiDyadicProposal.multiplicity x.a
  have posW : 0<W := Nat.cast_pos.mpr (KalaiRootBound.weight_pos x.positive)
  have WH : 0<4*W := mul_pos (by norm_num) posW
  have den : 0<denominator K := mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (labels_nonempty K))) (by positivity)
  have size : x.a≤2^K := (Nat.le_sqrt.mpr (by simpa only [pow_two] using x.leading_square_bound)).trans (scale_covers N)
  let s:=LiteralProposalFront.reader K L
  let mass:=s.mean (LiteralProposalSupport.leading x.a)
  let c:=LiteralRootPhase.debit L.blocks L.trials K
  let g:=1-eps r
  let h:=1-3*eps r
  have F:=PhysicalRectangleRatio.coefficient rh grh K r n large acc x.a size
  change g^11*(W/denominator K)≤mass ∧ mass≤(g^6)⁻¹*(W/denominator K) at F
  have P:=point x
  dsimp only at P
  push_cast at P
  change mass*(c/(4*W))≤q.mean (hit x) ∧ q.mean (hit x)≤mass*(1/(4*W)) at P
  have ep:=range acc
  have gn : 0≤g := by dsimp [g];linarith only [ep.2]
  have hn : 0≤h := by dsimp [h];linarith only [ep.2]
  have lo:=loss K r n acc
  have base : 0≤g^11*(W/denominator K) := mul_nonneg (pow_nonneg gn _) (div_nonneg posW.le den.le)
  have D:=mul_le_mul F.1 (div_le_div_of_nonneg_right lo WH.le)
    (div_nonneg (mul_nonneg (pow_nonneg gn _) (pow_nonneg hn _)) WH.le) (base.trans F.1)
  have U:=mul_le_mul_of_nonneg_right F.2 (div_nonneg zero_le_one WH.le)
  constructor
  · refine le_trans (le_of_eq ?_) (D.trans P.1)
    change (g^(12+K)*h^K)*ideal K=_
    rw [show 12+K=11+(K+1) by omega,pow_add]
    unfold ideal;field_simp [posW.ne',den.ne'] <;> ring
  · refine P.2.trans (U.trans_eq ?_)
    unfold ideal upper
    change (g^6)⁻¹*(W/denominator K)*(1/(4*W))=(g^6)⁻¹*(1/(4*denominator K))
    rw [mul_assoc]
    congr 1
    field_simp [posW.ne',den.ne'] <;> ring

theorem total (q : Reader (Option (Reduced N))) :
    q.mean live=∑x : Reduced N,q.mean (hit x) := by
  rw [←CappedIntervalSupport.sum_mean];congr 1;funext z
  cases z <;> simp [live,hit]

end ExactClassProposalBounds
set_option linter.hashCommand false in
#print axioms ExactClassProposalBounds.native
