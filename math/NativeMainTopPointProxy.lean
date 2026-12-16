module

public import FifthOwnProxy
public import Batteries.Tactic.OpenPrivate
import all FifthOwnProxy

@[expose] public section

/-! Astra 6.2. The capped, shortened top-window proxy at its actual
marked modulus, rather than the modulus-one special case. -/
noncomputable section
namespace NativeMainTopPointProxy
open Filter Real Finset ShortDescent FifthWindowCase FifthRetainedPair
open IntegerInputScales PhysicalGeometricCells
open FifthOwnProxy (proxy fitted)
open private logGap from FifthOwnProxy
open scoped BigOperators Topology Classical
set_option maxRecDepth 15000
set_option maxHeartbeats 5200000
theorem point (rh : RiemannHypothesis) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (q h b : ℕ) (t : ℝ),0<q → q≤childY N → 0<h → (parentV N:ℝ)/2≤b → b≤parentV N →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let d := FifthRadialDensity.ρ N ⌊X⌋₊
    ∀m : ℕ,0≤proxy N h X C m ∧ proxy N h X C m≤2*(D N)^(64*(C+2)+1)*d ∧
      (m.gcd (DeterminantExceptions.modulus (ShortScoreDenominator.z N) h)≤ShortScoreDenominator.U N 2048 →
       X/(childY N:ℝ)^C<m → X/exp (100*ShortScoreDenominator.R N)<m → (m:ℝ)≤X →
       |proxy N h X C m/d-1|≤1/64) := by
  filter_upwards [fitted rh C Cp,FifthRetainedPair.meshCell C Cp,FifthRetainedPair.allWidths C Cp,
    FifthFittedRectangle.meshRoom C Cp,ShortScorePhysicalWidth.fittedCells C 1 Cp.le zero_lt_one,
    IntegerInputScales.geometry] with N law cell widths room cells geo
  intro q h b t qp qY hp strip box t0 t1 height X d m
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have y1 : 1≤childY N := by unfold childY; exact Nat.one_le_pow _ _ (by decide)
  have V1 : 1≤parentV N := by unfold parentV; exact Nat.one_le_pow _ _ (by decide)
  have square : 1≤(parentV N)^2 := Nat.one_le_pow _ _ V1
  have det : q*1≤2*childY N*(parentV N)^2 := by
    rw [mul_one]
    exact qY.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ))).trans
      (Nat.le_mul_of_pos_right _ (zero_lt_one.trans_le square)))
  obtain ⟨_,low,high⟩ := ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2
  have rp : 0<mesh N C := (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le low
  have r1 : mesh N C≤1 := high.trans room.2.1
  let active := ∃i<bins N C,m∈block X (mesh N C) i
  by_cases ok : active
  · obtain ⟨i,ii,inside⟩ := ok
    have wide := widths q h b 1 t qp hp (by decide) strip box det t0 t1 height i ii
    let w : SignedCellTransport.Window 1 := ⟨fun _ => 0,h*1,by omega,node X (mesh N C) (i+1)+1,
      length X (mesh N C) i,wide,1,by decide,0,1,by norm_num⟩
    obtain ⟨f⟩ := cell q h b 1 t qp hp (by decide) strip box det t0 t1 height i ii w rfl rfl rfl
    have idx : f.i=i := by
      have e := f.lower
      have eq := f.start
      change node X (mesh N C) (i+1)+1=f.toFit.x+1 at eq
      have nodeEq : node X (mesh N C) (f.i+1)=node X (mesh N C) (i+1) :=
        e.symm.trans (Nat.add_right_cancel eq).symm
      by_contra ne
      have widthsAt (k : ℕ) (hk : k<bins N C) :=
        widths q h b 1 t qp hp (by decide) strip box det t0 t1 height k hk
      have strict (a b' : ℕ) (ab : a<b') (bnd : b'<bins N C) :
          node X (mesh N C) (b'+1)<node X (mesh N C) (a+1) := by
        have Z := widthsAt b' bnd
        change 2*(h*1)≤node X (mesh N C) b'-node X (mesh N C) (b'+1) at Z
        have mono : node X (mesh N C) b'≤node X (mesh N C) (a+1) :=
          Nat.floor_mono (down X0 rp ab)
        omega
      rcases lt_or_gt_of_ne ne with H|H
      · exact (strict _ _ H ii).ne nodeEq.symm
      · exact (strict _ _ H f.active).ne nodeEq
    have use := law h 1 X w f m X0 (idx.symm ▸ inside)
    refine ⟨use.1,use.2.1,?_⟩
    intro score _typicalBase typical _outer
    apply use.2.2 score
    rw [f.lower,idx]
    have xp := (cells _ _ _ _ _ _ _ f.qp f.hp f.kp f.strip f.box f.det f.slope0 f.slope1 f.height
      f.lo f.hi f.stepMin f.stepMax).1
    change 0<f.toFit.x at xp
    rw [f.lower,idx] at xp
    exact logGap X0 rp r1 xp inside typical
  · have v0 : proxy N h X C m=0 := by
      unfold proxy FifthRetainedPair.residual
      rw [dif_neg ok,sub_self]
    rw [v0]
    have dn : 0≤d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine ⟨le_rfl,mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) dn,?_⟩
    intro _score typical _typicalSmall outer
    apply False.elim (ok ?_)
    apply (covers X0 rp _ _).mpr
    have yp : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt y1)
    have bottom := (ShortScorePhysicalWidth.equalBoundary X0 yp room.1 room.2.1 room.2.2).1
    constructor
    · apply (Nat.floor_lt (div_nonneg X0 (pow_nonneg (by linarith only [rp]) _ ) : 0≤level X (mesh N C) (bins N C))).mpr
      change level X (mesh N C) (bins N C)<(m:ℝ)
      exact lt_of_eq_of_lt bottom typical
    · simp only [node,level,pow_zero,div_one]
      exact (Nat.le_floor outer)

end NativeMainTopPointProxy
