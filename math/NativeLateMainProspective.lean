module

public import NativeLateMainProjection
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. The prospective complete incoming density sum on the true
late main tape, with explicit original and retained normalization. -/
noncomputable section
namespace NativeLateMainProspective

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule (childCeiling actualGuards)
open NativeLateMainIncoming NativeLateMainRootTape
open NativeLateMainProjection
open MainRoutedSchedule (Bands)
open FifthOwnRationalPopulation (mesh meshRanges)
open FifthIncomingNormalization (M)
open FifthIncomingPublic (markedMean)
open NativeWeightedPooledCentre (primeBias)
open PhysicalAcceptedMoments (accept)
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology
open private markedMono markedScale markedAdd from FifthIncomingPublic
set_option maxRecDepth 18500
set_option maxHeartbeats 8500000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

private theorem squarePrice {T S c b δ : ℝ}
    (c0 : 0≤c) (b0 : 0≤b) (b2 : b≤2) (δ0 : 0≤δ) (δ1 : δ≤1)
    (near : |T-S|≤δ*S) :
    (T-c*b)^2≤6*(S-c*b)^2+16*δ^2*c^2 := by
  have u := pow_le_pow_left₀ (abs_nonneg (T-S)) near 2
  rw [sq_abs,mul_pow] at u
  have α : (T-c*b)^2≤2*(S-c*b)^2+2*(T-S)^2 := by nlinarith only [sq_nonneg ((S-c*b)-(T-S))]
  have β : S^2≤2*(S-c*b)^2+2*(c*b)^2 := by nlinarith only [sq_nonneg (S-2*(c*b))]
  have bprice : (c*b)^2≤4*c^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg c0 b0) (mul_le_mul_of_nonneg_left b2 c0) 2
    exact h.trans_eq (by ring)
  have β' : S^2≤2*(S-c*b)^2+8*c^2 := β.trans (by linarith only [bprice])
  have κ := mul_le_mul_of_nonneg_left β' (sq_nonneg δ)
  have δsq : δ^2≤1 := (pow_le_pow_left₀ δ0 δ1 2).trans_eq (by norm_num)
  have d := mul_le_mul_of_nonneg_right δsq (sq_nonneg (S-c*b))
  nlinarith only [α,u,κ,d]

theorem rawEnergy {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀n,n+2=mainDegree N → ∀(large : 64≤N.size)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let u := originalSampler k N large
      let c := scale k N i s q.val
      0<c ∧ markedMean u (M N) f (fun Q r t _=>(densityGap k N i s q.val Q r t)^2)≤
        (1152/(mesh N:ℝ)^2+48*(reserve N)^2)*c^2 := by
  filter_upwards [weightedEnergy late rh grh,densityCompare late rh,NativeLateMainMark.original late rh,
    actualGuards late,geometry] with N w near mark gate geo
  intro i s hs q hq n d large f u c
  obtain ⟨cp,energy⟩ := w i s hs q hq n d large f
  let δ := reserve N
  have δ0 : 0≤δ := by
    dsimp only [δ,reserve,OriginalScalarScoreTypical.delta]
    exact mul_nonneg (by norm_num) (div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num))
  have δ1 : δ≤1 := by
    have h := rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)
    dsimp only [δ,reserve,OriginalScalarScoreTypical.delta]
    linarith only [h]
  have m := (mark n d q large f).2.1
  let R := fun Q r (t : ZMod q.val) (_ : List (Option ℤ))=>(weightedGap k N i s q.val Q r t)^2
  let T := fun Q r (t : ZMod q.val) (_ : List (Option ℤ))=>(densityGap k N i s q.val Q r t)^2
  let one := fun (_ _ : ℕ) (_ : ZMod q.val) (_ : List (Option ℤ)) => (1:ℝ)
  have mu : markedMean u (M N) f one≤3 := m
  have aim := markedMono u (M N) f T (fun Q r t xs=>6*R Q r t xs+(16*δ^2*c^2)*one Q r t xs)
    (fun Q hQ r hr t _ _=>by
      have b := NativeJointRoutedBound.bias (gate i s hs).fieldLarge hQ
      change (densityGap k N i s q.val Q r t)^2≤6*(weightedGap k N i s q.val Q r t)^2+ (16*δ^2*c^2)*1
      rw [mul_one]
      exact squarePrice cp.le (zero_le_one.trans b.1) b.2 δ0 δ1 (near i s hs q hq Q hQ r hr t))
  rw [markedAdd,markedScale,markedScale] at aim
  have a := mul_le_mul_of_nonneg_left energy (by norm_num : (0:ℝ)≤6)
  have b := mul_le_mul_of_nonneg_left mu (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16) (sq_nonneg δ)) (sq_nonneg c))
  refine ⟨cp,aim.trans ((add_le_add a b).trans_eq ?_)⟩
  change 6*(192*c^2/(mesh N:ℝ)^2)+(16*δ^2*c^2)*3=_
  ring

private theorem reservePrice : ∀ᶠ N : ℕ in atTop,
    (reserve N)^2≤(D N)^(-(1/2:ℝ)) := by
  filter_upwards [geometry] with N g
  have D0 := zero_lt_one.trans_le g.1
  unfold reserve OriginalScalarScoreTypical.delta
  have eq : ((D N)^(-(1/4:ℝ)))^2=(D N)^(-(1/2:ℝ)) := by
    rw [←rpow_natCast,←rpow_mul D0.le]
    norm_num
  have z := rpow_nonneg D0.le (-(1/2:ℝ))
  calc
    _ = ((D N)^(-(1/4:ℝ)))^2/64 := by ring
    _ ≤ (D N)^(-(1/2:ℝ)) := by rw [eq]; linarith only [z]

theorem normalizedEnergy {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀n,n+2=mainDegree N → ∀(large : 64≤N.size)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let u := originalSampler k N large
      let c := scale k N i s q.val
      let ν := markedMean u (M N) f (q:=q.val)
      let mass := ν (fun _ _ _ _=>1)
      0<c ∧ (1:ℝ)/8≤mass ∧
      ν (fun Q r t _=>(densityGap k N i s q.val Q r t)^2)/(mass*c^2)≤ε := by
  filter_upwards [rawEnergy late rh grh,reservePrice,NativeRoutedRelativeEnergy.common,
    NativeRoutedRelativeEnergy.small 9600 ε εp,NativeLateMainMark.original late rh] with
    N energy reserve grid eps mark
  intro i s hs q hq n d large f u c ν mass
  obtain ⟨cp,h⟩ := energy i s hs q hq n d large f
  have ml : 1/8≤mass := (mark n d q large f).1
  have mp : 0<mass := (by norm_num : (0:ℝ)<1/8).trans_le ml
  refine ⟨cp,ml,(div_le_iff₀ (mul_pos mp (sq_pos_of_pos cp))).mpr ?_⟩
  have j := mul_le_mul_of_nonneg_left grid.2 (by norm_num : (0:ℝ)≤1152)
  rw [mul_one_div] at j
  have p := mul_le_mul_of_nonneg_left reserve (by norm_num : (0:ℝ)≤48)
  have a : 1152/(mesh N:ℝ)^2+48*(NativeLateMainProjection.reserve N)^2≤ε/8 := by
    linarith only [j,p,eps]
  have b := mul_le_mul_of_nonneg_right a (sq_nonneg c)
  have ratio := mul_le_mul_of_nonneg_left ml εp.le
  have pay : ε/8*c^2≤ε*(mass*c^2) := by
    have h := mul_le_mul_of_nonneg_right ratio (sq_nonneg c)
    linarith only [h,show ε*(1/8)*c^2=ε/8*c^2 by ring,
      show ε*mass*c^2=ε*(mass*c^2) by ring]
  exact h.trans (b.trans pay)

end NativeLateMainProspective
