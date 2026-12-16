module

public import NativeLateMainProspective
public import PhysicalLateCountArithmetic
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. Tight rational tolerance for the complete weighted density on late main source bands, at the actual prime bias. -/
noncomputable section
namespace PhysicalLateMainDensityTail
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Bands)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape NativeLateMainProjection
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (mesh meshRanges)
open FifthIncomingPublic (markedMean)
open NativeWeightedPooledCentre (primeBias)
open PhysicalLateCountArithmetic (exceeds)
open private markedMono markedScale from FifthIncomingPublic
open scoped Classical Topology
set_option maxHeartbeats 4500000
set_option maxRecDepth 13000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

private theorem point {S W c b δ : ℝ} (cp : 0<c) (b2 : b≤2) (δ0 : 0≤δ) (δu : δ≤1/1000)
    (near : |S-W|≤δ*W) : exceeds (1/100) (S/c-b)≤(1000000/c^2)*(W-c*b)^2:=by
  have nneg:=mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤1000000) (sq_nonneg c)) (sq_nonneg (W-c*b))
  unfold exceeds
  split
  · rename_i far
    have large : c/1000≤|W-c*b|:=by
      by_contra! small
      have upper : W≤3*c:=by linarith only [le_abs_self (W-c*b),small,mul_le_mul_of_nonneg_left b2 cp.le,cp]
      have p:=mul_le_mul_of_nonneg_left upper δ0
      have u:=mul_le_mul_of_nonneg_right δu (show 0≤3*c by linarith only [cp])
      have tr:=abs_add_le (S-W) (W-c*b)
      rw [show S-W+(W-c*b)=S-c*b by ring] at tr
      have z : |(S-c*b)/c|≤1/100:=by
        rw [abs_div,abs_of_pos cp]
        apply (div_le_iff₀ cp).mpr
        linarith only [tr,near,p,u,small,cp]
      rw [show (S-c*b)/c=S/c-b by field_simp [cp.ne']] at z
      exact not_le_of_gt far z
    have z:=pow_le_pow_left₀ (div_nonneg cp.le (by norm_num)) large 2
    rw [sq_abs,div_pow] at z
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos cp)).mpr
    have mult:=(div_le_iff₀ (by norm_num : (0:ℝ)<1000^2)).mp z
    simpa only [one_mul,show (1000:ℝ)^2=1000000 by norm_num,mul_comm ((W-c*b)^2)] using mult
  · exact nneg

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀n,n+2=mainDegree N → ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let c:=scale k N i s q.val
      let ν:=markedMean (originalSampler k N large) (M N) f (q:=q.val)
      ν (fun Q r t _=>exceeds (1/100) (densitySum k N i s q.val Q r t/c-primeBias (M N) Q))≤(D N)^(-7*B N):=by
  have little:=((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp Dtop).eventually
    (gt_mem_nhds (show (0:ℝ)<1/1000 by norm_num))
  filter_upwards [weightedEnergy late rh grh,densityCompare late rh,actualGuards late,little,geometry,
    OriginalWeightedExcess.meshPrices 7 1 1 (by norm_num) (by norm_num) zero_lt_one,
    meshRanges,Dtop.eventually_ge_atTop 192000000] with N energy cmp guards small geo meshPrice meshInfo largeD
  intro i s band q qc n deg large f c ν
  let u:=originalSampler k N large
  have ⟨cp,square⟩:=energy i s band q qc n deg large f
  let R:=fun Q r (t : ZMod q.val) (_ : List (Option ℤ))=>(weightedGap k N i s q.val Q r t)^2
  let hit:=fun Q r (t : ZMod q.val) (_ : List (Option ℤ))=>exceeds (1/100) (densitySum k N i s q.val Q r t/c-primeBias (M N) Q)
  have dp:=zero_lt_one.trans_le geo.1
  have z0 : 0≤NativeLateMainProjection.reserve N:=by unfold NativeLateMainProjection.reserve OriginalScalarScoreTypical.delta;positivity
  have zu : NativeLateMainProjection.reserve N≤1/1000:=by
    unfold NativeLateMainProjection.reserve OriginalScalarScoreTypical.delta
    change (D N)^(-(1/4:ℝ))<1/1000 at small
    linarith only [small]
  have θ:=markedMono u (M N) f hit (fun Q r t xs=>(1000000/c^2)*R Q r t xs) (fun Q hQ r hr t _ _=>
    point cp (NativeJointRoutedBound.bias (guards i s band).fieldLarge hQ).2 z0 zu (cmp i s band q qc Q hQ r hr t))
  rw [markedScale] at θ
  have cost:=θ.trans (mul_le_mul_of_nonneg_left square (div_nonneg (by norm_num : (0:ℝ)≤1000000) (sq_nonneg c)))
  have eq : 1000000/c^2*(192*c^2/(mesh N:ℝ)^2)=192000000*(1/(mesh N:ℝ)^2):=by
    have cc : c^2≠0:=pow_ne_zero 2 cp.ne'
    calc
      _ = (1000000*192)*((c^2)⁻¹*c^2)*(1/(mesh N:ℝ)^2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ cc];ring
  have J : (1:ℝ)≤mesh N:=Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshInfo.1)
  have j0:=zero_lt_one.trans_le J
  have inv : 1/(mesh N:ℝ)^2≤(D N)^(-(7*B N+1)):= (div_le_div_of_nonneg_left zero_le_one j0 (le_self_pow₀ J (by decide))).trans meshPrice.2.1
  apply cost.trans
  rw [eq]
  have pay:=mul_le_mul largeD inv (div_nonneg zero_le_one (sq_nonneg (mesh N:ℝ))) dp.le
  apply pay.trans_eq
  nth_rw 1 [←rpow_one (D N)]
  rw [←rpow_add dp]
  congr 1
  ring

end PhysicalLateMainDensityTail
#print axioms PhysicalLateMainDensityTail.original
