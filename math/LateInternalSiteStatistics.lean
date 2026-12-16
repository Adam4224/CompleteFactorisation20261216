module

public import LateInternalSiteProjection
public import PhysicalLateAuxiliaryErrors
import all FifthIncomingPublic
import all PhysicalLateMainDensityTail

@[expose] public section

/-! Astra 6.2. Original-law L² and one-hundredth tail for the actual point-density sum on the entire moving internal box. -/
noncomputable section
namespace LateInternalSiteStatistics
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile NativeLateMainIncoming NativeLateMainRootTape
open NativeWeightedPooledCentre (primeBias)
open LateInternalReferenceBudget (K Kp scale)
open LateInternalBandReference (weight)
open LateInternalPhysicalProjection (total rate)
open OriginalMainCalibration (Mode)
open FifthIncomingPublic (markedMean)
open PhysicalLateCountArithmetic (exceeds)
open LateInternalSiteProjection (sumAt)
open private point from PhysicalLateMainDensityTail
open private markedMono markedScale markedAdd from FifthIncomingPublic
open scoped Classical Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 17000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val:=⟨(incomingData q).1.ne_zero⟩

private theorem scaled {S W a δ : ℝ} (ap : 0<a) (h : |S-W|≤δ*W) : |S/a-W/a|≤δ*(W/a):=by
  rw [←sub_div,abs_div,abs_of_pos ap,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h ap.le

private theorem square {s w b δ : ℝ} (dp : 0≤δ) (du : δ≤1) (b2 : b≤2) (h : |s-w|≤δ*w) :
    (s-b)^2≤8*(w-b)^2+8*δ^2:=by
  have uw : w≤|w-b|+2:=by linarith only [le_abs_self (w-b),b2]
  have t:=mul_le_mul_of_nonneg_left uw dp
  have u:=mul_le_of_le_one_left (abs_nonneg (w-b)) du
  have d:=abs_add_le (s-w) (w-b)
  rw [sub_add_sub_cancel] at d
  have c:|s-b|≤2*|w-b|+2*δ:=by linarith only [d,h,t,u,show δ*(|w-b|+2)=δ*|w-b|+2*δ by ring]
  have cc:=pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs] at cc
  have v:=sq_nonneg (|w-b|-δ)
  have a:=sq_abs (w-b)
  nlinarith only [cc,v,a]

private theorem numeric {r x g δ ε m : ℝ} (h : x≤3*r) (p : 3000000*r≤g) (u : g<ε)
    (s : δ^2≤ε/100) (z : (8*δ^2)*m≤(8*δ^2)*3) (ep : 0<ε) : 8*x+(8*δ^2)*m≤ε:=by
  linarith only [h,p,u,s,z,ep]

private theorem numericTail {r x g : ℝ} (h : x≤3*r) (p : 3000000*r≤g) : 1000000*x≤g:=by linarith

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming k N,q.val≤2^e₀ N →
      ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,∀n,n+2=mainDegree N →
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let e:=e₀ N
      let a:=scale k N e q.val o.ask
      let ν:=markedMean (originalSampler k N large) (M N) f (q:=q.val)
      let S:=fun Q r (t:ZMod q.val)=>sumAt k N e Q r t o.ask/a-primeBias (M N) Q
      0<a ∧ 1/8≤ν (fun _ _ _ _=>1) ∧ ν (fun Q r t _=>(S Q r t)^2)≤ε ∧
        ν (fun Q r t _=>exceeds (1/100) (S Q r t))≤(D N)^(-7*B N):=by
  let δ:=min (1/1000) (ε/100)
  have dp:0<δ:=lt_min (by norm_num) (by positivity)
  have du:δ≤1/1000:=min_le_left _ _
  have dl:δ≤1:=du.trans (by norm_num)
  have ds:δ^2≤ε/100:=(by simpa only [pow_two] using mul_le_of_le_one_right dp.le dl : δ^2≤δ).trans (min_le_right _ _)
  have gp:0<1/K^2:=one_div_pos.mpr (sq_pos_of_pos Kp)
  filter_upwards [LateInternalSiteProjection.weighted late rh grh e₀ fit ω ω0,
    LateInternalSiteProjection.compare late rh grh ω δ ω0 dp,fit,NativeLateMainMark.original late rh,
    LateInternalPhysicalProjection.price (1/K^2) 3000000 gp (by norm_num),
    (PhysicalLateAuxiliaryErrors.decay 0).2.1.eventually (gt_mem_nhds ep),
    FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 32]
    with N weightBound compare good mark priced small many
  intro q qc o n dn large f e a ν S
  let W:=fun Q r (t:ZMod q.val)=>total k N e q.val Q r t (weight k N e q.val o.ask)
  let R:=fun Q r (t:ZMod q.val) (_ : List (Option ℤ))=>(W Q r t/a-primeBias (M N) Q)^2
  have ⟨ap,mass,energy⟩:=weightBound q qc o n dn large f
  let u:=originalSampler k N large
  have upper:ν (fun _ _ _ _=>1)≤3:=(mark n dn q large f).2.1
  have near (Q r) (hQ:Q∈fieldPrimes (M N)) (hr:r∈offsets (M N)) (t : ZMod q.val) :=
    scaled ap (compare e good q qc o Q r hQ hr t)
  have bound:=markedMono u (M N) f (fun Q r t _=>(S Q r t)^2)
    (fun Q r t xs=>8*R Q r t xs+(8*δ^2)*1) (fun Q hQ r hr t _ _ =>by
      simpa only [mul_one] using square dp.le dl (NativeJointRoutedBound.bias many hQ).2 (near Q r hQ hr t))
  have tail:=markedMono u (M N) f (fun Q r t _=>exceeds (1/100) (S Q r t))
    (fun Q r t xs=>1000000*R Q r t xs) (fun Q hQ r hr t _ _ =>by
      have p:=point (c:=1) zero_lt_one (NativeJointRoutedBound.bias many hQ).2 dp.le du (near Q r hQ hr t)
      simpa only [div_one,one_mul,one_pow] using p)
  rw [markedAdd,markedScale,markedScale] at bound
  rw [markedScale] at tail
  change ν (fun Q r t _=>(S Q r t)^2)≤8*ν R+(8*δ^2)*ν (fun _ _ _ _=>1) at bound
  have z:=mul_le_mul_of_nonneg_left upper (mul_nonneg (by norm_num : (0:ℝ)≤8) (sq_nonneg δ))
  have x:ν R≤3*rate N (1/K^2):=energy
  change 3000000*rate N (1/K^2)≤(D N)^(-7*B N) at priced
  change (D N)^(-7*B N)<ε at small
  refine ⟨ap,mass,bound.trans ?_,tail.trans ?_⟩
  · exact numeric x priced small ds z ep
  · exact numericTail x priced
end LateInternalSiteStatistics
#print axioms LateInternalSiteStatistics.original
