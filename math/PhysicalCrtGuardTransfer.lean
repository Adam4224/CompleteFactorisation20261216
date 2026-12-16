module

public import PhysicalRootGuardPrice
public import NativeProbeActualMetadata
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. The original integer coefficient law keeps a returned
field with probability 1-exp(-K H), uniformly on all compatible
root systems in the printed main range or fixed auxiliary range. -/
noncomputable section
namespace PhysicalCrtGuardTransfer
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation CompatibleFiniteRoots PhysicalAcceptedMoments PhysicalRootGuardPrice
open AuxiliaryPrintedScales AuxiliaryPrintedProfile
open private slotOverhead from OriginalPhysicalSetupPool
open scoped BigOperators Classical Topology
variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem mod_le_index (g : System ι n) (nonempty : ∀i,0<g.r i) : g.modulus≤g.index := by
  refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
  intro i _
  exact (pow_one (g.p i)).symm.le.trans (Nat.pow_le_pow_right (g.prime i).out.pos (show 1≤g.r i from nonempty i))


private theorem conditions {N d σ : ℕ} (g : System ι d) (rough : MainPrivateGenusLimit.Rough N)
    (large : 4096≤N.size) (dj : d≤N.size) (sp : 0<σ)
    (bits : (N.size:ℝ)+1≤exp (H N)) (ig : log (g.index:ℝ)≤log (Y N))
    (mv : g.modulus≤g.index) (gap : log (g.modulus:ℝ)+H N≤log (σ:ℝ)) :
    g.modulus.Coprime N ∧ 2≤(σ:ℝ)/g.modulus ∧ log (1024*((d:ℝ)+1))≤Real.pi*((σ:ℝ)/g.modulus)^2 ∧
      (g.index:ℝ)≤exp ((N.size:ℝ)^2) := by
  let j:=(N.size:ℝ)
  have jl : 4096≤j := Nat.cast_le.mpr large
  have j1 : 1≤j := by linarith only [jl]
  have jp : 0<j := zero_lt_one.trans_le j1
  have sr : 0<(σ:ℝ) := Nat.cast_pos.mpr sp
  have mr : 0<(g.modulus:ℝ) := Nat.cast_pos.mpr g.modPos
  have ir : 0<(g.index:ℝ) := Nat.cast_pos.mpr g.idxPos
  have yr : 0<Y N := pow_pos (by norm_num) _
  have idx : (g.index:ℝ)≤Y N := (log_le_log_iff ir yr).mp ig
  have idxNat : g.index≤2^topBits N := by unfold Y at idx;exact_mod_cast idx
  have cop : g.modulus.Coprime N := Nat.coprime_of_dvd (fun p pr div=>rough p pr ((Nat.le_of_dvd g.modPos div).trans (mv.trans idxNat)))
  have logj : j≤exp (H N) := by dsimp only [j];linarith only [bits]
  have divide : exp (H N)≤(σ:ℝ)/g.modulus := (le_log_iff_exp_le (div_pos sr mr)).mp (by
    rw [log_div sr.ne' mr.ne'];linarith only [gap])
  have jratio := logj.trans divide
  have db : (d:ℝ)≤j := Nat.cast_le.mpr dj
  have arg : 0<1024*((d:ℝ)+1) := by positivity
  have first := log_le_sub_one_of_pos arg
  have high:=mul_le_mul_of_nonneg_right jl jp.le
  have power := pow_le_pow_left₀ jp.le jratio 2
  have pi := le_mul_of_one_le_left (sq_nonneg ((σ:ℝ)/g.modulus)) (by linarith only [Real.pi_gt_three] : 1≤Real.pi)
  have top : topBits N≤N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have topR : (topBits N:ℝ)≤j := Nat.cast_le.mpr top
  have l2 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have wk:=mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (topBits N):0≤(topBits N:ℝ))
  have id : log (Y N)=(topBits N:ℝ)*log 2 := log_pow _ _
  refine ⟨cop,(by linarith only [jl] : (2:ℝ)≤j).trans jratio,?_,?_⟩
  · nlinarith only [first,high,db,power,pi,jl]
  · apply (log_le_iff_le_exp ir).mp
    change log (g.index:ℝ)≤j^2
    linarith only [ig,id,wk,topR,le_self_pow₀ j1 (by decide : (2:ℕ)≠0)]

theorem main (K : ℝ) (kp : 0<K) : ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀{n M Q r : ℕ},n+2=mainDegree N → ∀{b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
    Q∈fieldPrimes M → r∈offsets M → IsUnit (Q:ZMod N) → ∀(g : System ι (n+2)),
    (∀i,0<g.r i) → g.index≤PhysicalRootIndexRoom.cap N →
    ∀(sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size),
    1-(rootLaw g (ShortScorePhysicalWidth.sigma N) N.size sp jp).prob (accept (N:=N) Q r (base.form Q r))≤exp (-(K*H N)) := by
  filter_upwards [PhysicalRootIndexRoom.ranges,PhysicalRootGuardPrice.main K kp,slotOverhead,
    scaleTop.eventually_ge_atTop 200,timeTop.eventually_gt_atTop 0,FifthOwnSeparated.coefficientPrices,
    InputDegreeScale.sizeTop.eventually_ge_atTop 4096] with N range price bits xl hp sizes large
  intro ne odd rough n M Q r dn b base q o qu g nonempty ic sp jp
  have mi:=mod_le_index g nonempty
  have l:=log_le_log (Nat.cast_pos.mpr g.idxPos : (0:ℝ)<g.index) (Nat.cast_le.mpr ic)
  have ml:=log_le_log (Nat.cast_pos.mpr g.modPos : (0:ℝ)<g.modulus) (Nat.cast_le.mpr mi)
  have room : 200*H N≤workScale N := mul_le_mul_of_nonneg_right xl hp.le
  have ij : log (g.index:ℝ)≤log (Y N) := by rw [Y,log_pow];linarith only [range.2,l,room,hp]
  have deg : n+2≤N.size := by rw [dn];exact (Nat.le_mul_of_pos_left _ (by decide : 0<8)).trans sizes.2.1
  obtain ⟨cop,flat,width,imax⟩:=conditions g rough large deg sp bits ij mi
    (by linarith only [ml,l,room,range.1])
  exact (rejection base q o qu odd g cop N.size _ sizes.1 sp deg flat width imax (Y N) (pow_pos (by norm_num) _)
    (prime_floor rough)).trans (price g.modulus g.modPos (mi.trans ic))

theorem auxiliary (K C : ℝ) (kp : 0<K) (cp : 0≤C) : ∀ᶠ N : ℕ in atTop,∀[NeZero N],
    Odd N → MainPrivateGenusLimit.Rough N → ∀{n M Q r : ℕ},n+2=ActualFieldDegree.degree AuxiliaryPrintedProfile.d N →
    ∀{b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),Q∈fieldPrimes M → r∈offsets M →
    IsUnit (Q:ZMod N) → ∀(g : System ι (n+2)),(∀i,0<g.r i) → log (g.index:ℝ)≤C*H N →
    ∀(jp : 0<N.size),1-(rootLaw g (noise N) N.size (Nat.pow_pos (by decide)) jp).prob
      (accept (N:=N) Q r (base.form Q r))≤exp (-(K*H N)) := by
  filter_upwards [PhysicalRootGuardPrice.aux K C kp cp,slotOverhead,scaleTop.eventually_ge_atTop (2*C+1),
    timeTop.eventually_gt_atTop 0,mainRanges,NativeProbeActualMetadata.degree_half_eventually
      AuxiliaryPrintedProfile.constants.1.le,InputDegreeScale.sizeTop.eventually_ge_atTop 4096,
    AuxiliaryPhysicalPair.noiseDominates 1 (C+1) (by norm_num) (by linarith only [cp])]
    with N price bits scale hp ranges degree large noisePrice
  intro ne odd rough n M Q r deg b base hq hr qu g counts cap jp
  have room : (2*C+1)*H N≤workScale N := mul_le_mul_of_nonneg_right scale hp.le
  have small : log (g.index:ℝ)≤log (Y N) := by
    rw [Y,log_pow];nlinarith only [ranges.1,room,cap,hp,mul_nonneg cp hp.le]
  have mi:=mod_le_index g counts
  have ml:=log_le_log (Nat.cast_pos.mpr g.modPos : (0:ℝ)<g.modulus) (Nat.cast_le.mpr mi)
  have md := ml.trans cap
  have size : n+2≤N.size := by omega
  have sp : 0<noise N := Nat.pow_pos (by decide)
  obtain ⟨cop,flat,width,imax⟩:=conditions g rough large size sp bits small mi
    (by linarith only [md,noisePrice.1])
  exact (rejection base hq hr qu odd g cop N.size _ ((by decide : 64≤4096).trans large) sp size flat width imax
    (Y N) (pow_pos (by norm_num) _) (prime_floor rough)).trans (price _ g.modPos md)


end PhysicalCrtGuardTransfer
#print axioms PhysicalCrtGuardTransfer.main
