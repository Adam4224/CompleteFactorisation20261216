module

public import NativeLateMainSchedule

@[expose] public section

/-! Astra 6.2. All five private bands in the actual rounded limiting main
schedule. The tag windows and the prime ranges of the input stay fixed. -/
noncomputable section
namespace NativeLateMainSchedule

open Filter Real Finset IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (workScale workTop mainRanges)
open FifthHighBoxes (E)
open MainRoutedSchedule (Bands route xfrac smallTime windowBounds)
open scoped Topology Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

theorem highApprox {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ i : ℕ,
    MainRoutedSchedule.slope^i*(topBits N:ℝ)≤highBits k N i ∧
    (highBits k N i:ℝ)≤MainRoutedSchedule.slope^i*(topBits N:ℝ)+(i:ℝ)*(topBits N:ℝ)/1000000 := by
  filter_upwards [smallTime] with N ⟨Ebig,T,_,_⟩
  have B := baseSmall late T
  intro i
  induction i with
  | zero => simp [highBits]
  | succ i ih =>
    have ⟨l,u⟩ := nextApprox (e:=highBits k N i) late Ebig T B
    have s0 : 0≤MainRoutedSchedule.slope := by norm_num [MainRoutedSchedule.slope]
    have s1 : MainRoutedSchedule.slope≤1 := by norm_num [MainRoutedSchedule.slope]
    have h := mul_le_mul_of_nonneg_left ih.1 s0
    have iU := mul_le_mul_of_nonneg_left ih.2 s0
    have c := mul_le_mul_of_nonneg_right s1
      (show 0≤(i:ℝ)*(topBits N:ℝ)/1000000 by positivity)
    simp only [highBits]
    rw [pow_succ',Nat.cast_succ]
    constructor
    · simpa only [mul_assoc] using h.trans l
    · linarith only [u,iU,c,show MainRoutedSchedule.slope*(MainRoutedSchedule.slope^i*(topBits N:ℝ)+(i:ℝ)*(topBits N:ℝ)/1000000)
        =MainRoutedSchedule.slope*(MainRoutedSchedule.slope^i*(topBits N:ℝ))+MainRoutedSchedule.slope*((i:ℝ)*(topBits N:ℝ)/1000000) by ring,
        show MainRoutedSchedule.slope*MainRoutedSchedule.slope^i*(topBits N:ℝ)=MainRoutedSchedule.slope*(MainRoutedSchedule.slope^i*(topBits N:ℝ)) by ring,
        show ((i:ℝ)+1)*(topBits N:ℝ)/1000000=
          (i:ℝ)*(topBits N:ℝ)/1000000+(topBits N:ℝ)/1000000 by ring]

theorem highAssumption {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀i≤4,
    (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ)<highBits k N i := by
  filter_upwards [highApprox late,smallTime] with N lev ⟨Ebig,_,_,sw⟩
  intro i hi
  have E0 : 0<(topBits N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<100000000).trans_le Ebig)
  have p : MainRoutedSchedule.slope^4≤MainRoutedSchedule.slope^i := pow_le_pow_of_le_one (by norm_num [MainRoutedSchedule.slope]) (by norm_num [MainRoutedSchedule.slope]) hi
  have big := mul_le_mul_of_nonneg_right p E0.le
  have gap : (topBits N:ℝ)/1000<MainRoutedSchedule.slope^4*(topBits N:ℝ) := by
    have h : (1/1000:ℝ)<MainRoutedSchedule.slope^4 := by norm_num [MainRoutedSchedule.slope]
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm] using mul_lt_mul_of_pos_right h E0
  have sw' : ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ)≤(topBits N:ℝ)/1000 := by
    have t : ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ)≤((topBits N/1000:ℕ):ℝ) := Nat.cast_le.mpr sw
    exact t.trans (Nat.cast_div_le)
  exact_mod_cast sw'.trans_lt (gap.trans_le (big.trans (lev i).1))



theorem agreeHigh {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ i≤5,
    levelBits k N i=highBits k N i := by
  filter_upwards [highAssumption late] with N high
  intro i
  induction i with
  | zero => simp [levelBits,highBits]
  | succ i ih =>
    intro h
    have I : i≤4 := by omega
    simp only [levelBits,highBits,ih (by omega : i≤5),nextBits,theta,if_pos (high i I)]

theorem levelsApprox {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ i≤5,
    MainRoutedSchedule.slope^i*(topBits N:ℝ)≤levelBits k N i ∧
    (levelBits k N i:ℝ)≤MainRoutedSchedule.slope^i*(topBits N:ℝ)+
      (i:ℝ)*(topBits N:ℝ)/1000000 := by
  filter_upwards [agreeHigh late,highApprox late] with N h a
  intro i hi
  rw [h i hi]
  exact a i

theorem highAtRoute {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ i≤4,
    (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ)<levelBits k N i := by
  filter_upwards [agreeHigh late,highAssumption late] with N h a
  intro i hi
  rw [h i (by omega)]
  exact a i hi

private theorem cert (j : Fin 5) :
    let i := route j
    let lo := MainRoutedSchedule.slope^i
    let ch := MainRoutedSchedule.slope^(i+1)+((i+1:ℕ):ℝ)/1000000
    let vLo := (5001/10000:ℝ)*lo
    let vHi := (5001/10000:ℝ)*(lo+(i:ℝ)/1000000)+1/1000000
    i≤4 ∧
    ch+1/10000≤xfrac j-1/1000000 ∧ xfrac j+1/10000≤lo ∧
    ch+1/1000≤vLo ∧ ch≤41/100 ∧
    1/100≤vLo ∧ vHi≤501/1000 ∧
    xfrac j+1/2500≤2*vLo ∧ ch+1/100≤2*vLo ∧
    (j=3 → xfrac j+1/1000≤vLo) ∧
    (j≠3 → vHi+1/1000≤xfrac j-1/1000000) := by
  fin_cases j <;> norm_num [route,xfrac,MainRoutedSchedule.slope,Matrix.cons_val_succ] <;> decide

structure BandBounds (k N : ℕ) (j : Fin 5) (s : ℕ) : Prop where
  routeHigh : (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ)<levelBits k N (route j)
  routeLow : childCeiling k N j < 2^(s-1)
  routeUpper : 2^s ≤ sourceCeiling k N j
  rootFits : childCeiling k N j ≤ sourceWidth k N j/2
  widthSmall : log (sourceWidth k N j:ℝ)≤(501/1000:ℝ)*E (topBits N)
  widthLarge : E (topBits N)/100≤log (sourceWidth k N j:ℝ)
  rootSmall : log (childCeiling k N j:ℝ)≤(41/100:ℝ)*E (topBits N)
  denominatorBelow : j≠3 → sourceWidth k N j<2^(s-1)
  denominatorAbove : j=3 → 2^s≤sourceWidth k N j/2
  ownVolume : workScale N/5000≤2*log (sourceWidth k N j:ℝ)-E s
  pooledVolume : workScale N/200≤2*log (sourceWidth k N j:ℝ)-log (childCeiling k N j:ℝ)

theorem actualBands {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀j s,Bands N j s → BandBounds k N j s := by
  filter_upwards [levelsApprox late,smallTime,highAtRoute late,windowBounds,mainRanges,
    workTop.eventually_ge_atTop 1] with N all ⟨big,T,_,_⟩ high win main wBig
  have B := baseSmall late T
  intro j s hs
  let i := route j
  let b := widthBits k N (levelBits k N i)
  let c := levelBits k N (i+1)
  let e : ℝ := topBits N
  let lo := MainRoutedSchedule.slope^i
  let ch := MainRoutedSchedule.slope^(i+1)+((i+1:ℕ):ℝ)/1000000
  let vLo := (5001/10000:ℝ)*lo
  let vHi := (5001/10000:ℝ)*(lo+(i:ℝ)/1000000)+1/1000000
  obtain ⟨i4,a,g,h,cap,m,n,o,t,f,z⟩ := cert j
  have eBig : (100000000:ℝ)≤e := by dsimp only [e];exact_mod_cast big
  have ep : 0<e := by linarith only [eBig]
  have l2 : 0<log 2 := log_pos (by norm_num)
  have childUp : (c:ℝ)≤ch*e := by
    dsimp only [c,ch,e]
    convert (all (i+1) (by omega)).2 using 1
    ring
  have widthL : vLo*e≤(b:ℝ) := by
    dsimp only [vLo,lo,b,e]
    have q := mul_le_mul_of_nonneg_left (all i (by omega)).1 (by norm_num : (0:ℝ)≤5001/10000)
    exact (by simpa only [mul_assoc] using q :
      (5001/10000:ℝ)*MainRoutedSchedule.slope^i*(topBits N:ℝ)≤(5001/10000:ℝ)*(levelBits k N i:ℝ)).trans (widthApprox big B).1
  have widthU : (b:ℝ)≤vHi*e := by
    have q := mul_le_mul_of_nonneg_left (all i (by omega)).2 (by norm_num : (0:ℝ)≤5001/10000)
    have r := (widthApprox (e:=levelBits k N i) big B).2.trans
      (add_le_add_left q _)
    refine r.trans_eq ?_
    dsimp only [vHi,lo,e]
    ring
  have sl : (xfrac j-1/1000000)*e≤((s-1:ℕ):ℝ) := by
    dsimp only [e]
    rw [sub_mul]
    convert (win j s hs).1 using 1
    ring
  have su : (s:ℝ)≤xfrac j*e := (win j s hs).2
  have mid : c<s-1 := by
    have d := mul_le_mul_of_nonneg_right a ep.le
    change (ch+1/10000)*e≤(xfrac j-1/1000000)*e at d
    rw [add_mul] at d
    have gp := mul_pos (by norm_num : (0:ℝ)<1/10000) ep
    have c' : (c:ℝ)<((s-1:ℕ):ℝ) :=
      (childUp.trans_lt (lt_add_of_pos_right _ gp)).trans_le (d.trans sl)
    exact_mod_cast c'
  have sup : s≤levelBits k N i := by
    have d := mul_le_mul_of_nonneg_right g ep.le
    change (xfrac j+1/10000)*e≤lo*e at d
    rw [add_mul] at d
    have l : lo*e≤(levelBits k N i:ℝ) := (all i (by omega)).1
    exact_mod_cast (show (s:ℝ)≤(levelBits k N i:ℝ) by linarith only [su,d,l,ep])
  have fit : c+1≤b := by
    have d := mul_le_mul_of_nonneg_right h ep.le
    change (ch+1/1000)*e≤vLo*e at d
    rw [add_mul] at d
    have gp : (1:ℝ)≤(1/1000:ℝ)*e := by linarith only [eBig]
    have q : (c:ℝ)+1≤(b:ℝ) := (add_le_add childUp gp).trans (d.trans widthL)
    exact_mod_cast q
  have lv : log (sourceWidth k N j:ℝ)=(b:ℝ)*log 2 := by simp [sourceWidth,width,log_pow,b,i]
  have lc : log (childCeiling k N j:ℝ)=(c:ℝ)*log 2 := by simp [childCeiling,log_pow,c,i]
  have fit' : 2^c≤2^b/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) fit
  have hSmall : (c:ℝ)≤(41/100:ℝ)*e := childUp.trans (mul_le_mul_of_nonneg_right cap ep.le)
  have wL : e/100≤(b:ℝ) := by
    have a : e/100≤vLo*e := by
      convert mul_le_mul_of_nonneg_right m ep.le using 1
      ring
    exact a.trans widthL
  have wU : (b:ℝ)≤(501/1000:ℝ)*e := widthU.trans (mul_le_mul_of_nonneg_right n ep.le)
  refine ⟨high i i4,Nat.pow_lt_pow_right (by decide) mid,Nat.pow_le_pow_right (by decide) sup,fit',?_,?_,?_,?_,?_,?_,?_⟩
  · rw [lv]
    unfold E
    convert mul_le_mul_of_nonneg_right wU l2.le using 1
    dsimp only [e];ring
  · rw [lv]
    unfold E
    convert mul_le_mul_of_nonneg_right wL l2.le using 1
    dsimp only [e];ring
  · rw [lc]
    unfold E
    convert mul_le_mul_of_nonneg_right hSmall l2.le using 1
    dsimp only [e];ring
  · intro ne
    have d := mul_le_mul_of_nonneg_right (z ne) ep.le
    change (vHi+1/1000)*e≤(xfrac j-1/1000000)*e at d
    rw [add_mul] at d
    have gp := mul_pos (by norm_num : (0:ℝ)<1/1000) ep
    have q : (b:ℝ)<((s-1:ℕ):ℝ) :=
      (widthU.trans_lt (lt_add_of_pos_right _ gp)).trans_le (d.trans sl)
    exact Nat.pow_lt_pow_right (by decide) (by exact_mod_cast q)
  · intro same
    have d := mul_le_mul_of_nonneg_right (f same) ep.le
    change (xfrac j+1/1000)*e≤vLo*e at d
    rw [add_mul] at d
    have gp : (1:ℝ)≤(1/1000:ℝ)*e := by linarith only [eBig]
    have q : (s:ℝ)+1≤(b:ℝ) := by linarith only [d,su,widthL,gp]
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by exact_mod_cast q)
  · rw [lv]
    have d := mul_le_mul_of_nonneg_right o ep.le
    change (xfrac j+1/2500)*e≤2*vLo*e at d
    have q : e/2500≤2*(b:ℝ)-s := by
      linarith only [d,su,widthL,show (xfrac j+1/2500)*e=xfrac j*e+e/2500 by ring,
        show 2*vLo*e=2*(vLo*e) by ring]
    have p := mul_le_mul_of_nonneg_right q l2.le
    change workScale N/5000≤2*((b:ℝ)*log 2)-(s:ℝ)*log 2
    have hmain : (3/5:ℝ)*workScale N≤e*log 2 := main.1
    linarith only [hmain,p,wBig,show e/2500*log 2=(e*log 2)/2500 by ring,
      show (2*(b:ℝ)-s)*log 2=2*((b:ℝ)*log 2)-(s:ℝ)*log 2 by ring]
  · rw [lv,lc]
    have d := mul_le_mul_of_nonneg_right t ep.le
    change (ch+1/100)*e≤2*vLo*e at d
    have d' : ch*e+e/100≤2*(vLo*e) := by convert d using 1 <;> ring
    have q : e/100≤2*(b:ℝ)-c := by
      apply (le_sub_iff_add_le).mpr
      rw [add_comm]
      exact (add_le_add_left childUp _).trans (d'.trans (mul_le_mul_of_nonneg_left widthL (by norm_num)))
    have p := mul_le_mul_of_nonneg_right q l2.le
    have hmain : (3/5:ℝ)*workScale N≤e*log 2 := main.1
    linarith only [hmain,p,wBig,show e/100*log 2=(e*log 2)/100 by ring,
      show (2*(b:ℝ)-c)*log 2=2*((b:ℝ)*log 2)-(c:ℝ)*log 2 by ring]

end NativeLateMainSchedule
