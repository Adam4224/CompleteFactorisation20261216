module

public import MainInternalPhysicalScale
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The five routed sources of the original integer schedule.
The rational tag and the coefficient root have different moduli. -/
noncomputable section
namespace MainRoutedSchedule
open Filter Real Finset IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop workTop mainRanges normTargetBits)
open FifthHighBoxes (E nextBits width)
open scoped Topology Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1800000

def route (j : Fin 5) : ℕ := ![4, 2, 1, 0, 0] j

def levelBits (N : ℕ) : ℕ → ℕ
  | 0 => topBits N
  | i+1 => nextBits N (levelBits N i)

def tagBits (N : ℕ) (j : Fin 5) := (j.val+1)^2 * topBits N / 36
def mass (j : Fin 5) : ℝ := ((j.val+1 : ℕ):ℝ)^2 / 55
def count (N : ℕ) (j : Fin 5) :=
  ⌈(1+1/(N.size.size:ℝ))*mass j*(normTargetBits N:ℝ)/tagBits N j⌉₊
def centre (N : ℕ) (j : Fin 5) :=
  ⌊mass j*(normTargetBits N:ℝ)/count N j⌋₊
def radius (N : ℕ) (j : Fin 5) := tagBits N j/(N.size.size)^2

def Bands (N : ℕ) (j : Fin 5) (s : ℕ) : Prop :=
  s ∈ Icc (centre N j-radius N j) (centre N j+radius N j)
def Tagged (N : ℕ) (j : Fin 5) (p : ℕ) : Prop :=
  p.Prime ∧ ∃s, Bands N j s ∧ p∈Ioc (2^(s-1)) (2^s)
def sourceWidth (N : ℕ) (j : Fin 5) := width N (levelBits N (route j))
def sourceCeiling (N : ℕ) (j : Fin 5) := 2^levelBits N (route j)
def childCeiling (N : ℕ) (j : Fin 5) := 2^levelBits N (route j+1)
def slope : ℝ := 5001/12200
def xfrac (j : Fin 5) : ℝ := ((j.val+1 : ℕ):ℝ)^2/36

theorem fifthTag (N p : ℕ) :
    Tagged N 4 p ↔ FifthOwnRationalPopulation.printedWindow N p := by
  simp only [Tagged, Bands, FifthOwnRationalPopulation.printedWindow, centre, radius, count,
    FifthOwnRationalPopulation.windowCentre, FifthOwnRationalPopulation.windowRadius,
    FifthOwnRationalPopulation.windowPrimeCount, tagBits, FifthOwnRationalPopulation.windowUpperBits,
    mass]
  norm_num [show (4:Fin 5).val=4 from rfl]

theorem smallTime : ∀ᶠ N : ℕ in atTop,
    100000000 ≤ topBits N ∧
    (timeBits N:ℝ) ≤ (topBits N:ℝ)/100000000 ∧
    (baseBits N:ℝ) ≤ (topBits N:ℝ)/10000000 ∧
    (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ) ≤ topBits N/1000 := by
  have tu := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [mainRanges,MainInternalPhysicalScale.bounds,tu,
    scaleTop.eventually_ge_atTop 1000000000,timeTop.eventually_ge_atTop 1,
    workTop.eventually_ge_atTop 1000000000,eventually_gt_atTop (0:ℕ)] with N m d tu big hBig wBig np
  let t := (timeBits N:ℝ)*log 2
  have l0 : 0<log 2 := log_pos (by norm_num)
  have l1 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have ht : 0<H N := zero_lt_one.trans_le hBig
  have tp : 0<timeBits N := Nat.mul_pos ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
    (Nat.size_pos.mpr (Nat.size_pos.mpr np))
  have th : t≤H N := by
    have a : t/H N<1 := by simpa only [t,timeBits,Nat.cast_mul,mainDegree] using tu
    simpa only [one_mul] using ((div_lt_iff₀ ht).mp a).le
  have tw : 1000000000*H N≤workScale N := mul_le_mul_of_nonneg_right big ht.le
  have Elarge : 100000000≤topBits N := by
    have l := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
    exact_mod_cast (show (100000000:ℝ)≤topBits N by linarith only [l,m.1,wBig])
  have tSmall : (timeBits N:ℝ) ≤ (topBits N:ℝ)/100000000 := by
    apply (mul_le_mul_iff_left₀ l0).mp
    have h : (topBits N:ℝ)/100000000*log 2=E (topBits N)/100000000 := by unfold E;ring
    rw [h]
    change t≤((topBits N:ℝ)*log 2)/100000000
    linarith only [m.1,th,tw,ht]
  have bSmall : (baseBits N:ℝ) ≤ (topBits N:ℝ)/10000000 := by
    have b : (baseBits N:ℝ)≤3*(timeBits N:ℝ) := by exact_mod_cast (ShortDescent.baseRange N tp).2
    linarith only [tSmall,b,mul_nonneg (by norm_num : (0:ℝ)≤7) (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)]
  have bigS : sqrt (mainDegree N:ℝ)≤rootScale N/4000-1 := by
    apply (sqrt_le_iff).mpr
    constructor
    · linarith only [big]
    · have a : (rootScale N/4000-1)^2≥rootScale N := by
        nlinarith only [mul_nonneg (show 0≤rootScale N-1000000000 by linarith only [big])
          (show 0≤rootScale N/16000000-2 by linarith only [big]),big]
      linarith only [d.degreeHigh,a,big]
  have ceilS : (⌈sqrt (mainDegree N:ℝ)⌉₊:ℝ)≤rootScale N/4000 := by
    linarith only [bigS,(Nat.ceil_lt_add_one (sqrt_nonneg (mainDegree N:ℝ))).le]
  have p := mul_le_mul ceilS th (mul_nonneg (Nat.cast_nonneg _) l0.le) (by positivity : 0≤rootScale N/4000)
  have s : ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ)*log 2≤E (topBits N)/1000 := by
    push_cast
    change (⌈sqrt (mainDegree N:ℝ)⌉₊:ℝ)*(timeBits N:ℝ)*log 2≤_
    rw [mul_assoc]
    change (⌈sqrt (mainDegree N:ℝ)⌉₊:ℝ)*t≤((topBits N:ℝ)*log 2)/1000
    linarith only [p,m.1,show rootScale N/4000*H N=workScale N/4000 by unfold workScale;ring,
      show 0≤workScale N by positivity]
  have s' : ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ)≤(topBits N:ℝ)/1000 := by
    apply (mul_le_mul_iff_left₀ l0).mp
    calc
      _ ≤ E (topBits N)/1000 := s
      _ = _ := by unfold E;ring
  have z : (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N)*1000≤topBits N := by
    exact_mod_cast ((le_div_iff₀ (by norm_num : (0:ℝ)<1000)).mp s')
  exact ⟨Elarge,tSmall,bSmall,(Nat.le_div_iff_mul_le (by decide : 0<1000)).mpr z⟩

theorem nextApprox {N e : ℕ} (Ebig : 100000000≤topBits N)
    (T : (timeBits N:ℝ)≤(topBits N:ℝ)/100000000)
    (B : (baseBits N:ℝ)≤(topBits N:ℝ)/10000000) :
    slope*(e:ℝ)≤nextBits N e ∧
    (nextBits N e:ℝ)≤slope*e+(topBits N:ℝ)/1000000 := by
  let z := ((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/(61/50)
  have I0 : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have I3 : FifthWindowCase.interior≤3 := by norm_num [FifthWindowCase.interior]
  have z0 : 0≤z := by
    dsimp only [z]
    exact div_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg I0 (Nat.cast_nonneg _))) (by norm_num)
  have zL : slope*(e:ℝ)≤z := by
    unfold slope
    dsimp only [z]
    linarith only [(Nat.cast_nonneg (baseBits N) : (0:ℝ)≤baseBits N),
      mul_nonneg I0 (Nat.cast_nonneg (timeBits N))]
  have zU : z≤slope*e+(topBits N:ℝ)/10000000 := by
    unfold slope
    dsimp only [z]
    have a := mul_le_mul_of_nonneg_right I3 (Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N)
    have p : 0≤(topBits N:ℝ) := Nat.cast_nonneg _
    linarith only [B,T,a,p]
  change slope*(e:ℝ)≤((max (baseBits N) ⌈z⌉₊:ℕ):ℝ) ∧
    ((max (baseBits N) ⌈z⌉₊:ℕ):ℝ)≤slope*e+(topBits N:ℝ)/1000000
  constructor
  · exact zL.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  · change ((max (baseBits N) ⌈z⌉₊:ℕ):ℝ)≤_
    rw [Nat.cast_max]
    apply max_le
    · have e0 : 0≤slope*(e:ℝ) := mul_nonneg (by norm_num [slope]) (Nat.cast_nonneg _)
      linarith only [B,e0,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)]
    · have e0 : (100000000:ℝ)≤topBits N := by exact_mod_cast Ebig
      linarith only [zU,(Nat.ceil_lt_add_one z0).le,e0]

theorem levelsApprox : ∀ᶠ N : ℕ in atTop,∀ i : ℕ,
    slope^i*(topBits N:ℝ)≤levelBits N i ∧
    (levelBits N i:ℝ)≤slope^i*(topBits N:ℝ)+(i:ℝ)*(topBits N:ℝ)/1000000 := by
  filter_upwards [smallTime] with N ⟨Ebig,T,B,_⟩
  intro i
  induction i with
  | zero => simp [levelBits]
  | succ i ih =>
    have ⟨l,u⟩ := nextApprox (e:=levelBits N i) Ebig T B
    have s0 : 0≤slope := by norm_num [slope]
    have s1 : slope≤1 := by norm_num [slope]
    have h := mul_le_mul_of_nonneg_left ih.1 s0
    have iU := mul_le_mul_of_nonneg_left ih.2 s0
    have c := mul_le_mul_of_nonneg_right s1
      (show 0≤(i:ℝ)*(topBits N:ℝ)/1000000 by positivity)
    simp only [levelBits]
    rw [pow_succ',Nat.cast_succ]
    constructor
    · simpa only [mul_assoc] using h.trans l
    · linarith only [u,iU,c,show slope*(slope^i*(topBits N:ℝ)+(i:ℝ)*(topBits N:ℝ)/1000000)
        =slope*(slope^i*(topBits N:ℝ))+slope*((i:ℝ)*(topBits N:ℝ)/1000000) by ring,
        show slope*slope^i*(topBits N:ℝ)=slope*(slope^i*(topBits N:ℝ)) by ring,
        show ((i:ℝ)+1)*(topBits N:ℝ)/1000000=
          (i:ℝ)*(topBits N:ℝ)/1000000+(topBits N:ℝ)/1000000 by ring]

theorem highAtRoute : ∀ᶠ N : ℕ in atTop,∀i≤4,
    (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ)<levelBits N i := by
  filter_upwards [levelsApprox,smallTime] with N lev ⟨Ebig,_,_,sw⟩
  intro i hi
  have E0 : 0<(topBits N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<100000000).trans_le Ebig)
  have p : slope^4≤slope^i := pow_le_pow_of_le_one (by norm_num [slope]) (by norm_num [slope]) hi
  have big := mul_le_mul_of_nonneg_right p E0.le
  have gap : (topBits N:ℝ)/1000<slope^4*(topBits N:ℝ) := by
    have h : (1/1000:ℝ)<slope^4 := by norm_num [slope]
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm] using mul_lt_mul_of_pos_right h E0
  have sw' : ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ)≤(topBits N:ℝ)/1000 := by
    have t : ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ)≤((topBits N/1000:ℕ):ℝ) := Nat.cast_le.mpr sw
    exact t.trans (Nat.cast_div_le)
  exact_mod_cast sw'.trans_lt (gap.trans_le (big.trans (lev i).1))


theorem xfracRange (j : Fin 5) : (1/36:ℝ)≤xfrac j ∧ xfrac j≤25/36 := by
  fin_cases j <;> norm_num [xfrac]

theorem tagApprox {N : ℕ} (j : Fin 5) :
    xfrac j*(topBits N:ℝ)-1≤tagBits N j ∧
    (tagBits N j:ℝ)≤xfrac j*(topBits N:ℝ) := by
  let t : ℕ := (j.val+1)^2*topBits N
  have a : (tagBits N j:ℝ)≤(t:ℝ)/36 := Nat.cast_div_le
  have b : (t:ℝ)/36 < (tagBits N j:ℝ)+1 := by
    apply (div_lt_iff₀ (by norm_num : (0:ℝ)<36)).mpr
    have z := (Nat.div_lt_iff_lt_mul (by decide : 0<36)).mp (Nat.lt_succ_self (t/36))
    push_cast at z ⊢
    exact_mod_cast z
  have eq : (t:ℝ)/36=xfrac j*(topBits N:ℝ) := by
    dsimp only [t,xfrac]
    push_cast
    ring
  rw [eq] at a b
  exact ⟨by linarith only [b],a⟩

theorem windowBounds : ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ),Bands N j s →
    xfrac j*(topBits N:ℝ)-(topBits N:ℝ)/1000000≤((s-1:ℕ):ℝ) ∧
    (s:ℝ)≤xfrac j*(topBits N:ℝ) := by
  filter_upwards [smallTime,MainInternalPhysicalScale.bounds,scaleTop.eventually_ge_atTop 1000000000000,
    (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop 100000000,
    InputDegreeScale.sizeTop.eventually_ge_atTop 20] with N ⟨topBig,_,_,_⟩ d aBig mbBig nbBig
  intro j s hs
  let E0 : ℝ := topBits N
  let S := xfrac j*E0
  let e : ℝ := tagBits N j
  let b : ℝ := N.size.size
  let a : ℝ := mass j*normTargetBits N
  let k : ℝ := count N j
  have topB : (100000000:ℝ)≤E0 := by dsimp only [E0]; exact_mod_cast topBig
  have top0 : 0≤E0 := topB.trans' (by norm_num)
  have bBig : (100000000:ℝ)≤b := by dsimp only [b,Function.comp_apply] at *; exact_mod_cast mbBig
  have b2 : 2≤b := by linarith only [bBig]
  have el : S-1≤e := (tagApprox (N:=N) j).1
  have eu : e≤S := (tagApprox (N:=N) j).2
  have eTop : e≤E0 := eu.trans (by
    have q := mul_le_mul_of_nonneg_right (xfracRange j).2 top0
    dsimp only [S]
    linarith only [q,top0])
  have e0 : 0<e := by
    have l := mul_le_mul_of_nonneg_right (xfracRange j).1 top0
    dsimp only [S] at el
    linarith only [l,el,topB]
  have massLow : (1/55:ℝ)≤mass j := by
    fin_cases j <;> norm_num [mass]
  have lnorm : (N.size:ℝ)≤4*(normTargetBits N:ℝ) := by
    have q : N.size≤4*normTargetBits N := by unfold normTargetBits;omega
    exact_mod_cast q
  have cN : 2*kTop N*topBits N≤N.size := calc
    _ ≤ 2*kTop N*((N.size-5)/(2*kTop N)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ N.size-5 := by simpa only [mul_comm] using Nat.div_mul_le_self (N.size-5) (2*kTop N)
    _ ≤ _ := Nat.sub_le _ _
  have kBig : (11000000000:ℝ)≤kTop N := by
    have l : (359:ℝ)*(mainDegree N:ℝ)≤415*(kTop N:ℝ) := by
      exact_mod_cast (show 359*mainDegree N≤415*kTop N by unfold kTop;omega)
    linarith only [l,d.degreeLow,aBig]
  have eb : 100000000*e≤a := by
    have c : (2:ℝ)*kTop N*E0≤N.size := by dsimp only [E0];exact_mod_cast cN
    have m := mul_le_mul_of_nonneg_right massLow (Nat.cast_nonneg (normTargetBits N) : (0:ℝ)≤normTargetBits N)
    have z := mul_le_mul_of_nonneg_right kBig top0
    dsimp only [a]
    linarith only [c,m,z,lnorm,eTop]
  have ap : 0<a := (mul_pos (by norm_num) e0).trans_le eb
  have U0 : (0:ℝ)≤(1+1/b)*a/e := by positivity
  have kl : (1+1/b)*a/e≤k := by
    dsimp only [k,count,a,b,e]
    simpa only [mul_assoc] using Nat.le_ceil ((1+1/(N.size.size:ℝ))*mass j*(normTargetBits N:ℝ)/tagBits N j)
  have ku : k≤(1+1/b)*a/e+1 := by
    dsimp only [k,count]
    convert (Nat.ceil_lt_add_one U0).le using 1
    dsimp only [a,b,e]
    ring
  have kp : 0<k := (by positivity : (0:ℝ)<(1+1/b)*a/e).trans_le kl
  have centreUpper : (centre N j:ℝ)≤a/k := Nat.floor_le (by positivity)
  have centreLower : a/k-1≤(centre N j:ℝ) := by
    have c : a/k<(centre N j:ℝ)+1 := Nat.lt_floor_add_one (a/k)
    linarith only [c]
  have radUpper : (radius N j:ℝ)≤e/b^2 := by
    unfold radius
    have c : (((tagBits N j)/(N.size.size)^2:ℕ):ℝ)≤(tagBits N j:ℝ)/(((N.size.size)^2:ℕ):ℝ) := Nat.cast_div_le
    simpa only [Nat.cast_pow] using c
  have rsmall : (radius N j:ℝ)≤e/100000000 := by
    have bb : (100000000:ℝ)≤b^2 := by nlinarith only [bBig,sq_nonneg (b-100000000)]
    exact radUpper.trans (div_le_div_of_nonneg_left e0.le (by norm_num) bb)
  have oneB : 1/b≤(1/100000000:ℝ) := one_div_le_one_div_of_le (by norm_num) bBig
  have approx : (1-1/10000000:ℝ)*e≤a/k := by
    have up : k*e≤(1+1/b)*a+e := by
      calc
        _ ≤ ((1+1/b)*a/e+1)*e := mul_le_mul_of_nonneg_right ku e0.le
        _ = _ := by rw [add_mul,one_mul,div_mul_cancel₀ _ e0.ne']
    have pay := mul_le_mul_of_nonneg_right oneB ap.le
    have kpE : k*e≤(1+1/10000000:ℝ)*a := by
      linarith only [up,pay,eb,ap,show (1+1/b)*a=a+1/b*a by ring]
    apply (le_div_iff₀ kp).mpr
    calc
      _ = (1-1/10000000:ℝ)*(k*e) := by ring
      _ ≤ (1-1/10000000:ℝ)*((1+1/10000000:ℝ)*a) :=
        mul_le_mul_of_nonneg_left kpE (by norm_num)
      _ ≤ a := by norm_num; linarith only [ap]
  have lo : (centre N j:ℝ)≤(s:ℝ)+radius N j := by
    exact_mod_cast (Nat.sub_le_iff_le_add.mp (mem_Icc.mp hs).1)
  have hi : (s:ℝ)≤(centre N j:ℝ)+radius N j := by exact_mod_cast (mem_Icc.mp hs).2
  have sl : (s:ℝ)≤((s-1:ℕ):ℝ)+1 := by exact_mod_cast (show s≤s-1+1 by omega)
  have upper := FifthOwnRationalPopulation.upperWindowArithmetic b2 e0 kp kl
  constructor
  · change S-E0/1000000≤_
    linarith only [el,eTop,centreLower,rsmall,approx,lo,sl,topB]
  · exact (hi.trans (add_le_add centreUpper radUpper)).trans (upper.trans eu)


private theorem widthApprox {N e : ℕ} (Ebig : 100000000≤topBits N)
    (B : (baseBits N:ℝ)≤(topBits N:ℝ)/10000000) :
    (5001/10000:ℝ)*e≤boxBits e (baseBits N) ∧
    (boxBits e (baseBits N):ℝ)≤(5001/10000:ℝ)*e+(topBits N:ℝ)/1000000 := by
  let v : ℕ := boxBits e (baseBits N)
  have lo : 5001*e+5099*baseBits N≤10000*v := by
    dsimp only [v,boxBits]
    omega
  have up : 10000*v≤5001*e+5099*baseBits N+10000 := by
    dsimp only [v,boxBits]
    omega
  have l : (5001:ℝ)*e+5099*(baseBits N:ℝ)≤10000*(v:ℝ) := by exact_mod_cast lo
  have h : (10000:ℝ)*v≤5001*(e:ℝ)+5099*(baseBits N:ℝ)+10000 := by exact_mod_cast up
  have w : (100000000:ℝ)≤topBits N := by exact_mod_cast Ebig
  change _≤(v:ℝ) ∧ (v:ℝ)≤_
  exact ⟨by linarith only [l,(Nat.cast_nonneg (baseBits N) : (0:ℝ)≤baseBits N)],
    by linarith only [h,B,w]⟩

private theorem cert (j : Fin 5) :
    let i := route j
    let lo := slope^i
    let ch := slope^(i+1)+((i+1:ℕ):ℝ)/1000000
    let vLo := (5001/10000:ℝ)*lo
    let vHi := (5001/10000:ℝ)*(lo+(i:ℝ)/1000000)+1/1000000
    i≤4 ∧
    ch+1/10000≤xfrac j-1/1000000 ∧ xfrac j+1/10000≤lo ∧
    ch+1/1000≤vLo ∧ ch≤41/100 ∧
    1/100≤vLo ∧ vHi≤501/1000 ∧
    xfrac j+1/2500≤2*vLo ∧ ch+1/100≤2*vLo ∧
    (j=3 → xfrac j+1/1000≤vLo) ∧
    (j≠3 → vHi+1/1000≤xfrac j-1/1000000) := by
  fin_cases j <;> norm_num [route,xfrac,slope,Matrix.cons_val_succ] <;> decide

structure BandBounds (N : ℕ) (j : Fin 5) (s : ℕ) : Prop where
  routeHigh : (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ)<levelBits N (route j)
  routeLow : childCeiling N j < 2^(s-1)
  routeUpper : 2^s ≤ sourceCeiling N j
  rootFits : childCeiling N j ≤ sourceWidth N j/2
  widthSmall : log (sourceWidth N j:ℝ)≤(501/1000:ℝ)*E (topBits N)
  widthLarge : E (topBits N)/100≤log (sourceWidth N j:ℝ)
  rootSmall : log (childCeiling N j:ℝ)≤(41/100:ℝ)*E (topBits N)
  denominatorBelow : j≠3 → sourceWidth N j<2^(s-1)
  denominatorAbove : j=3 → 2^s≤sourceWidth N j/2
  ownVolume : workScale N/5000≤2*log (sourceWidth N j:ℝ)-E s
  pooledVolume : workScale N/200≤2*log (sourceWidth N j:ℝ)-log (childCeiling N j:ℝ)

theorem actualBands : ∀ᶠ N : ℕ in atTop,∀j s,Bands N j s → BandBounds N j s := by
  filter_upwards [levelsApprox,smallTime,highAtRoute,windowBounds,mainRanges,
    workTop.eventually_ge_atTop 1] with N all ⟨big,_,B,_⟩ high win main wBig
  intro j s hs
  let i := route j
  let b := boxBits (levelBits N i) (baseBits N)
  let c := levelBits N (i+1)
  let e : ℝ := topBits N
  let lo := slope^i
  let ch := slope^(i+1)+((i+1:ℕ):ℝ)/1000000
  let vLo := (5001/10000:ℝ)*lo
  let vHi := (5001/10000:ℝ)*(lo+(i:ℝ)/1000000)+1/1000000
  obtain ⟨i4,a,g,h,k,m,n,o,t,f,z⟩ := cert j
  have eBig : (100000000:ℝ)≤e := by dsimp only [e];exact_mod_cast big
  have ep : 0<e := by linarith only [eBig]
  have l2 : 0<log 2 := log_pos (by norm_num)
  have childUp : (c:ℝ)≤ch*e := by
    dsimp only [c,ch,e]
    convert (all (i+1)).2 using 1
    ring
  have widthL : vLo*e≤(b:ℝ) := by
    dsimp only [vLo,lo,b,e]
    have q := mul_le_mul_of_nonneg_left (all i).1 (by norm_num : (0:ℝ)≤5001/10000)
    exact (by simpa only [mul_assoc] using q :
      (5001/10000:ℝ)*slope^i*(topBits N:ℝ)≤(5001/10000:ℝ)*(levelBits N i:ℝ)).trans (widthApprox big B).1
  have widthU : (b:ℝ)≤vHi*e := by
    have q := mul_le_mul_of_nonneg_left (all i).2 (by norm_num : (0:ℝ)≤5001/10000)
    have r := (widthApprox (e:=levelBits N i) big B).2.trans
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
  have sup : s≤levelBits N i := by
    have d := mul_le_mul_of_nonneg_right g ep.le
    change (xfrac j+1/10000)*e≤lo*e at d
    rw [add_mul] at d
    have l : lo*e≤(levelBits N i:ℝ) := (all i).1
    exact_mod_cast (show (s:ℝ)≤(levelBits N i:ℝ) by linarith only [su,d,l,ep])
  have fit : c+1≤b := by
    have d := mul_le_mul_of_nonneg_right h ep.le
    change (ch+1/1000)*e≤vLo*e at d
    rw [add_mul] at d
    have gp : (1:ℝ)≤(1/1000:ℝ)*e := by linarith only [eBig]
    have q : (c:ℝ)+1≤(b:ℝ) := (add_le_add childUp gp).trans (d.trans widthL)
    exact_mod_cast q
  have lv : log (sourceWidth N j:ℝ)=(b:ℝ)*log 2 := by simp [sourceWidth,width,log_pow,b,i]
  have lc : log (childCeiling N j:ℝ)=(c:ℝ)*log 2 := by simp [childCeiling,log_pow,c,i]
  have fit' : 2^c≤2^b/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) fit
  have hSmall : (c:ℝ)≤(41/100:ℝ)*e := childUp.trans (mul_le_mul_of_nonneg_right k ep.le)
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

#print axioms MainRoutedSchedule.actualBands
#print axioms MainRoutedSchedule.windowBounds
#print axioms MainRoutedSchedule.fifthTag
#print axioms MainRoutedSchedule.levelsApprox
#print axioms MainRoutedSchedule.highAtRoute
end MainRoutedSchedule
