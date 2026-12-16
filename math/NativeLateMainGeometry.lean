module

public import NativeLateMainRootTape
public import NativeLateMainDescent

@[expose] public section

/-! Astra 6.2. Exact high-box physical scales on the five actual late
routes. The same bounds hold at every integer point in each route. -/
noncomputable section
namespace NativeLateMainGeometry

open Filter Real Finset IntegerInputScales FifthWindowCase
open NativeLateMainSchedule
open MainRoutedSchedule (route)
open FifthOwnRationalPopulation (workScale mainRanges)
open FifthHighBoxes (E)
open scoped Classical Topology
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

def childExponent (k N : ℕ) (i : Fin 5) := levelBits k N (route i+1)

def sourceExponent (k N : ℕ) (i : Fin 5) := levelBits k N (route i)

structure Scales (k N : ℕ) (i : Fin 5) : Prop where
  childLarge : workScale N/200≤E (childExponent k N i)
  childSmall : E (childExponent k N i)≤workScale N
  parentRatio : E (sourceExponent k N i)≤3*E (childExponent k N i)
  widthLower : (6/5:ℝ)*E (childExponent k N i)≤log (sourceWidth k N i:ℝ)
  widthUpper : log (sourceWidth k N i:ℝ)≤(123/100:ℝ)*E (childExponent k N i)

theorem actual {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀i : Fin 5,Scales k N i := by
  filter_upwards [levelsApprox late,highAtRoute late,MainRoutedSchedule.smallTime,mainRanges,
    MainInternalPhysicalScale.bounds] with N level high time main phys
  intro i
  let r := route i
  let e := sourceExponent k N i
  let c := childExponent k N i
  let w := widthBits k N e
  let L := log (2:ℝ)
  have Lp : 0<L := log_pos (by norm_num)
  have r4 : r≤4 := by dsimp only [r];fin_cases i <;> decide
  have top0 : (0:ℝ)≤topBits N := Nat.cast_nonneg _
  have eL : (topBits N:ℝ)/40≤(e:ℝ) := by
    have z := pow_le_pow_of_le_one (show (0:ℝ)≤MainRoutedSchedule.slope by norm_num [MainRoutedSchedule.slope])
      (show MainRoutedSchedule.slope≤1 by norm_num [MainRoutedSchedule.slope]) r4
    have p := (show (1/40:ℝ)≤MainRoutedSchedule.slope^4 by norm_num [MainRoutedSchedule.slope]).trans z
    have d := (mul_le_mul_of_nonneg_right p top0).trans (level r (by omega)).1
    change (topBits N:ℝ)/40≤(e:ℝ)
    calc
      _ = (1/40:ℝ)*(topBits N:ℝ) := by ring
      _ ≤ _ := d
  have eU : (e:ℝ)≤2*(topBits N:ℝ) := by
    have c := (level r (by omega)).2
    have s := pow_le_one₀ (n := r) (show (0:ℝ)≤MainRoutedSchedule.slope by norm_num [MainRoutedSchedule.slope])
      (show MainRoutedSchedule.slope≤1 by norm_num [MainRoutedSchedule.slope])
    have rm : (r:ℝ)≤4 := by exact_mod_cast r4
    have p := mul_le_mul_of_nonneg_right s top0
    have q := mul_le_mul_of_nonneg_right rm top0
    change (e:ℝ)≤MainRoutedSchedule.slope^r*(topBits N:ℝ)+(r:ℝ)*(topBits N:ℝ)/1000000 at c
    linarith only [c,p,q,top0]
  have h := high r r4
  have isHigh : c=step k N e (61/50) := by
    change nextBits k N e=_
    unfold nextBits theta
    rw [if_pos (show ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e from h)]
  have B := baseSmall late time.2.1
  obtain ⟨a,b⟩ := nextApprox (e:=e) late time.1 time.2.1 B
  rw [←isHigh] at a b
  have e0 : (0:ℝ)≤e := Nat.cast_nonneg _
  have cLo : (409/1000:ℝ)*e≤(c:ℝ) := by unfold MainRoutedSchedule.slope at a;linarith only [a,e0]
  have cHi : (c:ℝ)≤(411/1000:ℝ)*e := by unfold MainRoutedSchedule.slope at b;linarith only [b,eL,e0]
  obtain ⟨wLo,wHi⟩ := widthApprox (e:=e) time.1 B
  have wL : (6/5:ℝ)*(c:ℝ)≤(w:ℝ) := by change _≤(widthBits k N e:ℝ);linarith only [wLo,cHi,e0]
  have wU : (w:ℝ)≤(123/100:ℝ)*(c:ℝ) := by change (widthBits k N e:ℝ)≤_;linarith only [wHi,cLo,eL,e0]
  have lv : log (sourceWidth k N i:ℝ)=(w:ℝ)*L := by
    simp [sourceWidth,width,w,e,sourceExponent,L,log_pow]
  have El : (3/5:ℝ)*workScale N≤(topBits N:ℝ)*L := main.1
  have Eu : (topBits N:ℝ)*L≤(698/1000:ℝ)*workScale N := phys.top
  have LE := mul_le_mul_of_nonneg_right eL Lp.le
  have UE := mul_le_mul_of_nonneg_right eU Lp.le
  have LC := mul_le_mul_of_nonneg_right cLo Lp.le
  have UC := mul_le_mul_of_nonneg_right cHi Lp.le
  have LV := mul_le_mul_of_nonneg_right wL Lp.le
  have UV := mul_le_mul_of_nonneg_right wU Lp.le
  have eLog0 : 0≤(e:ℝ)*L := mul_nonneg e0 Lp.le
  have W0 : 0≤workScale N := (mul_nonneg top0 Lp.le).trans
    (show (topBits N:ℝ)*L≤workScale N by
      by_cases a : 0≤workScale N
      · linarith only [Eu,a]
      · have f := mul_nonneg top0 Lp.le
        linarith only [Eu,f,a])
  refine ⟨?_,?_,?_,?_,?_⟩
  · change workScale N/200≤(c:ℝ)*L
    linarith only [El,LE,LC,show (topBits N:ℝ)/40*L=((topBits N:ℝ)*L)/40 by ring,
      show (409/1000:ℝ)*(e:ℝ)*L=(409/1000)*((e:ℝ)*L) by ring,W0]
  · change (c:ℝ)*L≤workScale N
    linarith only [UE,Eu,UC,show (2:ℝ)*(topBits N:ℝ)*L=2*((topBits N:ℝ)*L) by ring,
      show (411/1000:ℝ)*(e:ℝ)*L=(411/1000)*((e:ℝ)*L) by ring,W0]
  · change (e:ℝ)*L≤3*((c:ℝ)*L)
    linarith only [LC,eLog0,show (409/1000:ℝ)*(e:ℝ)*L=(409/1000)*((e:ℝ)*L) by ring]
  · rw [lv]
    change (6/5:ℝ)*((c:ℝ)*L)≤_
    linarith only [LV,show (6/5:ℝ)*(c:ℝ)*L=(6/5)*((c:ℝ)*L) by ring]
  · rw [lv]
    change _≤(123/100:ℝ)*((c:ℝ)*L)
    linarith only [UV,show (123/100:ℝ)*(c:ℝ)*L=(123/100)*((c:ℝ)*L) by ring]

end NativeLateMainGeometry
