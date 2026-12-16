module

public import LateInternalEndpoint
public import LateInternalRational
public import PhysicalLateMainGaussian

@[expose] public section

/-! Astra 6.2. A profile can follow any actual internal depth selected
from the rounded schedule. All integer prices are uniform over that choice. -/
noncomputable section
namespace LateInternalProfile

open Filter Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation (fieldHeight rootScale workScale scaleTop workTop timeTop mainRanges rootIdentity)
open FifthIncomingNormalization (M)
open FifthHighBoxes (E)
open NativeLateMainSchedule LateInternalGeometry LateInternalEndpoint
open OriginalUniformSignedScales (levelY)
open scoped Topology Classical

set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

def eligible (k N e : ℕ) : Prop := lower k N≤e ∧ e≤upper k N

def profile (k : ℕ) (e : ℕ→ℕ) : PhysicalPairedVolume.Profile where
  degree:=mainDegree
  noise:=sigma k
  width:=fun N=>width k N (e N)
  height:=fieldHeight
  rootCap:=fun N=>2^e N
  parent:=e
  child:=fun N=>cut k N (e N)

theorem yEq (e : ℕ) : levelY e=E e := by simp [levelY,E,log_pow]

theorem uniform {G P : ℕ→ℕ→Prop}
    (live : ∀ᶠ N : ℕ in atTop,∃e,G N e)
    (per : ∀f : ℕ→ℕ,(∀ᶠ N : ℕ in atTop,G N (f N))→∀ᶠ N : ℕ in atTop,P N (f N)) :
    ∀ᶠ N : ℕ in atTop,∀e,G N e → P N e := by
  let f := fun N : ℕ=>
    if bad : ∃e,G N e ∧ ¬P N e then Classical.choose bad
    else if good : ∃e,G N e then Classical.choose good else 0
  have eg : ∀ᶠ N in atTop,G N (f N) := by
    filter_upwards [live] with N good
    by_cases bad : ∃e,G N e ∧ ¬P N e
    · have eq : f N=Classical.choose bad := dif_pos bad
      rw [eq]
      exact (Classical.choose_spec bad).1
    · have eq : f N=Classical.choose good := by simp only [f,dif_neg bad,dif_pos good]
      rw [eq]
      exact Classical.choose_spec good
  filter_upwards [per f eg] with N hp e he
  by_contra hz
  have bad : ∃e,G N e ∧ ¬P N e := ⟨e,he,hz⟩
  have eq : f N=Classical.choose bad := dif_pos bad
  exact (Classical.choose_spec bad).2 (eq ▸ hp)

theorem live {k : ℕ} (late : 15≤k) : ∀ᶠ N in atTop,∃e,eligible k N e := by
  filter_upwards [reserveReady late] with N ready
  exact ⟨upper k N,ready.2.2.2.1.le,le_rfl⟩

theorem actual {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e →
    cut k N e≤e ∧ 64≤cut k N e ∧
    (24/25:ℝ)*H N≤levelY (cut k N e) ∧ levelY (cut k N e)≤workScale N ∧
    E e≤7*levelY (cut k N e) ∧
    log (width k N e:ℝ)≤(69/20:ℝ)*levelY (cut k N e)+1 ∧
    log (width k N e:ℝ)≤(350/1000:ℝ)*workScale N ∧
    width k N e≤3*(M N)/4 := by
  filter_upwards [reserveReady late,cutBounds late,NativeLateMainDenominator.width0 late,
    mainRanges,timeTop.eventually_ge_atTop 100,workTop.eventually_ge_atTop 100] with N ready cuts top main H100 W100
  intro e fit
  let V := width k N e
  let Y := levelY (cut k N e)
  have next := stepDrop late ready.1 fit.1 ready.2.1
  have ⟨a,b,c⟩ := cuts e next.2.1 fit.2
  rw [←yEq] at a b c
  have Vtop : V≤width k N (topBits N) := widthMonotone k N (fit.2.trans ready.2.2.2.2.1)
  have Vp : (0:ℝ)<V := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have LV := (log_le_log Vp (Nat.cast_le.mpr Vtop)).trans top
  have θle : theta N e≤69/20 := by unfold theta;split <;> norm_num
  have Y0 : 0≤Y := by linarith only [a,H100]
  have hi := mul_le_mul_of_nonneg_right θle Y0
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have L2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have c0 : 0≤((5099/10000:ℝ)*lower k N+NativeLateMainSchedule.interior k*timeBits N)*log 2 :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (interiorRange late).1 (Nat.cast_nonneg _))) l2
  have i0 : 0≤NativeLateMainSchedule.interior k*(timeBits N:ℝ)*log 2 :=
    mul_nonneg (mul_nonneg (interiorRange late).1 (Nat.cast_nonneg _)) l2
  have vb := (widthCaps k N e).1
  refine ⟨next.2.1,ready.2.2.1.trans next.1,a,b,?_,?_,LV,?_⟩
  · unfold E
    nlinarith only [c,c0,hi,Y0]
  · nlinarith only [vb,c,hi,i0,L2]
  · have mPos : 0<(M N:ℝ) := by
      by_contra! n0
      have z : (M N:ℝ)=0 := le_antisymm n0 (Nat.cast_nonneg _)
      have m := main.2.2.2.2.1
      change workScale N≤log (M N:ℝ) at m
      rw [z,log_zero] at m
      linarith only [m,W100]
    have p := (log_le_log_iff (mul_pos (by norm_num : (0:ℝ)<2) Vp) mPos).mp (by
      rw [log_mul (by norm_num) Vp.ne']
      have m : workScale N≤log (M N:ℝ) := main.2.2.2.2.1
      linarith only [m,LV,W100,L2])
    have q : 2*V≤M N := by exact_mod_cast p
    change V≤3*M N/4
    omega

theorem lattice {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → ∀(g : BinaryCoefficientLaw.Geometry) (n : ℕ),
    n+2=mainDegree N → g.σ=(sigma k N:ℝ) → g.width=(width k N e:ℝ) →
    64*GaussianSlice.tail (N.size:ℝ)≤exp (-(100*H N))/2 ∧
      (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1≤exp (-(100*H N))/16 := by
  filter_upwards [PhysicalLateMainGaussian.smoothing late,PhysicalLateMainGaussian.ratio (83/100) (by norm_num) (by norm_num),
    reserveReady late] with N smooth paid ready
  intro e fit g n deg draw w
  have le : width k N e≤sourceWidth k N (4:Fin 5) :=
    widthMonotone k N (fit.2.trans ready.2.2.2.2.1)
  have vals : (width k N e:ℝ)≤(sourceWidth k N (4:Fin 5):ℝ) := Nat.cast_le.mpr le
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (width k N e)) vals 2
  have vp : 0<(width k N e:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have down : (sigma k N:ℝ)/(sqrt 6*(sourceWidth k N (4:Fin 5):ℝ)^2)≤
      (sigma k N:ℝ)/(sqrt 6*(width k N e:ℝ)^2) := div_le_div_of_nonneg_left (Nat.cast_nonneg (sigma k N))
    (mul_pos (sqrt_pos.mpr (by norm_num)) (pow_pos vp 2))
    (mul_le_mul_of_nonneg_left sq (sqrt_nonneg _))
  exact paid g n deg (by rw [draw,w];exact (smooth 4).2.1.trans down)

theorem integers {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → ∀h K P : ℕ,
      0<h → h≤M N*width k N e → 0<K → K≤2*(width k N e)^2 →
      0<P → P≤2^e →
      let Y:=levelY (cut k N e)
      h≤N ∧ K≤N ∧ log (K:ℝ)≤10*Y ∧ log (P:ℝ)≤7*Y := by
  filter_upwards [actual late,MainInternalPhysicalScale.bounds,geometry,
    scaleTop.eventually_ge_atTop 100,workTop.eventually_ge_atTop 1000,
    timeTop.eventually_ge_atTop 100,eventually_gt_atTop (0:ℕ)] with N goods phy geo a100 w100 h100 np
  intro e eok h K P hp hU kp kU pp pU Y
  let V:=width k N e
  let M:=M N
  have vr : 0<(V:ℝ):=Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have mr : 0<(M:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun z=>by change h≤M*V at hU;rw [z,zero_mul] at hU;omega))
  have hh:=log_le_log (Nat.cast_pos.mpr hp : (0:ℝ)<h) (Nat.cast_le.mpr hU)
  change log (h:ℝ)≤log ((M*V:ℕ):ℝ) at hh
  rw [Nat.cast_mul,log_mul mr.ne' vr.ne'] at hh
  have kk:=log_le_log (Nat.cast_pos.mpr kp : (0:ℝ)<K) (Nat.cast_le.mpr kU)
  change log (K:ℝ)≤log ((2*V^2:ℕ):ℝ) at kk
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num) (pow_pos vr 2).ne',log_pow,Nat.cast_ofNat] at kk
  obtain ⟨_,_,yL,_,yp,yv,vH,_⟩ := goods e eok
  have y100 : 90≤Y := by linarith only [yL,h100]
  have mH : log (M:ℝ)≤(121/100:ℝ)*workScale N:=phy.height
  have ps:=log_le_log (Nat.cast_pos.mpr pp : (0:ℝ)<P) (Nat.cast_le.mpr pU)
  have pt : log (P:ℝ)≤7*Y :=
    (show log (P:ℝ)≤E e by simpa only [E,Nat.cast_pow,Nat.cast_ofNat,log_pow] using ps).trans yp
  have wP : 0≤workScale N:=by linarith only [w100]
  have prod:=mul_le_mul_of_nonneg_right a100 wP
  rw [rootIdentity geo.1 geo.2.1] at prod
  have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have cmp (n : ℕ) (z : 0<n) (pr : log (n:ℝ)≤log (N:ℝ)) : n≤N:=
    Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr z) (Nat.cast_pos.mpr np)).mp pr)
  exact ⟨cmp _ hp (by linarith only [hh,vH,mH,prod,wP]),cmp _ kp (by linarith only [kk,vH,prod,l2,w100]),
    by linarith only [kk,yv,y100,l2],pt⟩

end LateInternalProfile
#print axioms LateInternalProfile.integers
