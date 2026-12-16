module

public import PhysicalEarlyDeterministicMoments
public import PhysicalEarlyPrintedReference

@[expose] public section

/-! Astra 6.2. Transfer of moment limits to the actual denominator-weighted normalizer. -/
noncomputable section
namespace PhysicalPrintedMomentTransfer
open Filter Real Finset FifthIncoming FifthWindowCase IntegerInputScales OriginalMainLocalCount
open MainRoutedSchedule FifthOwnRationalPopulation PhysicalAcceptedMoments MainCommonPrintedBase OriginalFieldLaw
open FiniteExpectation PhysicalJointPrimeMoments PhysicalEarlyDeterministicMoments
open scoped Classical Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

private theorem move {Ω : Type*} (P : Law Ω) (Z : Ω→ℝ) {v w h ε : ℝ}
    (vp : 0<v) (hp : 0<h) (hu : h≤1) (he : h≤ε)
    (price : (4+|first|+3*|second|)*h≤ε)
    (lo : v/(1+h)≤w) (hi : w≤(1+h)*v) (fit : Fits P Z v h) : Fits P Z w ε:=by
  let r:=v/w
  have kp : 0<1+h:=by linarith only [hp]
  have wp : 0<w:=(div_pos vp kp).trans_le lo
  have rp : 0<r:=div_pos vp wp
  have small : r≤1+h:=(div_le_iff₀ wp).mpr (by linarith only [(div_le_iff₀ kp).mp lo])
  have lower : 1/(1+h)≤r:=(div_le_div_iff₀ kp wp).mpr (by linarith only [hi])
  have r2 : r≤2:=by linarith only [hu,small]
  have rd : |r-1|≤h:=by
    apply abs_le.mpr
    have a : 1-h≤1/(1+h):=(le_div_iff₀ kp).mpr (by nlinarith only [sq_nonneg h])
    constructor <;> linarith only [small,lower,a]
  have sd : |r^2-1|≤3*h:=by
    rw [show r^2-1=(r-1)*(r+1) by ring,abs_mul,abs_of_nonneg (by linarith only [rp] : 0≤r+1)]
    calc |r-1| *(r+1) ≤ h*(r+1):=mul_le_mul_of_nonneg_right rd (by linarith only [rp])
         _ ≤ h*3:=mul_le_mul_of_nonneg_left (by linarith only [r2]) hp.le
         _ = _:=mul_comm _ _
  let a:=P.mean Z/v
  let b:=P.mean (fun z=>(Z z)^2)/v^2
  have mEq : P.mean Z/w=a*r:=by dsimp only [a,r];field_simp [vp.ne',wp.ne']
  have vEq : P.mean (fun z=>(Z z)^2)/w^2=b*r^2:=by dsimp only [b,r];field_simp [vp.ne',wp.ne']
  have swing (x u t : ℝ) : |x*t-u|≤|x-u| *|t|+|u| *|t-1|:=by
    rw [←abs_mul,←abs_mul]
    exact (le_of_eq (congrArg abs (show x*t-u=(x-u)*t+u*(t-1) by ring))).trans (abs_add_le _ _)
  have x1:|a*r-first|≤h*2+|first| *h:=(swing a first r).trans
    (add_le_add (mul_le_mul fit.1 (by simpa only [abs_of_nonneg rp.le] using r2) (abs_nonneg _) hp.le)
      (mul_le_mul_of_nonneg_left rd (abs_nonneg _)))
  have ru : |r^2|≤4:=by rw [abs_of_nonneg (sq_nonneg _)];exact (pow_le_pow_left₀ rp.le r2 2).trans_eq (by norm_num)
  have x2:|b*r^2-second|≤h*4+|second| *(3*h):=(swing b second (r^2)).trans
    (add_le_add (mul_le_mul fit.2.1 ru (abs_nonneg _) hp.le) (mul_le_mul_of_nonneg_left sd (abs_nonneg _)))
  have f0:=mul_nonneg (abs_nonneg first) hp.le
  have s0:=mul_nonneg (abs_nonneg second) hp.le
  exact ⟨mEq ▸ x1.trans (by nlinarith only [price,s0,hp]),vEq ▸ x2.trans (by nlinarith only [price,f0]),fit.2.2.trans he⟩

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n : ℕ) (j : Fin 5) (p : ℕ) (dn : n+2=mainDegree N),j.val<3 → Tagged N j p →
    ∀{F : Polynomial (ZMod 2)} (mon : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) F)
      (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (mp : 0<envSize (fieldHeight N)),
    let M:=fieldHeight N
    let P:=OriginalFiniteCoefficientLaw.vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    let J:=joint (PhysicalUnmarkedLaw.rational M mp) (fun _=>P)
    let f:=fieldForm (internal dn mon irr fd base)
    let X:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>
      ((MainRoutedRaw.ordinaryPoints N n j p z.1.1 z.1.2 (f z.1.1 z.1.2) z.2).card:ℝ)
    let pass:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>accept (N:=N) z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2
    let w:=PhysicalEarlyPrintedReference.normalizer N j p
    0<w ∧ Fits J X w ε ∧ Fits (conditioned J pass) X w ε:=by
  let K:=4+|first|+3*|second|
  have kp : 0<K:=by dsimp only [K];linarith only [abs_nonneg first,abs_nonneg second]
  let h:=min 1 (min ε (ε/K))
  have hp : 0<h:=lt_min zero_lt_one (lt_min ep (div_pos ep kp))
  have hu : h≤1:=min_le_left _ _
  have he : h≤ε:=(min_le_right _ _).trans (min_le_left _ _)
  have price : K*h≤ε:=by
    rw [mul_comm K h]
    exact (le_div_iff₀ kp).mp ((min_le_right _ _).trans (min_le_right _ _) : h≤ε/K)
  filter_upwards [PhysicalEarlyDeterministicMoments.original rh grh h hp,
    PhysicalEarlyPrintedReference.band rh (1+h) (by linarith only [hp]),
    PhysicalEarlyPrimeLimit.original rh grh 1 zero_lt_one] with N moments bands positive
  intro nz odd rough n j p dn early tag F mon irr fd base sp jp mp M P J f X pass w
  obtain ⟨lo,hi⟩:=bands j p early
  have vp:=(positive n j p dn early tag rough (internal dn mon irr fd base)).1
  obtain ⟨raw,cond⟩:=moments odd rough n j p dn early tag mon irr fd base sp jp mp
  exact ⟨(div_pos vp (by linarith only [hp])).trans_le lo,
    move J X vp hp hu he price lo hi raw,move (conditioned J pass) X vp hp hu he price lo hi cond⟩

end PhysicalPrintedMomentTransfer
#print axioms PhysicalPrintedMomentTransfer.actual
