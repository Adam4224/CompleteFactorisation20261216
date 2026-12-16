module

public import LateAuxiliaryAcceptedFloor
public import LateAuxiliaryDeficientFibre

@[expose] public section

/-! Astra 6.2. The realized-mean normalization on deficient late
auxiliary fibres, including singletons, empty boxes and early factors. -/
noncomputable section
namespace LateAuxiliaryDeficientRatio
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryRealizedFloor
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalFieldLaw FiniteExpectation PhysicalPointTest
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos weight)
open PhysicalAuxiliaryCountLaw (tape)
open PhysicalAcceptedMoments (accept)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 11000000
set_option maxRecDepth 26000

def second {Ω : Type*} (P : Law Ω) (Z : Ω→ℝ) : ℝ := P.mean (fun x=>(Z x)^2)/(P.mean Z)^2

def price (j N : ℕ) (m : ℝ) : ℝ := (1+2/lowerConstant)*m*exp (-(reserve j*H N))

private theorem pricePos {j N : ℕ} {m : ℝ} (h : exp (reserve j*H N)≤m) : 1≤price j N m := by
  have c := div_nonneg (by norm_num : (0:ℝ)≤2) lowerConstant_pos.le
  have t := mul_le_mul_of_nonneg_right h (exp_pos (-(reserve j*H N))).le
  rw [←exp_add,add_neg_cancel,exp_zero] at t
  unfold price
  rw [mul_assoc]
  exact t.trans (le_mul_of_one_le_left (zero_le_one.trans t) (by linarith only [c]))

theorem point {Ω : Type*} {j N : ℕ} (P : Law Ω) (Z : Ω→ℝ) {k m : ℝ}
    (reserve : exp (LateAuxiliarySchedule.reserve j*H N)≤m)
    (low : (lowerConstant/2*exp (LateAuxiliarySchedule.reserve j*H N)/m)*k≤P.mean Z)
    (nn : ∀x∈P.support,0≤Z x) (upper : ∀x∈P.support,Z x≤k) :
    |second P Z-1|≤price j N m := by
  have mp : 0<m := (exp_pos _).trans_le reserve
  by_cases z : P.mean Z=0
  · simp only [second,z,zero_pow (by decide : (2:ℕ)≠0),div_zero,zero_div,zero_sub,abs_neg,abs_one]
    exact pricePos reserve
  have μ : 0<P.mean Z := (P.mean_nonneg nn).lt_of_ne (Ne.symm z)
  have squ : P.mean (fun x=>(Z x)^2)≤k*P.mean Z := by
    rw [←P.mean_scale]
    exact P.mono (fun x hx=>by rw [pow_two];exact mul_le_mul_of_nonneg_right (upper x hx) (nn x hx))
  have rat : second P Z≤k/P.mean Z := by
    apply (div_le_iff₀ (sq_pos_of_pos μ)).mpr
    exact squ.trans_eq (by field_simp [μ.ne'] <;> ring)
  have fp : 0<lowerConstant/2*exp (LateAuxiliarySchedule.reserve j*H N)/m :=
    div_pos (mul_pos (half_pos lowerConstant_pos) (exp_pos _)) mp
  have inv : k/P.mean Z≤2/lowerConstant*m*exp (-(LateAuxiliarySchedule.reserve j*H N)) := by
    apply (div_le_iff₀ μ).mpr
    have z := mul_le_mul_of_nonneg_left low (inv_nonneg.mpr fp.le)
    have eq : (lowerConstant/2*exp (LateAuxiliarySchedule.reserve j*H N)/m)⁻¹=
        2/lowerConstant*m*exp (-(LateAuxiliarySchedule.reserve j*H N)) := by
      rw [exp_neg]
      field_simp [lowerConstant_pos.ne',mp.ne',exp_ne_zero _]
    rw [←mul_assoc,inv_mul_cancel₀ fp.ne',one_mul,eq] at z
    exact z
  have nn' : 0≤second P Z := div_nonneg (P.mean_nonneg (fun x _=>sq_nonneg _)) (sq_nonneg _)
  have prod : 1≤m*exp (-(LateAuxiliarySchedule.reserve j*H N)) := by
    have t := mul_le_mul_of_nonneg_right reserve (exp_pos (-(LateAuxiliarySchedule.reserve j*H N))).le
    rwa [←exp_add,add_neg_cancel,exp_zero] at t
  have w := rat.trans inv
  unfold price
  apply abs_le.mpr
  constructor <;> nlinarith only [w,nn',prod]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q], n+2=fieldDegree j N →
      0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(F : Polynomial (ZMod 2)), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),
      ∀s : ZMod q,(q=1 ∨ admissible q Q a s) → ∀jp : 0<N.size,
      let f := base.form Q a
      let P := tape (Q:=Q) (r:=a) N jp f s
      let Z := hitsOnWord p Q a s f o.ask
      let m := reference j r N q p
      |second P Z-1|≤price j N m := by
  filter_upwards [LateAuxiliaryRealizedFloor.original rh grh late row ω ω0,
    LateAuxiliaryWeightedProjection.mLower rh late row] with N lower reserve
  intro n q p inst deg pp tag kind req restricted F mon irr bd base o Q hQ a ha s ad jp f P Z m
  have ml : exp (LateAuxiliarySchedule.reserve j*H N)≤m := reserve q p pp kind req
  by_cases bad : Q∣N
  · have zz (xs : List (Option ℤ)) : Z xs=0 := guardedZero p Q a s f o.ask xs bad
    simp only [second,zz,zero_pow (by decide : (2:ℕ)≠0),P.mean_const,div_zero,zero_div,zero_sub,abs_neg,abs_one]
    exact pricePos ml
  let k := count q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q (a,s)
  have h := (lower n q p deg pp tag kind req restricted F mon irr bd base o Q hQ a ha bad s ad jp).2.2.2.2.1
  have pay : (lowerConstant/2*exp (LateAuxiliarySchedule.reserve j*H N)/m)*k≤P.mean Z := by
    calc
      _ = (1/2:ℝ)*((lowerConstant*exp (LateAuxiliarySchedule.reserve j*H N)/m)*k) := by ring
      _ ≤ (1/2:ℝ)*P.mean Z := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := mul_le_of_le_one_left (P.mean_nonneg (fun x _=>(range p Q a s f o.ask x).1)) (by norm_num)
  exact point P Z ml pay (fun x _=>(range p Q a s f o.ask x).1) (fun x _=>(range p Q a s f o.ask x).2)

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n q p : ℕ) [NeZero q], n+2=fieldDegree j N →
      0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(F : Polynomial (ZMod 2)), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),
      ∀s : ZMod q,(q=1 ∨ admissible q Q a s) → ∀jp : 0<N.size,
      let f := base.form Q a
      let P := tape (Q:=Q) (r:=a) N jp f s
      let A := accept (N:=N) Q a f
      let Z := hitsOnWord p Q a s f o.ask
      let m := reference j r N q p
      |second (conditioned P A) Z-1|≤price j N m := by
  filter_upwards [LateAuxiliaryRealizedFloor.original rh grh late row ω ω0,
    LateAuxiliaryAcceptedFloor.shift rh grh late row ω ω0,
    LateAuxiliaryWeightedProjection.mLower rh late row] with N lower shift reserve
  intro nz odd rough n q p inst deg pp tag kind req restricted F mon irr bd base o Q hQ a ha s ad jp f P A Z m
  have ml : exp (LateAuxiliarySchedule.reserve j*H N)≤m := reserve q p pp kind req
  by_cases bad : Q∣N
  · have zz (xs : List (Option ℤ)) : Z xs=0 := guardedZero p Q a s f o.ask xs bad
    simp only [second,zz,zero_pow (by decide : (2:ℕ)≠0),(conditioned P A).mean_const,div_zero,zero_div,zero_sub,abs_neg,abs_one]
    exact pricePos ml
  have unit := (ZMod.isUnit_iff_coprime Q N).mpr ((fieldPrimeData hQ).1.coprime_iff_not_dvd.mpr bad)
  let k := count q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q (a,s)
  have h := (lower n q p deg pp tag kind req restricted F mon irr bd base o Q hQ a ha bad s ad jp).2.2.2.2.1
  have accepted := (shift odd rough n q p deg pp tag kind req restricted F mon irr bd base o Q hQ a ha unit s ad jp).2.2.1
  have pay : (lowerConstant/2*exp (LateAuxiliarySchedule.reserve j*H N)/m)*k≤(conditioned P A).mean Z := by
    calc
      _ = (1/2:ℝ)*((lowerConstant*exp (LateAuxiliarySchedule.reserve j*H N)/m)*k) := by ring
      _ ≤ (1/2:ℝ)*P.mean Z := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := accepted
  exact point (conditioned P A) Z ml pay (fun x _=>(range p Q a s f o.ask x).1)
    (fun x _=>(range p Q a s f o.ask x).2)

end LateAuxiliaryDeficientRatio
#print axioms LateAuxiliaryDeficientRatio.original
#print axioms LateAuxiliaryDeficientRatio.accepted
