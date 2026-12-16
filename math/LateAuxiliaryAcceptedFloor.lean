module

public import LateAuxiliaryRealizedFloor
public import AcceptedCountTransfer

@[expose] public section

/-! Astra 6.2. Acceptance on the actual physical setup keeps the true
mean of every populated auxiliary fibre and every eligible scalar site. -/
noncomputable section
namespace LateAuxiliaryAcceptedFloor
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryRealizedFloor
open AuxiliaryPrintedScales AuxiliaryOriginalMoment OriginalFieldLaw FiniteExpectation
open PhysicalPointTest
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open PhysicalAuxiliaryCountLaw (tape completed)
open AuxiliaryCompletedLaw (observed)
open PhysicalAcceptedMoments (accept)
open FifthOwnRationalPopulation (timeTop)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 23000

def relative (N : ℕ) : ℝ := (4/lowerConstant)*exp (-H N)

theorem prices : ∀ᶠ N : ℕ in atTop,2*exp (-(2*H N))≤1/2 ∧ relative N≤1/2 := by
  have c := lowerConstant_pos
  filter_upwards [timeTop.eventually_ge_atTop (max 2 (log (8/lowerConstant)))] with N h
  have h₁ := (le_max_left _ _).trans h
  have h₂ := (le_max_right _ _).trans h
  have first : 4≤exp (2*H N) := by linarith only [add_one_le_exp (2*H N),h₁]
  have second : 8/lowerConstant≤exp (H N) :=
    (exp_log (div_pos (by norm_num) c)).symm.le.trans (exp_le_exp.mpr h₂)
  refine ⟨?_,?_⟩
  · rw [exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith only [first]
  · rw [relative,exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    have h := mul_le_mul_of_nonneg_left second (by norm_num : (0:ℝ)≤1/2)
    convert h using 1; ring

private theorem stable {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (Z : Ω→ℝ)
    (N : ℕ) (k : ℝ) (k0 : 0≤k)
    (z0 : ∀x∈P.support,0≤Z x) (z1 : ∀x∈P.support,Z x≤k)
    (loss : 1-P.prob A≤2*exp (-(2*H N))) (small : 2*exp (-(2*H N))≤1/2) :
    1/2≤P.prob A ∧ |(conditioned P A).mean Z-P.mean Z|≤4*exp (-(2*H N))*k := by
  have ap : 1/2≤P.prob A := by linarith only [loss,small]
  have z := (AcceptedCountTransfer.shift P A Z z0 z1).trans (mul_le_mul_of_nonneg_right loss k0)
  have t := mul_le_mul_of_nonneg_right ap (abs_nonneg ((conditioned P A).mean Z-P.mean Z))
  exact ⟨ap,by linarith only [z,t]⟩

theorem shift (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n q p : ℕ) [NeZero q], n+2=fieldDegree j N →
      0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(F : Polynomial (ZMod 2)), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),IsUnit (Q:ZMod N) →
      ∀s : ZMod q,(q=1 ∨ admissible q Q a s) → ∀jp : 0<N.size,
      let f := base.form Q a
      let P := tape (Q:=Q) (r:=a) N jp f s
      let A := accept (N:=N) Q a f
      let Z := hitsOnWord p Q a s f o.ask
      let k := count q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q (a,s)
      1/2≤P.prob A ∧
      |(conditioned P A).mean Z-P.mean Z|≤relative N*P.mean Z ∧
      (1/2:ℝ)*P.mean Z≤(conditioned P A).mean Z ∧
      |(conditioned P A).mean Z-P.mean Z|≤4*exp (-(2*H N))*k := by
  have bp := (scalePos late r).1
  filter_upwards [LateAuxiliaryRealizedFloor.original rh grh late row ω ω0,
    LateAuxiliaryAcceptedGuard.original late 2 (by norm_num),prices,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2]
    with N lower guard en caps qmin
  intro nz odd rough n q p inst deg pp tag kind req restricted F mon irr bd base o Q hQ a ha qu s ad jp f P A Z k
  have branch := (fieldPrimeData hQ).1.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime Q N).mp qu)
  have qY := (caps q p (NeZero.pos q) pp req).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q ∧ admissible q Q a s := by
    rcases kind with h|⟨pr,yq⟩
    · exact Or.inl h
    · exact Or.inr ⟨pr,qmin.trans_le yq,ad.resolve_left pr.ne_one⟩
  have loss := guard odd rough deg base hQ ha qu qY s qKind jp
  have raw := lower n q p deg pp tag kind req restricted F mon irr bd base o Q hQ a ha branch s ad jp
  have k0 : 0≤k := Nat.cast_nonneg _
  have estimate := stable P A Z N k k0 (fun x _=>(range p Q a s f o.ask x).1)
    (fun x _=>(range p Q a s f o.ask x).2) loss en.1
  have α := lowerConstant_pos
  have rel0 : 0≤relative N :=
    mul_nonneg (div_nonneg (by norm_num) α.le) (exp_pos _).le
  have rel : 4*exp (-(2*H N))*k≤relative N*P.mean Z := by
    calc
      _ = relative N*((lowerConstant*exp (-H N))*k) := by
        dsimp only [relative]
        rw [show -(2*H N)=-H N+ -H N by ring,exp_add]
        field_simp [α.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left raw.2.2.2.1 rel0
  have shrink := estimate.2.trans rel
  have nonnegative : 0≤P.mean Z := P.mean_nonneg (fun x _=>(range p Q a s f o.ask x).1)
  have half := mul_le_mul_of_nonneg_right en.2 nonnegative
  exact ⟨estimate.1,shrink,by linarith only [(abs_le.mp shrink).1,half],estimate.2⟩

theorem point (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n q p : ℕ) [NeZero q], n+2=fieldDegree j N →
      0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(F : Polynomial (ZMod 2)), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),IsUnit (Q:ZMod N) →
      ∀s : ZMod q,(q=1 ∨ admissible q Q a s) → ∀jp : 0<N.size,
      ∀v∈AuxiliaryTaggedPoints.points q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q a s,
      let f := base.form Q a
      let P := tape (Q:=Q) (r:=a) N jp f s
      let A := accept (N:=N) Q a f
      let Z := fun xs=>observed (fun x=>(test o.ask).read (FifthChildPointCase.value q Q a f v x)) (completed xs)
      let d := actualDensity q Q a o.ask v
      lowerConstant*d≤P.mean Z ∧ lowerConstant/2*d≤(conditioned P A).mean Z ∧
      |(conditioned P A).mean Z-P.mean Z|≤4*exp (-(2*H N)) := by
  have bp := (scalePos late r).1
  filter_upwards [LateAuxiliaryLowerScalar.actual rh grh late row ω ω0,
    LateAuxiliaryAcceptedGuard.original late 2 (by norm_num),prices,
    LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2]
    with N lower guard en tape caps qmin
  intro nz odd rough n q p inst deg pp tag kind req restricted F mon irr bd base o Q hQ a ha qu s ad jp v hv f P A Z d
  have qp := NeZero.pos q
  have qY := (caps q p qp pp req).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have marked : q=1 ∨ q.Prime ∧ 2<q ∧ admissible q Q a s := by
    rcases qKind with h|⟨pr,q2⟩
    · exact Or.inl h
    · exact Or.inr ⟨pr,q2,ad.resolve_left pr.ne_one⟩
  have loss := guard odd rough deg base hQ ha qu qY s marked jp
  have root := tape n q Q a deg qY qKind f s ad (fun _=>0) (by simp)
  have rootp : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N f s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le root.1
  have raw := lower n q p deg pp tag kind req restricted F mon irr bd base o Q hQ a ha s ad v hv
  have μ : lowerConstant*d≤P.mean Z := by
    change _≤P.mean (fun xs=>observed _ (completed xs))
    rw [PhysicalAuxiliaryCountLaw.integrate (Q:=Q) (r:=a) N jp f s rootp,
      AuxiliaryCompletedLaw.ofZero (Q:=Q) (r:=a) N f s
        (observed (fun x=>(test o.ask).read (FifthChildPointCase.value q Q a f v x))) rfl]
    exact raw.2
  have pointwise (xs : List (Option ℤ)) : 0≤Z xs ∧ Z xs≤1 := by
    dsimp only [Z]
    cases completed (d:=n+2) xs with
    | none => exact ⟨le_rfl,zero_le_one⟩
    | some x => exact (test o.ask).unit _
  have estimate := (stable P A Z N 1 zero_le_one (fun x _=>(pointwise x).1)
    (fun x _=>(pointwise x).2) loss en.1).2
  rw [mul_one] at estimate
  have c := lowerConstant_pos
  have tiny : 4*exp (-(2*H N))≤(lowerConstant/2)*d := by
    calc
      _ = relative N*(lowerConstant*exp (-H N)) := by
        dsimp only [relative]
        rw [show -(2*H N)=-H N+ -H N by ring,exp_add]
        field_simp [c.ne'] <;> ring
      _ ≤ (1/2:ℝ)*(lowerConstant*exp (-H N)) :=
        mul_le_mul_of_nonneg_right en.2 (mul_nonneg c.le (exp_pos _).le)
      _ = (lowerConstant/2)*exp (-H N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left raw.1 (div_nonneg c.le (by norm_num))
  exact ⟨μ,by linarith only [(abs_le.mp estimate).1,tiny,μ],estimate⟩

end LateAuxiliaryAcceptedFloor
#print axioms LateAuxiliaryAcceptedFloor.shift
#print axioms LateAuxiliaryAcceptedFloor.point
