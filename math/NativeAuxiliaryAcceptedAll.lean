module

public import NativeAuxiliaryAcceptedCount
import all AuxiliaryPrintedNativeMoments
import all NativeAuxiliaryAcceptedCount

@[expose] public section

/-! Astra 6.2. The actual accepted count on every auxiliary row. The
conditional means and the two normalized second moments use original
rational weights and the exact finite setup acceptance event. -/
noncomputable section
namespace NativeAuxiliaryAcceptedAll

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliarySignedScales AuxiliaryDividedAnchors
open OriginalMainCalibration PhysicalPointTest AuxiliaryFiniteTransfer
open AuxiliarySquareExpansion (mass)
open AuxiliaryPrintedNativeMoments (hits weight lowerConstant lowerConstant_pos)
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedTransfer
open NativeAuxiliaryAcceptedMeasure (Address Joint)
open NativeAuxiliaryAcceptedInputs NativeAuxiliaryAcceptedGuards PhysicalAcceptedMoments
open FiniteExpectation OriginalFieldLaw
open FifthOwnRationalPopulation (envLower timeTop)
open scoped Classical Topology BigOperators
open private admissibleLabel from AuxiliaryPrintedNativeMoments
open private originalPositive from NativeAuxiliaryAcceptedCount
set_option maxHeartbeats 13500000
set_option maxRecDepth 18000

private theorem tiny {a t : ℝ} (ap : 0<a) (tp : 0<t) :
    ∀ᶠ N : ℕ in atTop,exp (-(a*H N))≤t := by
  filter_upwards [timeTop.eventually_ge_atTop (-log t/a)] with N h
  rw [←exp_log tp]
  exact exp_le_exp.mpr (by have hi := (div_le_iff₀ ap).mp h;linarith)

theorem prices (ω : ℝ) :
    ∀ᶠ N : ℕ in atTop,
    let δ := exp (-(4*H N))
    72*δ≤1/2 ∧ 72*δ≤1/(4*globalC ω) ∧
      18*(2*δ)≤lowerConstant*exp (-H N) ∧ 16*exp (-(71/100:ℝ)*H N)≤1/48 := by
  have a := lowerConstant_pos
  have c := globalCpos ω
  filter_upwards [tiny (a:=4) (t:=1/144) (by norm_num) (by norm_num),
    tiny (a:=4) (t:=1/(288*globalC ω)) (by norm_num) (by positivity),
    tiny (a:=3) (t:=lowerConstant/36) (by norm_num) (by positivity),
    tiny (a:=71/100) (t:=1/768) (by norm_num) (by norm_num)] with N h j k l
  refine ⟨by linarith only [h],?_,?_,?_⟩
  · have a := (le_div_iff₀ (show 0<288*globalC ω by positivity)).mp j
    apply (le_div_iff₀ (show 0<4*globalC ω by positivity)).mpr
    nlinarith only [a]
  · have b := (le_div_iff₀ (show (0:ℝ)<36 by norm_num)).mp k
    have eq : -(4*H N)=-(3*H N)+(-H N) := by ring
    rw [eq,exp_add]
    nlinarith only [mul_le_mul_of_nonneg_right b (exp_pos (-H N)).le]
  · rw [show -(71/100:ℝ)*H N = -(71/100*H N) by ring]
    linarith only [l]

private theorem atUnit {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (Z : Ω→ℝ)
    {b k δ : ℝ} (b0 : 0≤b) (small : δ≤1/2) (space : 18*δ≤k)
    (above : k*b≤P.mean Z) (loss : 1-P.prob A≤δ)
    (zrange : ∀x∈P.support,0≤Z x ∧ Z x≤b) :
    0<P.prob A ∧ |(conditioned P A).mean Z-P.mean Z|≤P.mean Z/9 ∧
    P.prob A*((conditioned P A).mean (fun x=>(Z x)^2)/((conditioned P A).mean Z)^2)≤
      (81/64:ℝ)*(P.mean (fun x=>(Z x)^2)/(P.mean Z)^2) := by
  have h := PhysicalAcceptedMoments.moments P A Z b δ k
    (fun x hx=>(zrange x hx).1) (fun x hx=>(zrange x hx).2) b0 above loss small space
  have a : (1/2:ℝ)≤P.prob A := by linarith only [loss,small]
  have mu := P.mean_nonneg (fun x hx=>(zrange x hx).1)
  have room : (1-P.prob A)*b≤P.prob A*(P.mean Z/9) := calc
    _ ≤ δ*b := mul_le_mul_of_nonneg_right loss b0
    _ ≤ (1/2)*(P.mean Z/9) := by nlinarith only [mul_le_mul_of_nonneg_right space b0,above]
    _ ≤ _ := mul_le_mul_of_nonneg_right a (div_nonneg mu (by norm_num))
  exact ⟨h.1,(mul_le_mul_iff_right₀ h.1).mp
    ((AcceptedCountTransfer.shift P A Z (fun x hx=>(zrange x hx).1)
      (fun x hx=>(zrange x hx).2)).trans room),h.2.2⟩

def Result (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) : Prop :=
    ∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂)
      (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let f := base.form
    ∃ (jp : 0<N.size) (env : 0<envSize M) (wp : 0<avg q M (weight N f))
      (w0 : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤weight N f Q t),
    let E := machine (q:=q) jp R p f o.ask env wp w0
    (1:ℝ)/2≤fraction E ∧ μ E/2≤acceptedMean E ∧ acceptedMean E≤2*μ E ∧
    0<acceptedMean E ∧ acceptedSquare E/(acceptedMean E)^2≤4*globalC ω ∧
    acceptedFibres E≤(81/32:ℝ)*fibreC ω ∧
    ∀Q∈fieldPrimes M,∀t∈labels q M Q,IsUnit (Q:ZMod N) →
      let z : Address q := ⟨Q,t⟩
      0<(E.localLaw z).prob (E.A z) ∧
      |(onFibre E z).mean (E.Z z)-(E.localLaw z).mean (E.Z z)|≤(E.localLaw z).mean (E.Z z)/9

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,Result R ω ω0 N := by
  filter_upwards [AuxiliaryPrintedNativeMoments.original rh grh row ω ω0,
    labelData rh grh row ω ω0, AuxiliaryActualRationalLaw.actual rh grh row,
    AuxiliaryActualBudget.trueReference rh row, fibreLoss row 4 (by norm_num),
    nonunits rh 4 (by norm_num), requestCaps row, prices ω,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually AuxiliaryFieldGeometry.priceSmall,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2]
    with N originalData labelsData rational floor setup badDensity caps price m32 mprice jp qmin
  unfold Result
  intro nz odd rough n q p inst deg pp tag pc kind req roughSmall B₂ mon irr bd base o M f
  let V:=alphabet d (value R.width) N
  let y:=alphabet mainD a N
  let W:=weight (q:=q) N f
  let Z:=hits (q:=q) R N p f o.ask
  let δ:=exp (-(4*H N))
  let k:=lowerConstant*exp (-H N)
  let m:=AuxiliaryTwentyReferences.ref R N q p
  let cnt:=AuxiliaryOriginalMoment.count q p y M V
  let mu:=fun Q (t : ℕ×ZMod q)=>finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2)
  let second:=fun Q (t : ℕ×ZMod q)=>finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun x=>(Z Q t.1 t.2 x)^2)
  have old := originalData n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o
  have ld := labelsData n q p deg pp tag kind req roughSmall B₂ mon irr bd base o
  have env : 0<envSize M :=
    (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32) : 0<(M:ℝ)))
      (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le m32))))).trans_le
      (envLower rh m32 mprice)
  have wl : (1:ℝ)/8≤avg q M W := old.1
  have wp : 0<avg q M W := (by norm_num : (0:ℝ)<1/8).trans_le wl
  have w0 (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) : 0≤W Q t :=
    (by norm_num : (0:ℝ)≤1/4).trans (ld Q hQ t ht).2.1
  refine ⟨jp,env,wp,w0,?_⟩
  let E := machine (q:=q) jp R p f o.ask env wp w0
  have zn (z : Address q) (x : Word) : 0≤E.Z z x := (tapeRange R N p f o.ask z.1 z.2 x).1
  have ki : 0<k := mul_pos lowerConstant_pos (exp_pos _)
  have mp : 0<m := (exp_pos _).trans_le (floor q p pp kind req)
  have qcap := (caps q p (NeZero.pos q) pp req).2.1
  have origMom (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      (E.localLaw ⟨Q,t⟩).mean (E.Z ⟨Q,t⟩)=mu Q t ∧
      (E.localLaw ⟨Q,t⟩).mean (fun x=>(E.Z ⟨Q,t⟩ x)^2)=second Q t :=
    ⟨readMean jp (f Q t.1) t.2 (ld Q hQ t ht).1 (Z Q t.1 t.2),
      readSecond jp (f Q t.1) t.2 (ld Q hQ t ht).1 (Z Q t.1 t.2)⟩
  have wdef : E.w=W := rfl
  have shapeMean : μ E=avg q M (fun Q t=>W Q t*mu Q t)/avg q M W := by
    unfold μ
    rw [meanFormula]
    congr 1
    apply le_antisymm <;> apply avgMono <;> intro Q hQ t ht <;>
      simp only [wdef, NativeAuxiliaryAcceptedTransfer.count, (origMom Q hQ t ht).1,le_refl]
  have shapeSecond : square E=avg q M (fun Q t=>W Q t*second Q t)/avg q M W := by
    unfold square
    rw [meanFormula]
    congr 1
    apply le_antisymm <;> apply avgMono <;> intro Q hQ t ht <;>
      simp only [wdef, NativeAuxiliaryAcceptedTransfer.count, (origMom Q hQ t ht).2,le_refl]
  have shapeFibres : originalFibres E=
      avg q M (fun Q t=>(W Q t*second Q t)/(mu Q t)^2)/avg q M W := by
    unfold originalFibres
    congr 1
    apply le_antisymm <;> apply avgMono <;> intro Q hQ t ht <;>
      simp only [wdef,fibreRatio,(origMom Q hQ t ht).2,(origMom Q hQ t ht).1,mul_div_assoc,le_refl]
  have gp : 0<μ E := by
    rw [shapeMean]
    apply div_pos _ wp
    exact originalPositive ki mp wl
      (fun Q hQ t ht=>⟨w0 Q hQ t ht,(ld Q hQ t ht).2.2.1,Nat.cast_nonneg _,(ld Q hQ t ht).2.2.2⟩)
      (((rational q p pp pc kind req).1).trans price.2.2.2)
  have global : square E/(μ E)^2≤globalC ω := by
    rw [shapeMean,shapeSecond]
    exact old.2.1
  have fbound : originalFibres E≤fibreC ω := by
    rw [shapeFibres]
    exact old.2.2.1
  have priceGuard (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q)
      (unit : IsUnit (Q:ZMod N)) : 1-(E.localLaw ⟨Q,t⟩).prob (E.A ⟨Q,t⟩)≤2*δ := by
    have hr : t.1∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
    have admiss := admissibleLabel (kind.imp_right And.left) ht
    have cond : q=1 ∨ q.Prime ∧ 2<q ∧ admissible q Q t.1 t.2 := by
      rcases admiss with h|h
      · exact Or.inl h
      · rcases kind with h'|⟨pr,low⟩
        · exact Or.inl h'
        · exact Or.inr ⟨pr,qmin.trans_le low,h⟩
    exact setup odd rough deg base hQ hr unit qcap t.2 cond jp
  have localAll (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q)
      (unit : IsUnit (Q:ZMod N)) :
      let z : Address q := ⟨Q,t⟩
      0<(E.localLaw z).prob (E.A z) ∧
      |(onFibre E z).mean (E.Z z)-(E.localLaw z).mean (E.Z z)|≤(E.localLaw z).mean (E.Z z)/9 ∧
      (E.localLaw z).prob (E.A z)*acceptedFibreRatio E z≤(81/64:ℝ)*fibreRatio E z := by
    apply atUnit (b:=cnt Q t) (k:=k) (δ:=2*δ)
    · exact Nat.cast_nonneg _
    · have a := price.1
      change 72*δ≤1/2 at a
      linarith only [a, (exp_pos (-(4*H N))).le]
    · exact price.2.2.1
    · rw [(origMom Q hQ t ht).1]
      exact (ld Q hQ t ht).2.2.2
    · exact priceGuard Q hQ t ht unit
    · intro xs _
      exact tapeRange R N p f o.ask Q t xs
  let bad := fun Q : ℕ=>if IsUnit (Q:ZMod N) then (0:ℝ) else 1
  have priceAll : loss E≤72*δ := by
    have lossFormula : loss E=
        avg q M (fun Q t=>W Q t*(E.localLaw ⟨Q,t⟩).prob (fun x=>¬E.A ⟨Q,t⟩ x))/avg q M W := by
      unfold loss Law.prob
      rw [meanFormula,wdef]
      congr 1
    have per := avgMono (q:=q) (M:=M)
      (f:=fun Q t=>W Q t*(E.localLaw ⟨Q,t⟩).prob (fun x=>¬E.A ⟨Q,t⟩ x))
      (g:=fun Q t=>3*(2*δ)+3*bad Q) (fun Q hQ t ht=>by
        let P := E.localLaw ⟨Q,t⟩
        let A := E.A ⟨Q,t⟩
        have c := AcceptedCountTransfer.complement P A
        have fpos : 0≤P.prob (fun x=>¬A x) := P.mean_nonneg (fun x _=>by
          by_cases hs : A x <;> simp [hs])
        have wupper := (ld Q hQ t ht).2.2.1
        have x := mul_le_mul_of_nonneg_right wupper fpos
        by_cases good : IsUnit (Q:ZMod N)
        · have room := priceGuard Q hQ t ht good
          change 1-P.prob A≤2*δ at room
          simp only [bad,if_pos good,mul_zero,add_zero]
          change W Q t*P.prob (fun x=>¬A x)≤_
          linarith only [x,c,room]
        · have val : P.prob A=0 := forbiddenProbability P (f Q t.1) good
          simp only [bad,if_neg good,mul_one]
          change W Q t*P.prob (fun x=>¬A x)≤_
          linarith only [x,c,val,(exp_pos (-(4*H N))).le])
    rw [avgAdd,avgScale q M 3 (fun Q _=>bad Q)] at per
    have badRaw : originalMean M (fun Q _=>bad Q)≤δ := by
      refine le_trans (b:=originalMean (height d N) (fun Q _=>if IsUnit (Q:ZMod N) then 0 else 1)) ?_ ?_
      · exact (by rfl : originalMean M (fun Q _=>bad Q)=_).le
      · convert badDensity using 1
        congr 1
        funext Q _
        by_cases u : IsUnit (Q:ZMod N)
        · simp only [if_pos u]
        · simp only [if_neg u]
    have raw := per.trans (add_le_add (avgConst (q:=q) (show 0≤3*(2*δ) by positivity) env)
      (mul_le_mul_of_nonneg_left ((avgRationalBound env bad (fun Q=>by
        dsimp only [bad];split <;> norm_num)).trans badRaw) (by norm_num)))
    rw [lossFormula]
    apply (div_le_iff₀ wp).mpr
    have fit := mul_le_mul_of_nonneg_left wl (show 0≤72*δ by positivity)
    linarith only [raw,fit]
  have ans := transfer E (globalCpos ω) gp global
    (priceAll.trans price.2.1) (priceAll.trans price.1) zn (fibreCnonneg ω) fbound
    (fun Q hQ t ht=>by
      let z : Address q := ⟨Q,t⟩
      by_cases unit : IsUnit (Q:ZMod N)
      · exact (localAll Q hQ t ht unit).2.2
      · have zp : (E.localLaw z).prob (E.A z)=0 := forbiddenProbability _ _ unit
        change (E.localLaw z).prob (E.A z)*acceptedFibreRatio E z≤_
        rw [zp,zero_mul]
        exact mul_nonneg (by norm_num) (div_nonneg
          ((E.localLaw z).mean_nonneg (fun _ _=>sq_nonneg _)) (sq_nonneg _)))
  exact ⟨ans.1,ans.2.1,ans.2.2.1,ans.2.2.2.1,ans.2.2.2.2.1,ans.2.2.2.2.2,
    fun Q hQ t ht unit=>⟨(localAll Q hQ t ht unit).1,(localAll Q hQ t ht unit).2.1⟩⟩

theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ R∈table,Result R ω ω0 N := by
  simp only [←List.mem_toFinset]
  exact (eventually_all_finset table.toFinset).mpr (fun R h=>fixed rh grh (List.mem_toFinset.mp h) ω ω0)

end NativeAuxiliaryAcceptedAll
