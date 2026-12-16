module

public import LateAuxiliaryLowerScalar
public import LateAuxiliaryAcceptedGuard
public import LateAuxiliaryCountDecomposition
public import LateAuxiliarySiteMeanCompare

@[expose] public section

/-! Astra 6.2. True realized count normalizers, with and without actual
setup acceptance, on the original late auxiliary coefficient tape. -/
noncomputable section
namespace LateAuxiliaryRealizedFloor
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryProjectionReference LateAuxiliaryWeightedThin LateAuxiliaryPhysicalCentre
open AuxiliaryPrintedScales AuxiliaryOriginalMoment OriginalFieldLaw
open PhysicalPointTest
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open PhysicalAuxiliaryCountLaw (tape completed)
open AuxiliaryCompletedLaw (observed)
open PhysicalAcceptedMoments (accept)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 28000

def hitsOnWord {j N n q : ℕ} {r : Row} (p Q a : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (o : Request (exponent j r N)) (xs : List (Option ℤ)) : ℝ :=
  observed (LateAuxiliaryCountDecomposition.hits p Q a s f o) (completed xs)

theorem range {j N n q : ℕ} {r : Row} (p Q a : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (o : Request (exponent j r N)) (xs : List (Option ℤ)) :
    0≤hitsOnWord p Q a s f o xs ∧
    hitsOnWord p Q a s f o xs≤count q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q (a,s) := by
  unfold hitsOnWord
  have cnt : 0≤count q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q (a,s) := Nat.cast_nonneg _
  cases completed (d:=n+2) xs with
  | none => exact ⟨le_rfl,cnt⟩
  | some z =>
    change 0≤LateAuxiliaryCountDecomposition.hits p Q a s f o z ∧
      LateAuxiliaryCountDecomposition.hits p Q a s f o z≤count q p _ _ _ Q (a,s)
    unfold LateAuxiliaryCountDecomposition.hits
    split
    · exact ⟨le_rfl,cnt⟩
    · refine ⟨sum_nonneg (fun v _=>((test o).unit _).1),?_⟩
      have h := sum_le_sum (s:=points (j:=j) (r:=r) (N:=N) q p Q a s)
        (fun v _=>((test o).unit (FifthChildPointCase.value q Q a f v z)).2)
      simpa only [sum_const,nsmul_eq_mul,mul_one] using! h

theorem guardedZero {j N n q : ℕ} {r : Row} (p Q a : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (o : Request (exponent j r N)) (xs : List (Option ℤ)) (bad : Q∣N) :
    hitsOnWord p Q a s f o xs=0 := by
  unfold hitsOnWord
  cases completed (d:=n+2) xs <;> simp [observed,LateAuxiliaryCountDecomposition.hits,bad]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q], n+2=fieldDegree j N →
      0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(F : Polynomial (ZMod 2)), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),¬Q∣N →
      ∀s : ZMod q,(q=1 ∨ admissible q Q a s) → ∀jp : 0<N.size,
      let f := base.form Q a
      let P := tape (Q:=Q) (r:=a) N jp f s
      let Z := hitsOnWord p Q a s f o.ask
      let m := reference j r N q p
      let m₀ := weightedReference q p o.ask
      let k := count q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q (a,s)
      let S := siteSum q p Q a s o.ask
      0<m ∧ 0<m₀ ∧
      lowerConstant*S≤P.mean Z ∧
      lowerConstant*exp (-H N)*k≤P.mean Z ∧
      (lowerConstant*exp (reserve j*H N)/m)*k≤P.mean Z ∧
      (m/2≤k → (lowerConstant/(8*capFactor))*m₀≤P.mean Z) := by
  have bp := (scalePos late r).1
  filter_upwards [LateAuxiliaryLowerScalar.actual rh grh late row ω ω0,
    LateAuxiliaryWeight.combined rh grh late row 0 ω (by norm_num) ω0,
    LateAuxiliarySiteMeanCompare.sites rh grh late row ω ω0,
    LateAuxiliaryWeightedProjection.mLower rh late row,
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0,LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2]
      with N lower product cmp rpop wpop law caps qmin
  intro n q p inst deg pp tag kind req rough F mon irr bd base o Q hQ a ha branch s ad jp f P Z m m₀ k S
  let J := points (j:=j) (r:=r) (N:=N) q p Q a s
  let α := lowerConstant
  let δ := actualDensity q Q a o.ask
  let R := fun (v : ℕ×ℕ) x=>(test o.ask).read (FifthChildPointCase.value q Q a f v x)
  have α0 : 0≤α := lowerConstant_pos.le
  have mp : 0<m := (exp_pos _).trans_le (rpop q p pp kind req)
  have m0p : 0<m₀ := (exp_pos _).trans_le (wpop q p pp kind req o)
  have qp := NeZero.pos q
  have qY := (caps q p qp pp req).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have root := law n q Q a deg qY qKind f s ad (fun _=>0) (by simp)
  have rootp : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N f s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le root.1
  have mean : P.mean Z=∑v∈J,AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=a) N f s (R v) := by
    rw [show P.mean Z=P.mean (fun xs=>observed (LateAuxiliaryCountDecomposition.hits p Q a s f o.ask) (completed xs)) from rfl]
    rw [PhysicalAuxiliaryCountLaw.integrate (Q:=Q) (r:=a) N jp f s rootp,
      AuxiliaryCompletedLaw.ofZero (Q:=Q) (r:=a) N f s (observed (LateAuxiliaryCountDecomposition.hits p Q a s f o.ask)) rfl]
    change AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=a) N f s (LateAuxiliaryCountDecomposition.hits p Q a s f o.ask)=_
    have hEq : LateAuxiliaryCountDecomposition.hits p Q a s f o.ask=(fun x=>∑v∈J,R v x) := by
      funext x
      exact if_neg branch
    rw [hEq]
    exact AuxiliarySquareExpansion.sum (Q:=Q) (r:=a) N f s J R
  have lo (v : ℕ×ℕ) (vm : v∈J) :
      exp (-H N)≤δ v ∧ α*δ v≤AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=a) N f s (R v) :=
    lower n q p deg pp tag kind req rough F mon irr bd base o Q hQ a ha s ad v vm
  have left : α*S≤P.mean Z := by
    rw [mean]
    change α*(if Q∣N then 0 else ∑v∈J,δ v)≤_
    rw [if_neg branch,mul_sum]
    exact sum_le_sum (fun v vm=>(lo v vm).2)
  have bits : (α*exp (-H N))*k≤P.mean Z := by
    rw [mean]
    calc
      _ = ∑_v∈J,α*exp (-H N) := by rw [show k=(J.card:ℝ) from rfl,sum_const,nsmul_eq_mul,mul_comm (J.card:ℝ)]
      _ ≤ _ := sum_le_sum (fun v vm=>(mul_le_mul_of_nonneg_left (lo v vm).1 α0).trans (lo v vm).2)
  have reserve (v : ℕ×ℕ) (vm : v∈J) : exp (LateAuxiliarySchedule.reserve j*H N)≤m*δ v := by
    let X := AuxiliaryPointDensity.radius (du j) N q Q a v
    have X0 : 0≤X := by dsimp only [X,AuxiliaryPointDensity.radius,AuxiliaryPrintedEndpoint.outer];positivity
    exact (product q p Q a pp kind req hQ ha s v vm X o
      (by simpa only [rpow_zero,mul_one] using! div_le_self X0 (by norm_num : (1:ℝ)≤2)) le_rfl).2
  have relative : (α*exp (LateAuxiliarySchedule.reserve j*H N)/m)*k≤P.mean Z := by
    rw [mean,show (α*exp (LateAuxiliarySchedule.reserve j*H N)/m)*k=
      ∑_v∈J,α*exp (LateAuxiliarySchedule.reserve j*H N)/m from
        by rw [show k=(J.card:ℝ) from rfl,sum_const,nsmul_eq_mul,mul_comm (J.card:ℝ)]]
    apply sum_le_sum
    intro v vm
    apply le_trans _ (lo v vm).2
    apply (div_le_iff₀ mp).mpr
    exact (mul_le_mul_of_nonneg_left (reserve v vm) α0).trans_eq (by ring)
  refine ⟨mp,m0p,left,bits,relative,?_⟩
  intro populated
  have c0 : 0<capFactor := exp_pos _
  have cap : m₀*k≤4*capFactor*m*S := by
    change m₀*(J.card:ℝ)≤4*capFactor*m*(if Q∣N then 0 else ∑v∈J,δ v)
    rw [if_neg branch,mul_sum,mul_comm m₀,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun v vm=>cmp q p pp kind req o Q hQ a ha s v vm)
  have enough := mul_le_mul_of_nonneg_left populated m0p.le
  have lowerS : m₀/(8*capFactor)≤S := by
    apply (div_le_iff₀ (mul_pos (by norm_num) c0)).mpr
    apply (mul_le_mul_iff_left₀ mp).mp
    linarith only [enough,cap]
  have h := (mul_le_mul_of_nonneg_left lowerS α0).trans left
  convert h using 1; ring

end LateAuxiliaryRealizedFloor
#print axioms LateAuxiliaryRealizedFloor.original
