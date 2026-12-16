module

public import FifthChildConditionalCount

@[expose] public section

/-! Astra 6.2. The actual level-one coefficient law at every admissible odd
modulus in the same first-child box. -/
noncomputable section
namespace FifthChildAnyModulus
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open SignedCellTransport CoefficientCellLaw BinaryCoefficientLaw PhysicalCoefficientGrid
open CoefficientPhaseLattice CoefficientRectangles
open scoped Classical BigOperators Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

/-- Primitive projective points at a finite slope have unit denominator,
even when the prime lies inside or below the physical denominator strip. -/
theorem denominatorUnit {q y M V Q r : ℕ} [Fact q.Prime] {s : ZMod q} {v : ℕ×ℕ}
    (h : PointData q y M V Q r s v) : v.2.Coprime q := by
  apply Nat.Coprime.symm
  apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
  intro vb
  have bz : (v.2:ZMod q)=0 := (ZMod.natCast_eq_zero_iff v.2 q).mpr vb
  have az : (v.1:ZMod q)=0 := by rw [h.slope,bz,mul_zero]
  have va : q∣v.1 := (ZMod.natCast_eq_zero_iff v.1 q).mp az
  have div := Nat.dvd_gcd va vb
  have cop : v.1.gcd v.2=1 := h.primitive
  rw [cop] at div
  exact (Fact.out : q.Prime).ne_one (Nat.dvd_one.mp div)

theorem pointSlope {q y M V Q r : ℕ} [Fact q.Prime] {s : ZMod q} {v : ℕ×ℕ}
    (h : PointData q y M V Q r s v) : FieldIncidences.slope q v=s.val := by
  have nz : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr (denominatorUnit h)).ne_zero
  unfold FieldIncidences.slope
  rw [h.slope,mul_assoc,mul_inv_cancel₀ nz,mul_one]

theorem multiplierModUnit {q y M V Q r : ℕ} [Fact q.Prime] (q2 : 2<q)
    {s : ZMod q} (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) :
    (FifthSourceIdealPair.multiplier Q r v:ZMod q)≠0 := by
  have bu := (ZMod.isUnit_iff_coprime v.2 q).mpr (denominatorUnit hv)
  have z2 : (2:ZMod q)≠0 := fun h => (not_le.mpr q2)
    (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have nz : ((Q:ZMod q)*s-r)≠0 := sub_ne_zero.mpr (Ne.symm hs)
  have mul : (FifthSourceIdealPair.multiplier Q r v:ZMod q)=2*(((Q:ZMod q)*s-r)*v.2) := by
    unfold FifthSourceIdealPair.multiplier
    push_cast
    rw [hv.slope]
    ring
  rw [mul]
  exact mul_ne_zero z2 (mul_ne_zero nz bu.ne_zero)

theorem multiplierUnit {q y M V Q r : ℕ} [Fact q.Prime] (q2 : 2<q)
    {s : ZMod q} (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) :
    IsCoprime (q:ℤ) (FifthSourceIdealPair.multiplier Q r v) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
  intro dv
  exact multiplierModUnit q2 hs hv
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd_left.mpr dv))

def scalarRoot {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) {s : ZMod q} (hs : admissible q Q r s) {v : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) : ScalarConditioned.Root :=
  FifthSourceIdealPair.makeRoot q (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q r v)
    (multiplierModUnit q2 hs hv) (multiplierUnit q2 hs hv)

private def childConstantCoefficients (n : ℕ) (c : ℤ) (i : Fin (n+2)) : ℤ := if i=0 then c else 0

private theorem childConstantEvaluation (n : ℕ) (v : ℕ×ℕ) (c : ℤ) :
    ScalarCoefficientPlane.target n v.1 v.2 (childConstantCoefficients n c)=c*(v.2:ℤ)^(n+1) := by
  unfold ScalarCoefficientPlane.target EvaluationPlane.homogeneous childConstantCoefficients
  rw [sum_eq_single (0:Fin (n+2))]
  · simp
  · intro i _ unequal
    simp [unequal]
  · simp

/-- An admissible incoming root gives a common lattice anchor for two
untagged child points. The anchor uses a single constant coefficient;
the random coefficients remain those of the conditioned original law. -/
theorem commonRootInput {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q)
    (s : ZMod q) (hs : admissible q Q r s) {v w : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (hw : PointData q y M V Q r s w)
    (g : Geometry) (left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ))) (right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ))) :
    ∃ (root : Root g n) (a : Input g n root),
      root.q=(q:ℤ) ∧ a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
      a.h=FifthSourceUnit.step Q r v ∧ a.h'=FifthSourceUnit.step Q r w ∧
      FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val := by
  have la : g.a=(v.1:ℤ) := congrArg Prod.fst left
  have lb : g.b=(v.2:ℤ) := congrArg Prod.snd left
  have ra : g.A=(w.1:ℤ) := congrArg Prod.fst right
  have rb : g.B=(w.2:ℤ) := congrArg Prod.snd right
  have eqDet : PairGeometry.det g.a g.b g.A g.B=FifthIncoming.sourceDet v w := by
    rw [la,lb,ra,rb]
    rfl
  have distinct : v≠w := by
    intro same
    have det := g.distinct
    change PairGeometry.det g.a g.b g.A g.B≠0 at det
    exact det (by rw [eqDet,same];simp [FifthIncoming.sourceDet])
  have detDvd := (childPairDeterminant s hv hw distinct).2
  let leftRoot := scalarRoot f q2 hs hv
  have leftB := denominatorUnit hv
  have rightB := denominatorUnit hw
  have b0 : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr leftB).ne_zero
  let c₀ : ℤ := ((((leftRoot.j₀:ZMod q)/(v.2:ZMod q)^(n+1)).val):ℕ)
  let C := childConstantCoefficients n c₀
  let F := sampledForm Q r f (VectorCoefficientLaw.listed C)
  have castC : (c₀:ZMod q)=(leftRoot.j₀:ZMod q)/(v.2:ZMod q)^(n+1) := by
    simp only [c₀,Int.cast_natCast,ZMod.natCast_zmod_val]
  have same : (ScalarCoefficientPlane.target n v.1 v.2 C:ZMod q)=(leftRoot.j₀:ZMod q) := by
    rw [childConstantEvaluation]
    push_cast
    rw [castC,div_mul_cancel₀ _ (pow_ne_zero _ b0)]
  have rootEq : FieldIncidences.evaluation f v+FifthSourceIdealPair.multiplier Q r v*leftRoot.j₀=(q:ℤ)*leftRoot.x₀ := by
    simpa only [leftRoot,scalarRoot,FifthSourceIdealPair.makeRoot] using leftRoot.base
  have modEq := congrArg (fun z : ℤ => (z:ZMod q)) rootEq
  push_cast at modEq
  rw [ZMod.natCast_self,zero_mul] at modEq
  have leftDvd : (q:ℤ)∣FieldIncidences.evaluation F v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed C)) v:ZMod q)=0
    rw [FifthSourceIdealPair.listedObservation,Int.cast_add,Int.cast_mul,same]
    exact modEq
  have known : FieldIncidences.isRoot F q s.val := by
    rw [←pointSlope hv]
    exact (FieldIncidences.rootAtSlope F v leftB).mp (Int.ofNat_dvd_left.mp leftDvd)
  have rightDvd : (q:ℤ)∣FieldIncidences.evaluation F w := by
    apply Int.ofNat_dvd_left.mpr
    apply (FieldIncidences.rootAtSlope F w rightB).mpr
    rwa [pointSlope hw]
  let root : Root g n := ⟨(q:ℤ),FifthIncoming.sourceDet v w/(q:ℤ),
    Int.natCast_pos.mpr (Fact.out : q.Prime).pos,
    eqDet.trans (Int.mul_ediv_cancel' detDvd).symm,C⟩
  let z := FieldIncidences.evaluation F v
  let z' := FieldIncidences.evaluation F w
  have observeLeft : z=FieldIncidences.evaluation f v-FifthSourceUnit.step Q r v*CoefficientPhaseLattice.left g n root.base := by
    change FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed C)) v=_
    rw [FifthSourceIdealPair.listedObservation]
    unfold FifthSourceUnit.step CoefficientPhaseLattice.left
    rw [la,lb]
    change _=FieldIncidences.evaluation f v-(-FifthSourceIdealPair.multiplier Q r v)*ScalarCoefficientPlane.target n v.1 v.2 C
    ring
  have observeRight : z'=FieldIncidences.evaluation f w-FifthSourceUnit.step Q r w*CoefficientPhaseLattice.right g n root.base := by
    change FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed C)) w=_
    rw [FifthSourceIdealPair.listedObservation]
    unfold FifthSourceUnit.step CoefficientPhaseLattice.right
    rw [ra,rb]
    change _=FieldIncidences.evaluation f w-(-FifthSourceIdealPair.multiplier Q r w)*ScalarCoefficientPlane.target n w.1 w.2 C
    ring
  have bpos : 0<g.b := by
    rw [lb]
    exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt hv.below)
  have Bpos : 0<g.B := by
    rw [rb]
    exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt hw.below)
  refine ⟨root,⟨bpos,Bpos,_,_,_,_,stepPositive hv,stepPositive hw,z/root.q,z'/root.q,?_,?_⟩,
    rfl,rfl,rfl,rfl,rfl,known⟩
  · exact observeLeft.symm.trans (Int.mul_ediv_cancel' leftDvd).symm
  · exact observeRight.symm.trans (Int.mul_ediv_cancel' rightDvd).symm

open FifthChildPointCase (value testsAt)
open FifthSourceIdealPair (multiplier)

theorem cosetExact {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (s : ZMod q) (hs : admissible q Q r s) {v : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (g : Geometry) (root : Root g n) (a : Input g n root)
    (ga : g.a=(v.1:ℤ)) (gb : g.b=(v.2:ℤ)) (rq : root.q=(q:ℤ))
    (ev : a.F=FieldIncidences.evaluation f v) (hv' : a.h=FifthSourceUnit.step Q r v)
    (c : Fin (n+2)→ℤ) :
    BinaryCoefficientLaw.target g c∈allowed g n root ↔ c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s := by
  have eventEq : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s ↔
      ((q:ℤ)∣FieldIncidences.evaluation f v+multiplier Q r v*ScalarCoefficientPlane.target n v.1 v.2 c) := by
    change FieldIncidences.isRoot _ q s.val ↔ _
    rw [←FifthSourceIdealPair.listedObservation,Int.ofNat_dvd_left]
    exact (FieldIncidences.rootAtSlope _ v (denominatorUnit hv) |>.trans
      (by rw [pointSlope hv])).symm
  rw [eventEq]
  rw [FifthSourceIdealPair.pairAllowedResidue g n root c,rq]
  let j := ScalarCoefficientPlane.target n v.1 v.2 c
  let j₀ := ScalarCoefficientPlane.target n v.1 v.2 root.base
  let h := FifthSourceIdealPair.multiplier Q r v
  let F := FieldIncidences.evaluation f v
  have left (c' : Fin (n+2)→ℤ) : CoefficientPhaseLattice.left g n c' =
      ScalarCoefficientPlane.target n v.1 v.2 c' := by
    unfold CoefficientPhaseLattice.left
    rw [ga,gb]
  simp only [left]
  change ((q:ℤ)∣j-j₀) ↔ ((q:ℤ)∣F+h*j)
  have base : F+h*j₀=(q:ℤ)*a.x := by
    simpa only [ev,hv',rq,FifthSourceUnit.step,left,neg_mul,sub_neg_eq_add] using a.base₁
  have anchor : ((F+h*j₀:ℤ):ZMod q)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨a.x,base⟩
  have unit : (h:ZMod q)≠0 := multiplierModUnit q2 hs hv
  have transfer : ((F+h*j:ℤ):ZMod q)=(h:ZMod q)*((j-j₀:ℤ):ZMod q) := by
    push_cast at anchor ⊢
    calc
      _ = ((F:ZMod q)+(h:ZMod q)*(j₀:ZMod q))+(h:ZMod q)*((j:ZMod q)-(j₀:ZMod q)) := by ring
      _ = _ := by rw [anchor,zero_add]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,transfer]
  simp only [mul_eq_zero,unit,false_or]

theorem conditionalPlane {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (s : ZMod q) (hs : admissible q Q r s) {v w : ℕ×ℕ}
    (pv : PointData q y M V Q r s v) (g : Geometry) (root : Root g n) (a : Input g n root)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (rq : root.q=(q:ℤ)) (ev : a.F=FieldIncidences.evaluation f v) (ew : a.F'=FieldIncidences.evaluation f w)
    (hv : a.h=FifthSourceUnit.step Q r v) (hw : a.h'=FifthSourceUnit.step Q r w) (u t : ℕ→ℝ) :
    FibreWeights.conditioned (CoefficientLaw.raw g.σ) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun c => u (value q Q r f v c)*t (value q Q r f w c))=
    FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
      (allowed g n root) (CoefficientCellLaw.tests g n root a u t) := by
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let G := allowed g n root
  let T := BinaryCoefficientLaw.target (n:=n) g
  have same (c) : T c∈G ↔ c∈E := cosetExact f q2 s hs pv g root a av bv rq ev hv c
  have mask (j : (Fin (n+2)→ℤ)→ℝ) (k : (ℚ×ℚ)→ℝ) (h : ∀c,k (T c)=j c) (c) :
      E.indicator j c=G.indicator k (T c) := by
    by_cases hit : c∈E
    · rw [Set.indicator_of_mem hit,Set.indicator_of_mem ((same c).mpr hit),h]
    · rw [Set.indicator_of_notMem hit,Set.indicator_of_notMem (mt (same c).mp hit)]
  unfold FibreWeights.conditioned
  change (∑' c,CoefficientLaw.raw g.σ c*E.indicator _ c)/(∑' c,CoefficientLaw.raw g.σ c*E.indicator _ c)=
    (∑' c,CoefficientLaw.raw g.σ c*G.indicator _ (T c))/(∑' c,CoefficientLaw.raw g.σ c*G.indicator _ (T c))
  simp_rw [mask _ _ (testsAt f v w g root a av bv aw bw rq ev ew hv hw u t),mask _ (fun _ => 1) (fun _ => rfl)]

open FifthChildPairAtSearch (radius strip period center)
open FifthChildPointCase (angleRange roughUnit)
open FifthSourcePairCase (fixed)

set_option maxRecDepth 40000 in
theorem pairIdeal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀(n q y Q r : ℕ) [Fact q.Prime] (c e : ℕ→ℤ),n+2=mainDegree N →
    let M := ShortScorePhysicalWidth.fieldM N
    let V := childV N
    2<q → q≤childY N → V≤3*M/4 → Q∈fieldPrimes M → r∈offsets M →
    (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀ j,0≤e j ∧ e j≤1) →
    let f := fixed n Q r c e
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈childBox q y M V Q r s → w∈childBox q y M V Q r s → v≠w →
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let mean := FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (ShortScorePhysicalWidth.sigma N:ℝ)) id E
    let A := radius N q Q r v
    let B := radius N q Q r w
    let x := FifthChildRadial.ρ N ⌊A⌋₊
    let y' := FifthChildRadial.ρ N ⌊B⌋₊
    let o := ScalarPopulations.ordinary (cutoff N)
    let u := FifthChildSignedPair.residual N (FifthSourceUnit.step Q r v).natAbs A C
    let t := FifthChildSignedPair.residual N (FifthSourceUnit.step Q r w).natAbs B C
    |mean (fun c => o (value q Q r f v c)*o (value q Q r f w c))|≤(N.size:ℝ)^30760*x*y' ∧
    (1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      |mean (fun c => u (value q Q r f v c)*t (value q Q r f w c))|≤x*y'*exp (-(77*ShortDescent.rate N))) := by
  filter_upwards [FifthChildPositiveRows.childPhysicalPair rh grh,FifthChildSignedPair.separated rh grh C Cp,
    FifthSourcePairCase.actualScale,actualRanges,center] with N pos sep σdata ranges cent
  intro n q y Q r fact c e deg M V q2 qY VM hQ hr rough anchor digits bits f fan bin mon fd s hs v w hv hw ne E mean A B x y' o u t
  let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
  have vv : PointData q y M V Q r s v := by with_reducible exact @FifthChildAlgebra.pointData q y M V Q r s hQ hr v hv
  have ww : PointData q y M V Q r s w := by with_reducible exact @FifthChildAlgebra.pointData q y M V Q r s hQ hr w hw
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (vv.below.trans_le (denominatorLe vv.denominator)))
  have up : (V:ℝ)≤parentV N := Nat.cast_le.mpr ranges.widthHigh
  have sp := zero_lt_one.trans_le σdata.1
  have z6 := sqrt_pos.mpr (by norm_num : (0:ℝ)<6)
  have less := GaussianFibres.thetaErrorAntitone (div_pos sp (mul_pos z6 (pow_pos (Vp.trans_le up) 2)))
    (div_le_div_of_nonneg_left sp.le (mul_pos z6 (pow_pos Vp 2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Vp.le up 2) z6.le))
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry vv ww ne σdata.1 (less.trans_lt σdata.2)
  let left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext av bv
  let right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext aw bw
  obtain ⟨root,a,rq,ev,ew,h₁,h₂,_⟩ := commonRootInput f q2 s hs vv ww g left right
  have vx := roughUnit VM hQ s vv f rough fan (FifthSourceUnit.binaryParity f v vv.primitive (by omega) bin mon fd)
  have wx := roughUnit VM hQ s ww f rough fan (FifthSourceUnit.binaryParity f w ww.primitive (by omega) bin mon fd)
  have ux := FifthSourceUnit.dividedUnit a.base₁ (show IsCoprime a.F a.h by rw [ev,h₁];exact vx.neg_right)
  have uy := FifthSourceUnit.dividedUnit a.base₂ (show IsCoprime a.F' a.h' by rw [ew,h₂];exact wx.neg_right)
  let form := FifthSourceUnit.fixedField g root a f Q r v w left right ev ew h₁ h₂
  let z := PhysicalPairOmission.zeroTag g n root
  let ax := X g n root a z
  let ay := Y g n root a z
  have QR : root.q.natAbs=q := by rw [rq];rfl
  have lx : 8*(N.size:ℝ)^11*ax.width=A := by
    have k := (ShortScorePhysicalWidth.leftAxisRadius N n g root a z deg gs).1.symm
    simpa only [A,radius,QR,h₁,bv,av,Int.cast_natCast,Int.natAbs_natCast,ax] using k
  have ly : 8*(N.size:ℝ)^11*ay.width=B := by
    have k := (FifthSourcePositiveRows.rightAxisRadius N n g root a z deg gs).1.symm
    simpa only [B,radius,QR,h₂,bw,aw,Int.cast_natCast,Int.natAbs_natCast,ay] using k
  have lx' : 8*(N.size:ℝ)^11*(X g n root a (PhysicalPairOmission.zeroTag g n root)).width=A := lx
  have ly' : 8*(N.size:ℝ)^11*(Y g n root a (PhysicalPairOmission.zeroTag g n root)).width=B := ly
  have cenx : |ax.center|≤8*(N.size:ℝ)^11*ax.width/2 := by
    rw [lx];change |(a.F:ℝ)/root.q|≤_;rw [rq,ev,Int.cast_natCast]
    exact cent n q y Q r c e s v deg fact.out.pos hQ hr vv anchor digits bits
  have ceny : |ay.center|≤8*(N.size:ℝ)^11*ay.width/2 := by
    rw [ly];change |(a.F':ℝ)/root.q|≤_;rw [rq,ew,Int.cast_natCast]
    exact cent n q y Q r c e s w deg fact.out.pos hQ hr ww anchor digits bits
  obtain ⟨stripv,s₀,s₁⟩ := strip vv
  obtain ⟨stripw,t₀,t₁⟩ := strip ww
  have hstrip := stepBound vv
  have wstrip := stepBound ww
  rw [←h₁] at hstrip
  rw [←h₂] at wstrip
  have rootTop : root.q.natAbs≤childY N := QR ▸ qY
  have changeMean (l b : ℕ→ℝ) := conditionalPlane f q2 s hs vv g root a av bv aw bw rq ev ew h₁ h₂ l b
  rw [gs] at changeMean
  have gv : (g.a:ℝ)/g.b=(v.1:ℝ)/v.2 := by rw [av,bv];rfl
  have gw : (g.A:ℝ)/g.B=(w.1:ℝ)/w.2 := by rw [aw,bw];rfl
  have sv : (V:ℝ)/2≤(g.b:ℝ) := by simpa only [bv,Int.cast_natCast] using stripv
  have sw : (V:ℝ)/2≤(g.B:ℝ) := by simpa only [bw,Int.cast_natCast] using stripw
  constructor
  · have h := pos g n root a deg rootTop gV gs sv sw (gv ▸ s₀) (gv ▸ s₁.trans (by norm_num))
      (gw ▸ t₀) (gw ▸ t₁.trans (by norm_num)) hstrip wstrip ux uy (period vv ww ne g root av bv aw bw) cenx ceny
    change |mean _|≤_
    rw [show mean=FibreWeights.conditioned (CoefficientLaw.raw σ) id E from rfl,changeMean]
    simpa only [gs,FifthSourcePositiveRows.radiusFloor,lx',ly',x,y',o,FifthChildAlgebra.density,FifthChildRadial.ρ,PhysicalSmoothProjection.density] using h
  · intro gap
    have h := sep g n root a form deg rootTop gV gs ux uy sv sw hstrip wstrip (gv ▸ s₀) (gv ▸ s₁)
      (gw ▸ t₀) (gw ▸ t₁) (by simpa only [gv,gw] using gap) cenx ceny
    rw [show mean=FibreWeights.conditioned (CoefficientLaw.raw σ) id E from rfl,changeMean]
    simpa only [gs,FifthRadialDensity.outerWidth,h₁,h₂,lx',ly',x,y',u,t] using h
theorem pairActual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀(n q y Q r : ℕ) [Fact q.Prime] (c e : ℕ→ℤ),n+2=mainDegree N →
    let M := ShortScorePhysicalWidth.fieldM N
    let V := childV N
    2<q → q≤childY N → V≤3*M/4 → Q∈fieldPrimes M → r∈offsets M →
    (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀ j,0≤e j ∧ e j≤1) →
    let f := fixed n Q r c e
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈childBox q y M V Q r s → w∈childBox q y M V Q r s → v≠w →
    let mean := FifthChildRootLaw.conditionalMean N n Q r q f s
    let A := radius N q Q r v
    let B := radius N q Q r w
    let x := FifthChildRadial.ρ N ⌊A⌋₊
    let y' := FifthChildRadial.ρ N ⌊B⌋₊
    let o := ScalarPopulations.ordinary (cutoff N)
    let u := FifthChildSignedPair.residual N (FifthSourceUnit.step Q r v).natAbs A C
    let t := FifthChildSignedPair.residual N (FifthSourceUnit.step Q r w).natAbs B C
    |mean (fun c => o (value q Q r f v c)*o (value q Q r f w c))|≤2*(N.size:ℝ)^30760*x*y' ∧
    (1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      |mean (fun c => u (value q Q r f v c)*t (value q Q r f w c))|≤x*y'*exp (-(76*ShortDescent.rate N))) := by
  filter_upwards [pairIdeal rh grh C Cp,FifthChildSignedLaw.signed,FifthChildRootLaw.conditional,
    FifthChildSignedPair.anchorFloor rh,FifthOwnSeparated.coefficientPrices,FifthChildRationalPopulation.childExponent] with N ideal tape positive floors sizes ex
  intro n q y Q r fact c e deg M V q2 qY VM hQ hr rough anchor digits bits f fan bin mon fd s hs v w hv hw ne mean A B x y' o u t
  with_reducible
    have estimates := ideal n q y Q r c e deg q2 qY VM hQ hr rough anchor digits bits fan bin mon fd s hs v w hv hw ne
  have floor {i : ℕ×ℕ} (hi : i∈childBox q y M V Q r s) : exp (-(2048*H N))≤FifthChildRadial.ρ N ⌊radius N q Q r i⌋₊ := by
    have iv : PointData q y M V Q r s i := by with_reducible exact @FifthChildAlgebra.pointData q y M V Q r s hQ hr i hi
    obtain ⟨b,s0,s1⟩ := strip iv
    have upper : q≤2*V^2 := by
      have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (iv.below.trans_le (denominatorLe iv.denominator)))
      have qp : 0<(q:ℝ) := Nat.cast_pos.mpr fact.out.pos
      have l := log_le_log qp (Nat.cast_le.mpr qY)
      have square : (q:ℝ)≤(V:ℝ)^2 := (log_le_log_iff qp (pow_pos vp 2)).mp (by
        rw [log_pow];have wide := ex.2.2.1;change log (childY N:ℝ)/2≤log (V:ℝ) at wide
        norm_num only [Nat.cast_ofNat];linarith only [l,wide])
      have sq : q≤V^2 := by exact_mod_cast square
      omega
    exact floors q _ i.2 1 _ fact.out.pos (Int.natAbs_pos.mpr (stepPositive iv).ne') zero_lt_one
      qY b (denominatorLe iv.denominator) (by simpa only [mul_one] using upper) s0 (s1.trans (by norm_num)) (stepBound iv)
  with_reducible
    obtain ⟨noise,add⟩ := FifthChildTapePairs.transferPrice sizes.1 sizes.2.2.2.1 sizes.2.2.2.2.1 sizes.2.2.2.2.2 (@floor v hv) (@floor w hw)
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let raw := FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (ShortScorePhysicalWidth.sigma N:ℝ)) id E
  let p := fun c => o (value q Q r f v c)*o (value q Q r f w c)
  let b := fun c => u (value q Q r f v c)*t (value q Q r f w c)
  have oBounds (l) : 0≤o l ∧ o l≤1 := by
    change 0≤ScalarPopulations.ordinary (cutoff N) l ∧ ScalarPopulations.ordinary (cutoff N) l≤1
    unfold ScalarPopulations.ordinary
    split <;> norm_num
  have z := (positive n Q r q deg q2 qY f s hs).2 p (fun c =>
    ⟨mul_nonneg (oBounds _).1 (oBounds _).1,(mul_le_mul (oBounds _).2 (oBounds _).2 (oBounds _).1 zero_le_one).trans_eq (one_mul 1)⟩)
  have close (l) := FifthChildSignedPair.rangeUnit N (FifthSourceUnit.step Q r v).natAbs A C l
  have close' (l) := FifthChildSignedPair.rangeUnit N (FifthSourceUnit.step Q r w).natAbs B C l
  have near := tape n Q r q deg q2 qY f s hs b (fun c => by
    rw [show b c=u _*t _ from rfl,abs_mul];exact (mul_le_mul (close _) (close' _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have R := sizes.2.2.2.2.1
  have cf := exp_le_one_iff.mpr (by linarith only [R] : -(77*ShortDescent.rate N)≤0)
  have xz : 0≤x := by with_reducible exact (exp_pos _).le.trans (@floor v hv)
  have yz : 0≤y' := by with_reducible exact (exp_pos _).le.trans (@floor w hw)
  have mulz : 0≤x*y' := mul_nonneg xz yz
  have j1 : 1≤(N.size:ℝ) := by exact_mod_cast (show 1≤N.size by omega)
  have p1 := one_le_pow₀ (n := 30760) j1
  change |mean p-raw p|≤_ at z
  change |mean b-raw b|≤_ at near
  change |raw p|≤(N.size:ℝ)^30760*x*y' ∧ (_ → |raw b|≤x*y'*exp (-(77*ShortDescent.rate N))) at estimates
  constructor
  · have epay := (le_mul_of_one_le_left mulz p1)
    have ec : exp (-((N.size:ℝ)^9))≤x*y' := (by linarith only [(exp_pos (-((N.size:ℝ)^9))).le,noise] :
      exp (-((N.size:ℝ)^9))≤x*y'*exp (-(77*ShortDescent.rate N))).trans (mul_le_of_le_one_right mulz cf)
    have bound := abs_sub_le (mean p) (raw p) 0
    simp only [sub_zero] at bound
    change |mean p|≤_
    linarith only [bound,z,estimates.1,ec,epay,show (N.size:ℝ)^30760*(x*y')=(N.size:ℝ)^30760*x*y' by ring,
      show 2*(N.size:ℝ)^30760*x*y'=2*((N.size:ℝ)^30760*x*y') by ring]
  · intro gap
    have bound := abs_sub_le (mean b) (raw b) 0
    simp only [sub_zero] at bound
    change |mean b|≤_
    linarith only [bound,near,estimates.2 gap,add]

open FifthChildFieldCount (dividedValue pointProxy pointBad proxyCap)
open FifthChildProxy (exceptional)

theorem scalarChange {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (s : ZMod q) (hs : admissible q Q r s)
    {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) (σ : ℝ) (u : ℤ→ℝ) :
    let rt := scalarRoot f q2 hs hv
    FibreWeights.conditioned (CoefficientLaw.raw σ) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun c => u (dividedValue q Q r f v c))=
    FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2) rt.allowed
      (fun j => u (rt.divide j)) := by
  intro rt
  let t := ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ)
  have observed (c : Fin (n+2)→ℤ) : dividedValue q Q r f v c=rt.divide (t c) := by
    unfold dividedValue ScalarConditioned.Root.divide
    rw [FifthSourceIdealPair.listedObservation]
    rfl
  have event (c : Fin (n+2)→ℤ) : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s ↔ t c∈rt.allowed := by
    let F := sampledForm Q r f (VectorCoefficientLaw.listed c)
    change FieldIncidences.isRoot F q s.val ↔ (q:ℤ)∣rt.F+rt.h*t c
    rw [←pointSlope hv,←FieldIncidences.rootAtSlope F v (denominatorUnit hv)]
    change q∣(FieldIncidences.evaluation F v).natAbs ↔ _
    rw [←Int.ofNat_dvd_left]
    change ((q:ℤ)∣FieldIncidences.evaluation F v) ↔ _
    rw [FifthSourceIdealPair.listedObservation]
    rfl
  unfold FibreWeights.conditioned
  congr 1
  · apply tsum_congr
    intro c
    by_cases hit : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    · simp only [id_eq,Set.indicator_of_mem hit,Set.indicator_of_mem (show ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ) c ∈ rt.allowed from (event c).mp hit),observed,t]
    · simp only [id_eq,Set.indicator_of_notMem hit,Set.indicator_of_notMem (show ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ) c ∉ rt.allowed from mt (event c).mpr hit)]
  · apply tsum_congr
    intro c
    by_cases hit : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    · simp only [id_eq,Set.indicator_of_mem hit,Set.indicator_of_mem (show ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ) c ∈ rt.allowed from (event c).mp hit)]
    · simp only [id_eq,Set.indicator_of_notMem hit,Set.indicator_of_notMem (show ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ) c ∉ rt.allowed from mt (event c).mpr hit)]

theorem pointControl (rh : RiemannHypothesis) (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀(n q Q r y : ℕ) [Fact q.Prime], n+2=mainDegree N → 2<q → q≤childY N →
    let M := ShortScorePhysicalWidth.fieldM N
    Q∈fieldPrimes M → r∈offsets M →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),admissible q Q r s →
    ∀v∈childBox q y M (childV N) Q r s,
      |(FieldIncidences.evaluation f v:ℝ)/(q:ℝ)|≤FifthChildFieldCount.radius N q Q r v/2 →
      (∀c,0≤pointProxy N n q Q r C f v c ∧ pointProxy N n q Q r C f v c≤proxyCap N C*FifthChildFieldCount.density N q Q r v) ∧
      (∀c,¬pointBad N n q Q r f v c → |pointProxy N n q Q r C f v c-FifthChildFieldCount.density N q Q r v|≤FifthChildFieldCount.density N q Q r v/64) ∧
      FifthChildRootLaw.conditionalMean N n Q r q f s (fun c => if pointBad N n q Q r f v c then 1 else 0)≤
        exp (-(70*ShortDescent.rate N)) := by
  filter_upwards [FifthChildProxy.scalarIdeal C Cp,FifthChildProxy.point rh C Cp,FifthChildProxy.radialCut C Cp,
    FifthChildProxy.finiteScalarPrice C Cp,FifthChildRootLaw.conditional,FifthOwnSeparated.coefficientPrices,
    retainedEndpoint 0 le_rfl] with N ideal control cut cost law sizes endpoint
  intro n q Q r y prime degree q2 qY M hQ hr f s hs v hv center
  let V := childV N
  let h := (FifthSourceUnit.step Q r v).natAbs
  let t := (v.1:ℝ)/v.2
  let X := FifthChildFieldCount.radius N q Q r v
  let d := FifthChildFieldCount.density N q Q r v
  have data : PointData q y M V Q r s v := by
    with_reducible exact @pointData q y M V Q r s hQ hr v hv
  have qp := (Fact.out : q.Prime).pos
  have bp : 0<v.2 := (Nat.zero_le v.1).trans_lt data.below
  have bpR : 0<(v.2:ℝ) := Nat.cast_pos.mpr bp
  have bV := denominatorLe data.denominator
  have b2 : V≤2*v.2 := by
    have b := (denominatorData data.denominator).2.1
    exact (mul_comm v.2 2) ▸ (Nat.lt_mul_of_div_lt b (by decide)).le
  have strip : (childV N:ℝ)/2≤v.2 := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
    have b : (V:ℝ)≤2*v.2 := by exact_mod_cast b2
    change (V:ℝ)≤_; linarith only [b])
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive data).ne'
  have hV : h≤M*V := stepBound data
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) bpR.le
  have t1 : t≤1 := (div_le_one bpR).mpr (Nat.cast_le.mpr data.below.le)
  let rt := scalarRoot f q2 hs data
  have minDegree : n+2≤N.size := by omega
  have hEq : rt.h.natAbs=h := Int.natAbs_neg _ |>.symm
  have rq : rt.q=(q:ℤ) := rfl
  have ctr : |(rt.F:ℝ)/(rt.q:ℝ)|≤ShortScorePhysicalWidth.outer N q rt.h.natAbs v.2 t/2 := by
    rw [hEq,rq,Int.cast_natCast]
    exact center
  have X0 : 0≤X := by
    dsimp only [X,FifthChildFieldCount.radius,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have charges := control q h v.2 t qp qY hp strip bV t0 t1 hV
  have bad := ideal q n v.1 v.2 rt qp qY rq degree minDegree data.primitive data.below.le bp strip bV (hEq.symm ▸ hV) ctr
  rw [hEq] at bad
  let badTest := fun c : Fin (n+2)→ℤ => if pointBad N n q Q r f v c then (1:ℝ) else 0
  have testRange (c) : 0≤badTest c ∧ badTest c≤1 := by dsimp only [badTest]; split <;> norm_num
  have transfer := (law n Q r q degree q2 qY f s hs).2 badTest testRange
  change |FifthChildRootLaw.conditionalMean N n Q r q f s badTest-
    FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N)) id
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) (fun c => exceptional N h X (dividedValue q Q r f v c))|≤_ at transfer
  rw [scalarChange f q2 s hs data] at transfer
  have price := (le_abs_self _).trans bad
  change FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N))
    (ScalarCoefficientPlane.target n v.1 v.2) rt.allowed (fun j => exceptional N h X (rt.divide j))≤_ at price
  change |FifthChildRootLaw.conditionalMean N n Q r q f s badTest-
    FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N))
      (ScalarCoefficientPlane.target n v.1 v.2) rt.allowed (fun j => exceptional N h X (rt.divide j))|≤_ at transfer
  have qprice : FifthChildRootLaw.conditionalMean N n Q r q f s badTest≤exp (-(70*ShortDescent.rate N)) := by
    change _≤exp (-(70*ShortScoreDenominator.R N))
    linarith only [(abs_le.mp transfer).2,price,cost]
  refine ⟨?_,?_,qprice⟩
  · intro c
    have price := charges (dividedValue q Q r f v c).natAbs
    exact ⟨price.1,price.2.1⟩
  · intro c good
    let z := dividedValue q Q r f v c
    change ¬PhysicalScalarException.event h (ShortScoreDenominator.z N) (ShortScoreDenominator.U N 2048)
      (FifthChildProxy.threshold N X) X z at good
    unfold PhysicalScalarException.event at good
    push_neg at good
    have absZ : (z.natAbs:ℝ)=|(z:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    obtain ⟨score,below,above⟩ := good
    have p := (charges z.natAbs).2.2 score
      ((cut X X0).trans_lt (absZ ▸ below)) (absZ ▸ below) (absZ ▸ above)
    have positive : 0<d := by
      have lower : X/(2*(cutoff N:ℝ)^(0:ℝ))≤X := by rw [rpow_zero,mul_one];exact div_le_self X0 (by norm_num)
      have fit := endpoint q h v.2 t X qp hp qY strip bV t0 t1 hV lower le_rfl
      have small : 1≤(⌊X⌋₊:ℝ) := by exact_mod_cast ((by decide : 1≤13).trans fit.2.2.2.1)
      exact div_pos (SmoothRatios.positive small) (zero_lt_one.trans_le small)
    change |pointProxy N n q Q r C f v c/d-1|≤1/64 at p
    rw [show pointProxy N n q Q r C f v c/d-1=(pointProxy N n q Q r C f v c-d)/d by field_simp,
      abs_div,abs_of_pos positive] at p
    exact (div_le_iff₀ positive).mp p |>.trans_eq (by ring)

end FifthChildAnyModulus
