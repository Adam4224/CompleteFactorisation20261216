module

public import FifthSeparatedPair
public import FifthSourceUnit
public import FifthBaseCenter

@[expose] public section

/-! Astra 6.2. The separated fifth-source pair bound for the original
finite source points and the constructed fixed field. -/
noncomputable section
namespace FifthSourcePairCase
set_option maxRecDepth 4500
open Filter Real Finset Polynomial IntegerInputScales FifthWindowCase FifthIncoming
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open scoped Topology BigOperators Classical

def fixed (n Q r : ℕ) (c e : ℕ → ℤ) : FieldIncidences.Form (n+2) :=
  fun j => FifthBaseCenter.corrected Q r c e j

theorem evaluate (n Q r : ℕ) (c e : ℕ → ℤ) (v : ℕ×ℕ) :
    FieldIncidences.evaluation (fixed n Q r c e) v =
      FifthBaseCenter.homogeneous (FifthBaseCenter.corrected Q r c e) (n+2) (v.1:ℤ) v.2 := by
  simp only [FieldIncidences.evaluation,ProjectiveRoots.homogeneous,FifthBaseCenter.homogeneous,fixed]
  exact Fin.sum_univ_eq_sum_range (fun j => FifthBaseCenter.corrected Q r c e j*(v.1:ℤ)^j*(v.2:ℤ)^(n+2-j)) _

theorem pointSteps {q y M V P Q r : ℕ} (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) :
    FifthSourceUnit.step Q r v=2*|(Q:ℤ)*v.1-(r:ℤ)*v.2| ∧
    ((M:ℝ)*V)/16≤-((Q:ℝ)*v.1-(r:ℝ)*v.2) ∧ (FifthSourceUnit.step Q r v).natAbs≤M*V := by
  obtain ⟨_,eq,cap⟩ := FifthSourceIdealPair.heightData s hv
  let z := FifthSourceIdealPair.rationalHeight Q r v
  have eql : (Q:ℤ)*v.1+(z:ℤ)=(r:ℤ)*v.2 := by exact_mod_cast eq
  have er : (Q:ℝ)*v.1+(z:ℝ)=(r:ℝ)*v.2 := by exact_mod_cast eq
  have eql' : (Q:ℤ)*v.1-(r:ℤ)*v.2=-(z:ℤ) := by linarith only [eql]
  have sh := FifthSourceUnit.stepHeight s hv
  change FifthSourceUnit.step Q r v=2*(z:ℤ) at sh
  have floor : M*V≤16*z := by
    obtain ⟨_,hn,_,_⟩ := mem_filter.mp hv
    obtain ⟨p,ph,hm⟩ := mem_biUnion.mp hn
    obtain ⟨k,hk,eq₀⟩ := mem_image.mp hm
    have h : p*k=z := eq₀.trans (by simp [PhysicalRationalHistogram.numerator,FifthSourceIdealPair.rationalHeight,z])
    exact h ▸ (tagData (sourcePrimeData ph).1.pos hk).2.1
  have lo : (M:ℝ)*V≤16*(z:ℝ) := by exact_mod_cast floor
  constructor
  · rw [eql',abs_neg,abs_of_nonneg (Int.natCast_nonneg z)]
    exact sh
  constructor
  · linarith only [er,lo]
  · rw [sh,Int.natAbs_mul]
    simpa using (show 2*z≤M*V by omega)

def pairValue (N n : ℕ) (C : ℝ) (g : Geometry) (root : Root g n) (a : Input g n root) : Prop :=
  let j := PhysicalPairOmission.zeroTag g n root
  let X₀ := FifthRadialDensity.outerWidth N (X g n root a j).width
  let Y₀ := FifthRadialDensity.outerWidth N (Y g n root a j).width
  let f := tests g n root a (FifthRetainedPair.residual N a.h.natAbs X₀ C)
    (FifthRetainedPair.residual N a.h'.natAbs Y₀ C)
  |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g) (allowed g n root) f|
    ≤ FifthRadialDensity.ρ N ⌊X₀⌋₊*FifthRadialDensity.ρ N ⌊Y₀⌋₊*exp (-(77*ShortDescent.rate N))

theorem actualScale : ∀ᶠ N : ℕ in atTop,
    (1:ℝ)≤ShortScorePhysicalWidth.sigma N ∧
    GaussianFibres.thetaError ((ShortScorePhysicalWidth.sigma N:ℝ)/(sqrt 6*(parentV N:ℝ)^2))<1 := by
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 2] with N large
  have v1 : (1:ℝ)≤parentV N := by
    exact_mod_cast (show 1≤parentV N by unfold parentV;exact Nat.one_le_pow _ _ (by decide))
  have n2 : (2:ℝ)≤N.size := by exact_mod_cast large
  have n10 : (3:ℝ)≤(N.size:ℝ)^10 :=
    (by norm_num : (3:ℝ)≤2^10).trans (pow_le_pow_left₀ (by norm_num) n2 10)
  have sq6 : 0<sqrt (6:ℝ) := sqrt_pos.mpr (by norm_num)
  have s3 : sqrt (6:ℝ)≤3 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤6),sq6]
  have σ1 : (1:ℝ)≤ShortScorePhysicalWidth.sigma N := by
    rw [ShortScorePhysicalWidth.sigma,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := _) v1) (by linarith only [n10])
  have ratio : (ShortScorePhysicalWidth.sigma N:ℝ)/(sqrt 6*(parentV N:ℝ)^2)=(N.size:ℝ)^10/sqrt 6 := by
    rw [ShortScorePhysicalWidth.sigma,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    field_simp [sq6.ne',(zero_lt_one.trans_le v1).ne']
  have small : GaussianFibres.thetaError 1≤2/3 := by
    have b : exp (-Real.pi)≤1/4 := by
      rw [exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp Real.pi,Real.pi_gt_three])
    unfold GaussianFibres.thetaError
    simp only [one_pow,mul_one]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith only [b])).mpr
    linarith only [b]
  refine ⟨σ1,?_⟩
  rw [ratio]
  have an := GaussianFibres.thetaErrorAntitone zero_lt_one ((one_le_div sq6).mpr (s3.trans n10))
  exact (an.trans small).trans_lt (by norm_num)


set_option maxHeartbeats 1800000 in
private theorem sourceWithAnchor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q P Q r y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
      Q∈fieldPrimes M → r∈offsets M →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      ∀ (s : ZMod q), ∀ certificate : ∀ g : Geometry, Root g n → Prop,
      ∀ v w : ℕ×ℕ, v∈sourcePoints q y M V P Q r s → w∈sourcePoints q y M V P Q r s →
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      (∀ g : Geometry, (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) → (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) →
        ∃ (root : Root g n) (a : Input g n root),
          root.q=(q:ℤ) ∧ a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
          a.h=FifthSourceUnit.step Q r v ∧ a.h'=FifthSourceUnit.step Q r w ∧ certificate g root) →
      v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      ∃ (g : Geometry) (root : Root g n) (a : Input g n root),
        (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
        g.σ=σ ∧ g.width=V ∧ root.q=(q:ℤ) ∧
        a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
        a.h=FifthSourceUnit.step Q r v ∧ a.h'=FifthSourceUnit.step Q r w ∧
        certificate g root ∧
        pairValue N n C g root a := by
  filter_upwards [FifthSeparatedPair.separated rh grh C Cp,FifthBaseCenter.fittedCenters,actualScale] with N separated centers actual
  intro n q P Q r y c e degree M V σ hQ hr anchor digits bits f s certificate v w hv hw
    xUnit yUnit makeAnchor distinct gap
  obtain ⟨σ1,flat⟩ := actual
  have geom : ∃ g : Geometry,
      g.a=(v.1:ℤ) ∧ g.b=(v.2:ℤ) ∧ g.A=(w.1:ℤ) ∧ g.B=(w.2:ℤ) ∧ g.σ=σ ∧ g.width=V := by
    with_reducible exact @FifthSourceIdealPair.actualPairGeometry q y M V P Q r hQ hr s v w hv hw distinct σ σ1 flat
  obtain ⟨g,ga,gb,gA,gB,gσ,gV⟩ := geom
  have left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext ga gb
  have right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext gA gB
  obtain ⟨root,a,rq,eval₁,eval₂,step₁,step₂,cert⟩ := makeAnchor g left right
  have fx : IsCoprime a.F a.h := by rwa [eval₁,step₁]
  have fy : IsCoprime a.F' a.h' := by rwa [eval₂,step₂]
  have unit₁ := FifthSourceUnit.dividedUnit a.base₁ fx
  have unit₂ := FifthSourceUnit.dividedUnit a.base₂ fy
  let form := FifthSourceUnit.fixedField g root a f Q r v w left right eval₁ eval₂ step₁ step₂
  with_reducible
    obtain ⟨_,vb,_,vs,vd,_⟩ := sourcePointGeometry s hQ hr hv
    obtain ⟨_,wb,_,ws,wd,_⟩ := sourcePointGeometry s hQ hr hw
    obtain ⟨stepv,strv,capv⟩ := pointSteps s hv
    obtain ⟨stepw,strw,capw⟩ := pointSteps s hw
  have Qlo : 3*M<4*Q := by have lo := (fieldPrimeData hQ).2.1; omega
  have al : 0≤g.a := by rw [ga]; exact Int.natCast_nonneg _
  have a2 : g.a≤g.b := by rw [ga,gb]; exact_mod_cast vb.le
  have Al : 0≤g.A := by rw [gA]; exact Int.natCast_nonneg _
  have A2 : g.A≤g.B := by rw [gA,gB]; exact_mod_cast wb.le
  have hv₁ : a.h=2*|(Q:ℤ)*g.a-(r:ℤ)*g.b| := by rw [ga,gb,step₁,stepv]
  have hw₁ : a.h'=2*|(Q:ℤ)*g.A-(r:ℤ)*g.B| := by rw [gA,gB,step₂,stepw]
  have hl₁ : ((M:ℝ)*V)/16≤-((Q:ℝ)*g.a-(r:ℝ)*g.b) := by
    simpa only [ga,gb,Int.cast_natCast] using strv
  have hl₂ : ((M:ℝ)*V)/16≤-((Q:ℝ)*g.A-(r:ℝ)*g.B) := by
    simpa only [gA,gB,Int.cast_natCast] using strw
  have F₁ : a.F=FifthBaseCenter.homogeneous (FifthBaseCenter.corrected Q r c e) (mainDegree N) g.a g.b := by
    rw [ga,gb,eval₁,←degree]; exact evaluate n Q r c e v
  have F₂ : a.F'=FifthBaseCenter.homogeneous (FifthBaseCenter.corrected Q r c e) (mainDegree N) g.A g.B := by
    rw [gA,gB,eval₂,←degree]; exact evaluate n Q r c e w
  obtain ⟨center₁,center₂⟩ := centers Q r c e (fieldPrimeData hQ).1.pos Qlo (fieldPrimeData hQ).2.2
    (offsetLt hQ hr).le anchor digits bits g n root a (PhysicalPairOmission.zeroTag g n root)
    degree gV gσ al a2 Al A2 hv₁ hw₁ hl₁ hl₂ F₁ F₂
  have b₁ : (V:ℝ)/2≤(g.b:ℝ) := by
    have b := (denominatorData vd).2.1
    have lc : V≤2*v.2 := by omega
    rw [gb,Int.cast_natCast]
    have lr : (V:ℝ)≤2*(v.2:ℝ) := by exact_mod_cast lc
    linarith only [lr]
  have b₂ : (V:ℝ)/2≤(g.B:ℝ) := by
    have b := (denominatorData wd).2.1
    have lc : V≤2*w.2 := by omega
    rw [gB,Int.cast_natCast]
    have lr : (V:ℝ)≤2*(w.2:ℝ) := by exact_mod_cast lc
    linarith only [lr]
  have slopes (j : ℕ×ℕ) (jp : j.1<j.2) (js : 12*j.1≤11*j.2) :
      0≤(j.1:ℝ)/j.2 ∧ (j.1:ℝ)/j.2≤11/12 := by
    have pos : 0<(j.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt jp)
    refine ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_le_iff₀ pos).mpr ?_⟩
    have h : 12*(j.1:ℝ)≤11*(j.2:ℝ) := by exact_mod_cast js
    linarith only [h]
  obtain ⟨s0,s1⟩ := slopes v vb vs
  obtain ⟨t0,t1⟩ := slopes w wb ws
  have pair := separated g n root a form degree gV gσ unit₁ unit₂ b₁ b₂
    (step₁ ▸ capv) (step₂ ▸ capw)
    (by simpa only [ga,gb,Int.cast_natCast] using s0) (by simpa only [ga,gb,Int.cast_natCast] using s1)
    (by simpa only [gA,gB,Int.cast_natCast] using t0) (by simpa only [gA,gB,Int.cast_natCast] using t1)
    (by simpa only [ga,gb,gA,gB,Int.cast_natCast] using gap) center₁ center₂
  exact ⟨g,root,a,left,right,gσ,gV,rq,eval₁,eval₂,step₁,step₂,cert,pair⟩

set_option maxHeartbeats 1800000 in
/-- The input threshold is chosen before the source, prime, root and pair.
The constructed witness uses their actual Gaussian law and lattice anchor. -/
theorem sourceSeparated (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q P Q r A B y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N → A.Prime → B.Prime → N=A*B →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
      M*V<8*A → M*V<8*B → V≤3*M/4 →
      q.Prime → 2<q → q≤V/2 →
      Q∈fieldPrimes M → r∈offsets M →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N →
      Irreducible (baseForm 2 f) →
      (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 →
      ∀ (s : ZMod q), admissible q Q r s →
      ∀ v w : ℕ×ℕ, v∈sourcePoints q y M V P Q r s → w∈sourcePoints q y M V P Q r s →
      v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      ∃ (g : Geometry) (root : Root g n) (a : Input g n root),
        (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
        g.σ=σ ∧ g.width=V ∧ root.q=(q:ℤ) ∧
        a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
        a.h=FifthSourceUnit.step Q r v ∧ a.h'=FifthSourceUnit.step Q r w ∧
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val ∧
        pairValue N n C g root a := by
  filter_upwards [sourceWithAnchor rh grh C Cp] with N h
  intro n q P Q r A B y c e degree ap bp shape M V _σ coverA coverB Vc qp q2 qv hQ hr
    anchor digits bits f fAnchor binary monic fDegree s hs v w hv hw distinct gap
  letI : Fact q.Prime := ⟨qp⟩
  have fac : FieldIncidences.evaluation f (r,Q)=(A*B:ℕ) :=
    fAnchor.trans (congrArg (fun m : ℕ => (m:ℤ)) shape)
  have units (z : ℕ×ℕ) (hz : z∈sourcePoints q y M V P Q r s) :
      IsCoprime (FieldIncidences.evaluation f z) (FifthSourceUnit.step Q r z) := by
    with_reducible
      obtain ⟨_,_,prim,_,_,_⟩ := @sourcePointGeometry q y M V P Q r s hQ hr z hz
      have parity := FifthSourceUnit.binaryParity f z prim (by omega) binary monic fDegree
      simpa only [FifthSourceUnit.step] using
        (@FifthSourceIdealPair.sourceBaseUnit (n+2) q y M V P Q r A B ap bp coverA coverB Vc hQ hr s z hz f fac parity).neg_right
  with_reducible
    exact h n q P Q r y c e degree hQ hr anchor digits bits s (fun _ root =>
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val)
      v w hv hw (units v hv) (units w hw) (fun g left right => @FifthSourceUnit.commonRootInput n q y M V P Q r _ f
        q2 qv hQ hr s hs v w hv hw g left right)
      distinct gap

/-- At the own source the zero vector is a lattice anchor. The modulus is
one, so the signed determinant is the original determinant. -/
def ownRoot (g : Geometry) (n : ℕ) : Root g n :=
  ⟨1,PairGeometry.det g.a g.b g.A g.B,by decide,(one_mul _).symm,0⟩

theorem targetAllowed (g : Geometry) (n : ℕ) (root : Root g n) (rq : root.q=1)
    (c : Fin (n+2)→ℤ) : BinaryCoefficientLaw.target g c∈allowed g n root := by
  refine ⟨left g n c-left g n root.base,?_⟩
  rw [physicalTarget,Prod.fst,leftAt,rq,one_mul,add_sub_cancel]

private theorem ownObservation (g : Geometry) (n : ℕ) (root : Root g n) (rq : root.q=1)
    (c : Fin (n+2)→ℤ) (a : Input g n root) (f f' : ℕ→ℝ) :
    tests g n root a f f' (BinaryCoefficientLaw.target g c) =
      f (a.F-a.h*left g n c).natAbs*f' (a.F'-a.h'*right g n c).natAbs := by
  rw [physicalTarget]
  unfold tests CoefficientCellLaw.observed
  have hb := pow_ne_zero (n+1) (Int.cast_ne_zero.mpr g.hb : (g.b:ℚ)≠0)
  have hB := pow_ne_zero (n+1) (Int.cast_ne_zero.mpr g.hB : (g.B:ℚ)≠0)
  simp only [rq,Int.ediv_one]
  rw [mul_comm ((g.b:ℚ)^(n+1)),div_mul_cancel₀ _ hb,Int.floor_intCast,
    mul_comm ((g.B:ℚ)^(n+1)),div_mul_cancel₀ _ hB,Int.floor_intCast]

/-- The exact own-source set with a prescribed rational prime. The
numerator tag is independent of the field coefficient vector. -/
def ownPoints (y M V p Q r : ℕ) : Finset (ℕ×ℕ) :=
  RationalPointInverse.raw 1 Q r 1 V (0:ZMod 1) (taggedNumerators 1 y M V p) (childDenominators V)

theorem ownMem {y M V P p Q r : ℕ} (hp : p∈sourcePrimes P) {v : ℕ×ℕ}
    (hv : v∈ownPoints y M V p Q r) : v∈sourcePoints 1 y M V P Q r 0 := by
  obtain ⟨hb,tag,gcd,slope⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hb,mem_biUnion.mpr ⟨p,hp,tag⟩,gcd,slope⟩

private theorem ownHeightSupport {y M V p Q r : ℕ} (pp : p.Prime) {v : ℕ×ℕ}
    (hv : v∈ownPoints y M V p Q r) {l : ℕ} (lp : l.Prime)
    (dvd : l∣FifthSourceIdealPair.rationalHeight Q r v) : l≤max p y := by
  obtain ⟨_,hn,_,_⟩ := mem_filter.mp hv
  obtain ⟨k,hk,e⟩ := mem_image.mp hn
  have g : p*k=FifthSourceIdealPair.rationalHeight Q r v := e.trans
    (by simp [PhysicalRationalHistogram.numerator,FifthSourceIdealPair.rationalHeight])
  rcases lp.dvd_mul.mp (g.symm ▸ dvd) with d|d
  · exact (Nat.le_of_dvd pp.pos d).trans (le_max_left _ _)
  · have tiny : l<y+1 := Nat.mem_smoothNumbers'.mp (tagData pp.pos hk).2.2.2.1 l lp d
    exact (Nat.lt_succ_iff.mp tiny).trans (le_max_right _ _)

/-- The own-source period is coprime to the base evaluation on any
rough input. The numerator support replaces a lower bound on the sizes
of the individual prime divisors of the input. -/
theorem ownBaseUnit {n y M V P p Q r N S : ℕ} (f : FieldIncidences.Form (n+2))
    (hp : p∈sourcePrimes P) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (pS : p≤S) (yS : y≤S) (SQ : S<Q) (rough : ∀ l : ℕ, l.Prime → l≤S → ¬l∣N)
    (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (binary : Irreducible (baseForm 2 f)) (monic : (baseForm 2 f).Monic) (degree : (baseForm 2 f).natDegree=n+2)
    {v : ℕ×ℕ} (hv : v∈ownPoints y M V p Q r) :
    IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) := by
  let g := FifthSourceIdealPair.rationalHeight Q r v
  let F := FieldIncidences.evaluation f v
  have pool := ownMem hp hv
  obtain ⟨_,geq,_⟩ := FifthSourceIdealPair.heightData 0 pool
  obtain ⟨_,_,vc,_,vd,_⟩ := sourcePointGeometry 0 hQ hr pool
  have support (l : ℕ) (lp : l.Prime) (lg : l∣g) : l≤S :=
    (ownHeightSupport (sourcePrimeData hp).1 hv lp lg).trans (max_le pS yS)
  have nc : N.Coprime g := by
    by_contra h
    obtain ⟨l,lp,lN,lg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact rough l lp (support l lp lg) lN
  have bv : v.2.Coprime g := by
    apply (denominatorData vd).1.coprime_iff_not_dvd.mpr
    intro bg
    have bmul : v.2∣Q*v.1 := (Nat.dvd_add_iff_left bg).mpr (geq ▸ dvd_mul_left _ _)
    have bQ : v.2∣Q := vc.symm.dvd_of_dvd_mul_right bmul
    rcases (Nat.dvd_prime (fieldPrimeData hQ).1).mp bQ with one|same
    · exact (denominatorData vd).1.ne_one one
    · exact (not_le_of_gt SQ) (same ▸ support _ (denominatorData vd).1 bg)
  have reg : (Q:ZMod g)*(v.1:ZMod g)=(r:ZMod g)*v.2 := by
    have h := congrArg (fun a : ℕ => (a:ZMod g)) geq
    push_cast at h
    simpa only [ZMod.natCast_self,add_zero] using h
  have lifted : (Q:ZMod g)^(n+2)*(F:ZMod g)=(v.2:ZMod g)^(n+2)*(FieldIncidences.evaluation f (r,Q):ZMod g) := by
    dsimp only [F]
    rw [FifthSourceIdealPair.castEvaluation,FifthSourceIdealPair.castEvaluation,
      ←FifthSourceIdealPair.homogeneousScale,←FifthSourceIdealPair.homogeneousScale,reg]
    dsimp only [Prod.fst,Prod.snd]
    rw [mul_comm (Q:ZMod g) v.2,mul_comm (r:ZMod g) v.2]
  have dc : ((g:ℤ)∣(Q:ℤ)^(n+2)*F-(v.2:ℤ)^(n+2)*(N:ℤ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [lifted,anchor]
    push_cast
    ring
  obtain ⟨k,hk⟩ := dc
  obtain ⟨u,w,eq⟩ := (bv.isCoprime.pow_left (m:=n+2)).mul_left nc.isCoprime
  have unit : IsCoprime F (g:ℤ) := by
    refine ⟨u*(Q:ℤ)^(n+2),w-u*k,?_⟩
    linear_combination eq+u*hk
  have parity := FifthSourceUnit.binaryParity f v vc (by omega) binary monic degree
  rw [FifthSourceUnit.stepHeight 0 pool]
  exact parity.mul_right unit

/-- The actual radial reference for an undivided field evaluation. -/
def ownRadius (N n Q r : ℕ) (v : ℕ×ℕ) : ℝ :=
  FifthRadialDensity.outerWidth N ((FifthSourceUnit.step Q r v:ℝ)*
    (ShortScorePhysicalWidth.sigma N:ℝ)*(v.2:ℝ)^(n+1)*
      ‖EvaluationPlane.row (n+2) ((v.1:ℝ)/v.2)‖)

theorem ownDensityFloor (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (n P p Q r y : ℕ), n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      ∀ v, v∈ownPoints y M V p Q r →
        exp (-(2048*H N))≤FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊ := by
  filter_upwards [FifthSeparatedPair.anchorFloor rh] with N floor
  intro n P p Q r y degree M V hQ hr hp v hv
  with_reducible
    have hpool := @ownMem y M V P p Q r hp v hv
    obtain ⟨_,vb,_,_,vd,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr v hpool
    obtain ⟨_,_,hcap⟩ := @pointSteps 1 y M V P Q r 0 v hpool
    have step := @FifthSourceUnit.stepPositive 1 y M V P Q r 0 v hpool
  let h := (FifthSourceUnit.step Q r v).natAbs
  let t := (v.1:ℝ)/v.2
  have b2 : V≤2*v.2 := by have b := (denominatorData vd).2.1; omega
  have b2r : (V:ℝ)≤2*(v.2:ℝ) := by exact_mod_cast b2
  have bLo : (V:ℝ)/2≤v.2 := by linarith only [b2r]
  have bV := denominatorLe vd
  have V1 : 1≤V := Nat.one_le_pow _ _ (by decide)
  have y1 : 1≤childY N := Nat.one_le_pow _ _ (by decide)
  have det : 1*1≤2*childY N*V^2 := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 2 y1) (Nat.one_le_pow 2 V V1)
    omega
  have vz : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt vb)
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) vz.le
  have t1 : t≤1 := (div_le_one vz).mpr (by exact_mod_cast vb.le)
  have width : ShortScorePhysicalWidth.outer N 1 h v.2 t=ownRadius N n Q r v := by
    unfold ShortScorePhysicalWidth.outer ownRadius
    rw [←degree]
    simp only [h,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr step : 0<(FifthSourceUnit.step Q r v:ℝ)),
      Nat.cast_one,div_one,show n+2-1=n+1 by omega,t,FifthRadialDensity.outerWidth]
    ring
  rw [←width]
  with_reducible
    exact floor 1 h v.2 1 t (by decide) (Int.natAbs_pos.mpr step.ne') (by decide)
      bLo bV det t0 t1 hcap

private theorem ownWidth (N n Q r : ℕ) (v : ℕ×ℕ) (g : Geometry) (root : Root g n)
    (a : Input g n root) (rq : root.q=1) (gσ : g.σ=(ShortScorePhysicalWidth.sigma N:ℝ))
    (left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ))) (h : a.h=FifthSourceUnit.step Q r v)
    (j : Fin root.k.natAbs) :
    FifthRadialDensity.outerWidth N (X g n root a j).width=ownRadius N n Q r v := by
  have la : g.a=(v.1:ℤ) := congrArg Prod.fst left
  have lb : g.b=(v.2:ℤ) := congrArg Prod.snd left
  unfold ownRadius PhysicalCoefficientGrid.X axis width
  simp only [h,rq,Int.cast_one,div_one,gσ,la,lb,Int.cast_natCast]
  congr 1
  ring

private theorem ownWidth' (N n Q r : ℕ) (w : ℕ×ℕ) (g : Geometry) (root : Root g n)
    (a : Input g n root) (rq : root.q=1) (gσ : g.σ=(ShortScorePhysicalWidth.sigma N:ℝ))
    (right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ))) (h : a.h'=FifthSourceUnit.step Q r w)
    (j : Fin root.k.natAbs) :
    FifthRadialDensity.outerWidth N (Y g n root a j).width=ownRadius N n Q r w := by
  have ra : g.A=(w.1:ℤ) := congrArg Prod.fst right
  have rb : g.B=(w.2:ℤ) := congrArg Prod.snd right
  unfold ownRadius Y axis width
  simp only [h,rq,Int.cast_one,div_one,gσ,ra,rb,Int.cast_natCast]
  congr 1
  ring

/-- Each observation uses the actual sampled field at the original point. -/
def ownResidual (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (cs : List (Option ℤ)) : ℝ :=
  FifthRetainedPair.residual N (FifthSourceUnit.step Q r v).natAbs (ownRadius N n Q r v) C
    (FieldIncidences.evaluation (sampledForm Q r f cs) v).natAbs

set_option maxHeartbeats 1800000 in
/-- The unconditioned Gaussian estimate, uniformly over every prescribed
rational label and distinct separated pair of its original source points. -/
theorem ownSeparatedFromUnits (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (n P p Q r y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      ∀ v w : ℕ×ℕ, v∈ownPoints y M V p Q r → w∈ownPoints y M V p Q r →
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      |FibreWeights.mean (CoefficientLaw.raw (k:=n+2) (ShortScorePhysicalWidth.sigma N:ℝ))
        (fun a => ownResidual N n Q r C f v (VectorCoefficientLaw.listed a)*
          ownResidual N n Q r C f w (VectorCoefficientLaw.listed a))| ≤
      FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊*FifthRadialDensity.ρ N ⌊ownRadius N n Q r w⌋₊*
        exp (-(77*ShortDescent.rate N)) := by
  filter_upwards [sourceWithAnchor rh grh C Cp] with N h
  intro n P p Q r y c e degree M V hQ hr hp anchor digits bits f v w hv hw xUnit yUnit distinct gap
  have hv' : v∈sourcePoints 1 y M V P Q r 0 := by with_reducible exact @ownMem y M V P p Q r hp v hv
  have hw' : w∈sourcePoints 1 y M V P Q r 0 := by with_reducible exact @ownMem y M V P p Q r hp w hw
  with_reducible
    obtain ⟨_,vb,_,_,_,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr v hv'
    obtain ⟨_,wb,_,_,_,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr w hw'
  have vp : 0<FifthSourceUnit.step Q r v := by
    with_reducible exact @FifthSourceUnit.stepPositive 1 y M V P Q r 0 v hv'
  have wp : 0<FifthSourceUnit.step Q r w := by
    with_reducible exact @FifthSourceUnit.stepPositive 1 y M V P Q r 0 w hw'
  have makeAnchor (g : Geometry) (left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)))
      (right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ))) :
      ∃ (root : Root g n) (a : Input g n root), root.q=(1:ℤ) ∧
        a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
        a.h=FifthSourceUnit.step Q r v ∧ a.h'=FifthSourceUnit.step Q r w ∧ root=ownRoot g n := by
    have bp : 0<g.b := by
      have lb : g.b=(v.2:ℤ) := congrArg Prod.snd left
      rw [lb]; exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt vb)
    have Bp : 0<g.B := by
      have rb : g.B=(w.2:ℤ) := congrArg Prod.snd right
      rw [rb]; exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt wb)
    let root := ownRoot g n
    let x := FieldIncidences.evaluation f v
    let x' := FieldIncidences.evaluation f w
    let a : Input g n root := ⟨bp,Bp,x,x',FifthSourceUnit.step Q r v,FifthSourceUnit.step Q r w,
      vp,wp,x,x',by
        simp [root,ownRoot,CoefficientPhaseLattice.left,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous],by
        simp [root,ownRoot,CoefficientPhaseLattice.right,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous]⟩
    exact ⟨root,a,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have body := by
    with_reducible
      exact h n 1 P Q r y c e degree hQ hr anchor digits bits 0 (fun g root => root=ownRoot g n) v w hv' hw' xUnit yUnit
        (by simpa only [Nat.cast_one] using makeAnchor) distinct gap
  obtain ⟨g,root,a,left,right,gσ,_,rq,ev,ev',hs,hs',_,bound⟩ := body
  rw [Nat.cast_one] at rq
  dsimp only [pairValue] at bound
  rw [ownWidth N n Q r v g root a rq gσ left hs,ownWidth' N n Q r w g root a rq gσ right hs'] at bound
  unfold FibreWeights.conditioned at bound
  simp only [Set.indicator_of_mem (targetAllowed g n root rq _),mul_one] at bound
  have la : g.a=(v.1:ℤ) := congrArg Prod.fst left
  have lb : g.b=(v.2:ℤ) := congrArg Prod.snd left
  have ra : g.A=(w.1:ℤ) := congrArg Prod.fst right
  have rb : g.B=(w.2:ℤ) := congrArg Prod.snd right
  have obs (cs : Fin (n+2)→ℤ) :
      tests g n root a (FifthRetainedPair.residual N a.h.natAbs (ownRadius N n Q r v) C)
        (FifthRetainedPair.residual N a.h'.natAbs (ownRadius N n Q r w) C) (BinaryCoefficientLaw.target g cs) =
      ownResidual N n Q r C f v (VectorCoefficientLaw.listed cs)*
        ownResidual N n Q r C f w (VectorCoefficientLaw.listed cs) := by
    rw [ownObservation g n root rq,ownResidual,ownResidual,ev,ev',hs,hs']
    simp only [FifthSourceIdealPair.listedObservation,CoefficientPhaseLattice.left,CoefficientPhaseLattice.right,
      la,lb,ra,rb,f,FifthSourceUnit.step,neg_mul,sub_neg_eq_add]
  simp only [obs] at bound
  unfold FibreWeights.mean
  rw [←gσ]
  exact bound

set_option maxHeartbeats 1800000 in
/-- The unconditioned Gaussian estimate, uniformly over every prescribed
rational label and distinct separated pair of its original source points. -/
theorem ownSeparatedWithBase (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (n P p Q r A B y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N → A.Prime → B.Prime → N=A*B →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      M*V<8*A → M*V<8*B → V≤3*M/4 →
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N →
      Irreducible (baseForm 2 f) → (baseForm 2 f).Monic → (baseForm 2 f).natDegree=n+2 →
      ∀ v w : ℕ×ℕ, v∈ownPoints y M V p Q r → w∈ownPoints y M V p Q r →
      v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      |FibreWeights.mean (CoefficientLaw.raw (k:=n+2) (ShortScorePhysicalWidth.sigma N:ℝ))
        (fun a => ownResidual N n Q r C f v (VectorCoefficientLaw.listed a)*
          ownResidual N n Q r C f w (VectorCoefficientLaw.listed a))| ≤
      FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊*FifthRadialDensity.ρ N ⌊ownRadius N n Q r w⌋₊*
        exp (-(77*ShortDescent.rate N)) := by
  filter_upwards [ownSeparatedFromUnits rh grh C Cp] with N h
  intro n P p Q r A B y c e degree ap bp shape M V coverA coverB Vc hQ hr hp
    anchor digits bits f fAnchor binary monic fDegree v w hv hw distinct gap
  have fac : FieldIncidences.evaluation f (r,Q)=(A*B:ℕ) :=
    fAnchor.trans (congrArg (fun m : ℕ => (m:ℤ)) shape)
  have units (z : ℕ×ℕ) (hz : z∈ownPoints y M V p Q r) :
      IsCoprime (FieldIncidences.evaluation f z) (FifthSourceUnit.step Q r z) := by
    with_reducible
      have hpool := @ownMem y M V P p Q r hp z hz
      obtain ⟨_,_,prim,_,_,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr z hpool
      have parity := FifthSourceUnit.binaryParity f z prim (by omega) binary monic fDegree
      simpa only [FifthSourceUnit.step] using
        (@FifthSourceIdealPair.sourceBaseUnit (n+2) 1 y M V P Q r A B ap bp coverA coverB Vc hQ hr 0 z hpool f fac parity).neg_right
  with_reducible
    exact h n P p Q r y c e degree hQ hr hp anchor digits bits v w hv hw (units v hv) (units w hw) distinct gap

end FifthSourcePairCase
#print axioms FifthSourcePairCase.sourceSeparated
#print axioms FifthSourcePairCase.actualScale
#print axioms FifthSourcePairCase.ownSeparatedFromUnits
#print axioms FifthSourcePairCase.ownSeparatedWithBase
#print axioms FifthSourcePairCase.ownBaseUnit
#print axioms FifthSourcePairCase.ownDensityFloor
