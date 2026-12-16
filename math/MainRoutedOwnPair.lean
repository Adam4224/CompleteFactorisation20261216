module

public import MainRoutedOwnPairParameters

@[expose] public section

/-! Astra 6.2. True unmarked signed and positive pair estimates at a
fixed prime tag of the first three printed source windows. -/
noncomputable section
namespace MainRoutedOwnPair
open Filter Real Finset FifthWindowCase FifthIncoming IntegerInputScales
open MainRoutedSchedule hiding radius
open MainInternalRational MainInternalPhysicalEndpoint
open MainRoutedOwnPoint MainRoutedOwnNative OriginalMainCalibration
open OriginalMainLocalCount (FixedBase)
open FifthOwnRationalPopulation (fieldHeight workScale)
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalPointTest OriginalUniformCellGeometry
open scoped Classical Topology BigOperators

set_option maxRecDepth 14000
set_option maxHeartbeats 22000000

private theorem primitivePairGeometry {v w : ℕ×ℕ} {V : ℕ} {σ : ℝ}
    (vb : 0<v.2) (wb : 0<w.2) (vle : v.1≤v.2) (wle : w.1≤w.2)
    (vc : v.1.Coprime v.2) (wc : w.1.Coprime w.2) (vV : v.2≤V) (wV : w.2≤V)
    (different : v≠w) (sp : 1≤σ) (flat : GaussianFibres.thetaError (σ/(sqrt 6*(V:ℝ)^2))<1) :
    ∃g : Geometry, g.a=(v.1:ℤ) ∧ g.b=(v.2:ℤ) ∧ g.A=(w.1:ℤ) ∧ g.B=(w.2:ℤ) ∧
      g.σ=σ ∧ g.width=(V:ℝ) := by
  obtain ⟨u₁,u₂,one⟩ := vc.isCoprime
  obtain ⟨u₃,u₄,two⟩ := wc.isCoprime
  have det : (v.1:ℤ)*w.2-(w.1:ℤ)*v.2≠0 := by
    intro hz
    have eq : v.1*w.2=w.1*v.2 := by exact_mod_cast sub_eq_zero.mp hz
    have dv : v.2∣w.2 := vc.symm.dvd_of_dvd_mul_left ⟨w.1,eq.trans (mul_comm _ _)⟩
    have dw : w.2∣v.2 := wc.symm.dvd_of_dvd_mul_left ⟨v.1,eq.symm.trans (mul_comm _ _)⟩
    have same := Nat.dvd_antisymm dv dw
    rw [←same] at eq
    exact different (Prod.ext (Nat.eq_of_mul_eq_mul_right vb eq) same)
  have bound {a : ℕ} (le : a≤V) : |((a:ℤ):ℝ)|≤V := by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg a)]
    exact Nat.cast_le.mpr le
  refine ⟨⟨v.1,v.2,w.1,w.2,u₁,u₂,u₃,u₄,Int.natCast_ne_zero.mpr vb.ne',
      Int.natCast_ne_zero.mpr wb.ne',one,two,det,σ,V,sp,Nat.cast_pos.mpr (vb.trans_le vV),
      bound (vle.trans vV),bound vV,bound (wle.trans wV),bound wV,flat⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem actualStepPos {N p Q r : ℕ} {win : Fin 5} (pp : p.Prime)
    (hQ : Q∈fieldPrimes (fieldHeight N)) (hr : r∈offsets (fieldHeight N))
    {v : ℕ×ℕ} (hv : v∈MainRoutedRaw.rationalPoints N win p Q r) :
    0<FifthSourceUnit.step Q r v := by
  obtain ⟨_,_,_,_,_,k,hk,eq⟩ := FifthOwnRationalPopulation.physical pp.pos hQ hr hv
  have kp := (tagData (q:=1) pp.pos hk).1
  have eqI : (Q:ℤ)*v.1+((p*k:ℕ):ℤ)=(r:ℤ)*v.2 := by exact_mod_cast eq
  have pos : (0:ℤ)<((p*k:ℕ):ℤ) := Int.natCast_pos.mpr (mul_pos pp.pos kp)
  unfold FifthSourceUnit.step FifthSourceIdealPair.multiplier
  linarith only [eqI,pos]

/-- The true modulus-one map from a common coefficient vector to both
physical tests. Its observation is exactly that of the finite source. -/
private theorem observation (g : Geometry) (n Q r : ℕ) (root : Root g n)
    (a : Input g n root) (v w : ℕ×ℕ) (f : FieldIncidences.Form (n+2))
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (rq : root.q=1) (ev : a.F=FieldIncidences.evaluation f v) (ew : a.F'=FieldIncidences.evaluation f w)
    (hv : a.h=FifthSourceUnit.step Q r v) (hw : a.h'=FifthSourceUnit.step Q r w)
    (F G : ℕ→ℝ) :
    FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
      (tests g n root a F G) =
      FibreWeights.mean (CoefficientLaw.raw g.σ)
        (fun c => F (FifthOwnFieldCount.fieldValue n Q r f v c)*
          G (FifthOwnFieldCount.fieldValue n Q r f w c)) := by
  unfold FibreWeights.conditioned FibreWeights.mean
  simp only [Set.indicator_of_mem (FifthSourcePairCase.targetAllowed g n root rq _),mul_one]
  congr 1
  apply tsum_congr
  intro c
  congr 1
  rw [physicalTarget]
  unfold tests CoefficientCellLaw.observed
  have b₀ := pow_ne_zero (n+1) (Int.cast_ne_zero.mpr g.hb : (g.b:ℚ)≠0)
  have B₀ := pow_ne_zero (n+1) (Int.cast_ne_zero.mpr g.hB : (g.B:ℚ)≠0)
  simp only [rq,Int.ediv_one]
  rw [mul_comm ((g.b:ℚ)^(n+1)),div_mul_cancel₀ _ b₀,Int.floor_intCast,
    mul_comm ((g.B:ℚ)^(n+1)),div_mul_cancel₀ _ B₀,Int.floor_intCast]
  rw [ev,ew,hv,hw]
  simp only [FifthOwnFieldCount.fieldValue,FifthSourceIdealPair.listedObservation,
    CoefficientPhaseLattice.left,CoefficientPhaseLattice.right,av,bv,aw,bw,
    FifthSourceUnit.step,neg_mul,sub_neg_eq_add]

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (win : Fin 5) (p Q r : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (A : FixedBase N n Q r) (v w : ℕ×ℕ),
    v∈MainRoutedRaw.rationalPoints N win p Q r → w∈MainRoutedRaw.rationalPoints N win p Q r → v≠w →
    let d := density N win Q r v
    let d' := density N win Q r w
    let E := FifthOwnFieldCount.finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2)
    |E (fun a => ordinary N n win Q r A.form v a*ordinary N n win Q r A.form w a)| ≤
      exceptionCoefficient N*d*d' ∧
    (1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      |E (fun a => residual N n win Q r A.form v a*residual N n win Q r A.form w a)| ≤
        d*d'*(D N)^(-7*IntegerInputScales.B N)) := by
  obtain ⟨C,C0,complete⟩ := OriginalMainPhysicalVolume.complete rh grh 1 zero_lt_one
  filter_upwards [complete,OriginalMainNearGeometry.positivePair rh grh 1 zero_lt_one,
    MainRoutedMarked.nonzeroRoute,center,pointUnit,FifthSourcePairCase.actualScale,
    FifthChildAlgebra.actualRanges,FifthOwnSeparated.coefficientPrices,
    OriginalMainVolumeBudget.normalize C C0,OriginalMainVolumeBudget.published,
    OriginalMainPhysicalVolume.integerSize,scalarTapeDebt,IntegerInputScales.geometry]
    with N volume positive route cent unit scale ranges coeff budget pay integers debt geo
  intro n win p Q r degree early tag rough hQ hr A v w hv hw different d d' E
  let e := levelBits N (MainRoutedSchedule.route win)
  let V := sourceWidth N win
  let f := A.form
  let σ := ShortScorePhysicalWidth.sigma N
  let O : Mode e (next N e (61/50)) 1 zero_lt_one := .ordinary
  obtain ⟨elo,ehi,enext,_⟩ := route win early
  obtain ⟨vb,vle,vprim,bL,bU,s0,s1,hp,hV,_⟩ := @geometryAt N p Q r win tag.1 hQ hr v hv
  obtain ⟨wb,wle,wprim,BL,BU,t0,t1,Hp,HV,_⟩ := @geometryAt N p Q r win tag.1 hQ hr w hw
  have pp : p.Prime := tag.1
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (vb.trans_le bU)
  have vtop : (V:ℝ)≤parentV N := Nat.cast_le.mpr ((widthRange elo ehi).2.trans ranges.widthHigh)
  have sp := zero_lt_one.trans_le scale.1
  have z6 := sqrt_pos.mpr (by norm_num : (0:ℝ)<6)
  have less := GaussianFibres.thetaErrorAntitone
    (div_pos sp (mul_pos z6 (pow_pos (Vp.trans_le vtop) 2)))
    (div_le_div_of_nonneg_left sp.le (mul_pos z6 (pow_pos Vp 2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Vp.le vtop 2) z6.le))
  have flat : GaussianFibres.thetaError ((σ:ℝ)/(sqrt 6*(V:ℝ)^2))<1 := less.trans_lt scale.2
  have geom := @primitivePairGeometry v w V (σ:ℝ) vb wb vle wle vprim wprim bU BU different scale.1 flat
  obtain ⟨g,av,bv,aw,bw,sg,gV⟩ := geom
  let root := FifthSourcePairCase.ownRoot g n
  have rq : root.q=1 := rfl
  have qrN : root.q.natAbs=1 := rfl
  have left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext av bv
  have right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext aw bw
  have vp := @actualStepPos N p Q r win pp hQ hr v hv
  have wp := @actualStepPos N p Q r win pp hQ hr w hw
  let a : Input g n root := ⟨by rw [bv]; exact Int.natCast_pos.mpr vb,
    by rw [bw]; exact Int.natCast_pos.mpr wb,
    FieldIncidences.evaluation f v,FieldIncidences.evaluation f w,
    FifthSourceUnit.step Q r v,FifthSourceUnit.step Q r w,vp,wp,
    FieldIncidences.evaluation f v,FieldIncidences.evaluation f w,
    by simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.left,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous],
    by simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.right,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous]⟩
  have ev : a.F=FieldIncidences.evaluation f v := rfl
  have ew : a.F'=FieldIncidences.evaluation f w := rfl
  have hvStep : a.h=FifthSourceUnit.step Q r v := rfl
  have hwStep : a.h'=FifthSourceUnit.step Q r w := rfl
  let form := FifthSourceUnit.fixedField g root a f Q r v w left right ev ew hvStep hwStep
  have uv := unit n win p Q r early tag rough hQ hr A v hv
  have uw := unit n win p Q r early tag rough hQ hr A w hw
  have ux := FifthSourceUnit.dividedUnit a.base₁ uv
  have uy := FifthSourceUnit.dividedUnit a.base₂ uw
  have ha : a.h.natAbs=step Q r v := by rw [hvStep,FifthSourceUnit.step,Int.natAbs_neg]; rfl
  have hb : a.h'.natAbs=step Q r w := by rw [hwStep,FifthSourceUnit.step,Int.natAbs_neg]; rfl
  let j := PhysicalPairOmission.zeroTag g n root
  let ax := PhysicalCoefficientGrid.X g n root a j
  let ay := PhysicalCoefficientGrid.Y g n root a j
  have lx : 8*(N.size:ℝ)^11*ax.width=radius N Q r v := by
    have h := (ShortScorePhysicalWidth.leftAxisRadius N n g root a j degree sg).1.symm
    simpa only [ax,radius,qrN,ha,bv,av,Int.cast_natCast,Int.natAbs_natCast] using h
  have ly : 8*(N.size:ℝ)^11*ay.width=radius N Q r w := by
    have h := (FifthSourcePositiveRows.rightAxisRadius N n g root a j degree sg).1.symm
    simpa only [ay,radius,qrN,hb,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using h
  have volumeX : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.X g n root a (PhysicalPairOmission.zeroTag g n root)).width=radius N Q r v := lx
  have volumeY : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.Y g n root a (PhysicalPairOmission.zeroTag g n root)).width=radius N Q r w := ly
  have cenx : |ax.center|≤8*(N.size:ℝ)^11*ax.width/2 := by
    rw [lx]
    change |(a.F:ℝ)/root.q|≤_
    rw [rq,ev,Int.cast_one,div_one]
    exact cent n win p Q r degree pp hQ hr A v hv
  have ceny : |ay.center|≤8*(N.size:ℝ)^11*ay.width/2 := by
    rw [ly]
    change |(a.F':ℝ)/root.q|≤_
    rw [rq,ew,Int.cast_one,div_one]
    exact cent n win p Q r degree pp hQ hr A w hw
  have gv : (g.a:ℝ)/g.b=(v.1:ℝ)/v.2 := by
    simpa only [Int.cast_natCast] using congrArg₂ (fun u z : ℤ => (u:ℝ)/(z:ℝ)) av bv
  have gw : (g.A:ℝ)/g.B=(w.1:ℝ)/w.2 := by
    simpa only [Int.cast_natCast] using congrArg₂ (fun u z : ℤ => (u:ℝ)/(z:ℝ)) aw bw
  have sv : (V:ℝ)/2≤(g.b:ℝ) := by simpa only [bv,Int.cast_natCast] using bL
  have sw : (V:ℝ)/2≤(g.B:ℝ) := by simpa only [bw,Int.cast_natCast] using BL
  have ne : next N e (61/50)≤e := enext
  have qY : root.q.natAbs≤2^e := by rw [qrN]; exact Nat.pow_pos (by decide)
  have spN : 0<σ := coeff.2.2.1
  have dim : n+2≤N.size := by rw [degree]; exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have push (F G : ℕ→ℝ) :
      FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a F G)=FibreWeights.mean (CoefficientLaw.raw σ)
          (fun c => F (FifthOwnFieldCount.fieldValue n Q r f v c)*
            G (FifthOwnFieldCount.fieldValue n Q r f w c)) := by
    rw [observation g n Q r root a v w f av bv aw bw rq ev ew hvStep hwStep F G,sg]
  have tr (F G : ℕ→ℝ) (F1 : ∀m,|F m|≤1) (G1 : ∀m,|G m|≤1) :=
    DyadicSearchLaw.originalSigned N.size σ (n+2) coeff.1 spN dim
      (fun c => F (FifthOwnFieldCount.fieldValue n Q r f v c)*
        G (FifthOwnFieldCount.fieldValue n Q r f w c))
      (fun c => by
        rw [abs_mul]
        exact (mul_le_mul (F1 _) (G1 _) (abs_nonneg _) zero_le_one).trans_eq (by norm_num))
  have P0 : (D N)^(-8*IntegerInputScales.B N)≤1 := by
    apply rpow_le_one_of_one_le_of_nonpos geo.1
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (pow_nonneg (by change 0≤10+(N.size.size:ℝ); positivity) _))
  have ord := positive g n e root a (61/50) degree sg gV elo ehi (by norm_num) (by norm_num)
    ne qY ux uy sv sw (ha ▸ hV) (hb ▸ HV) (gv ▸ s0) (gv ▸ s1) (gw ▸ t0) (gw ▸ t1) cenx ceny O O
  obtain ⟨dl,dr,ub,_⟩ := ord
  have localRef (z : ℕ×ℕ) : ref O.ask ⌊radius N Q r z⌋₊ (step Q r z)=density N win Q r z :=
    ref_eq N win Q r z
  simp only [volumeX,volumeY,ha,hb,localRef] at dl dr ub
  change _ ≤ d at dl
  change _ ≤ d' at dr
  rw [push] at ub
  have ord1 (m : ℕ) : |(test (request N win)).read m|≤1 := by
    rw [read_eq]
    dsimp only [ScalarPopulations.ordinary]
    split <;> norm_num
  have addError {F G : ℕ→ℝ} (F1 : ∀m,|F m|≤1) (G1 : ∀m,|G m|≤1) {L : ℝ}
      (b : |FibreWeights.mean (CoefficientLaw.raw σ)
        (fun c => F (FifthOwnFieldCount.fieldValue n Q r f v c)*
          G (FifthOwnFieldCount.fieldValue n Q r f w c))|≤L) :
      |E (fun c => F (FifthOwnFieldCount.fieldValue n Q r f v c)*
        G (FifthOwnFieldCount.fieldValue n Q r f w c))|≤
        L+d*d'*(D N)^(-8*IntegerInputScales.B N) := by
    have df := tr F G F1 G1
    have price := debt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul dl dr (exp_pos _).le ((exp_pos _).le.trans dl)) (rpow_nonneg (zero_le_one.trans geo.1) _))
    let t := fun c => F (FifthOwnFieldCount.fieldValue n Q r f v c)*
      G (FifthOwnFieldCount.fieldValue n Q r f w c)
    let μ := FibreWeights.mean (CoefficientLaw.raw σ) t
    calc
      |E t|=|(E t-μ)+μ| := by rw [sub_add_cancel]
      _≤|E t-μ|+|μ| := abs_add_le _ _
      _≤d*d'*(D N)^(-8*IntegerInputScales.B N)+L := add_le_add (df.trans price) b
      _=_ := add_comm _ _
  have finitePos := addError ord1 ord1 ub
  have dd0 := mul_nonneg ((exp_pos _).le.trans dl) ((exp_pos _).le.trans dr)
  refine ⟨?_,?_⟩
  · simp only [read_eq] at finitePos
    apply finitePos.trans
    have z := mul_le_of_le_one_right dd0 P0
    exact (add_le_add_right z _).trans_eq (by unfold exceptionCoefficient; ring)
  · intro gap
    have out := volume g n e root a form (61/50) degree sg gV elo ehi (by norm_num) (by norm_num) ne qY
      ux uy sv sw (ha ▸ hV) (hb ▸ HV) (gv ▸ s0) (gv ▸ s1) (gw ▸ t0) (gw ▸ t1)
      (by simpa only [gv,gw] using gap) cenx ceny O O
    obtain ⟨G,G',GX,GX',Gr,Gr',GJ,GJ',_,_,_,_,bounds,estimate⟩ := out
    simp only [volumeX,volumeY,ha,hb,GX,GX',Gr,Gr',GJ,GJ',show O.ask=request N win from rfl] at bounds estimate
    have u (m : ℕ) := (bounds m).1
    have u' (m : ℕ) := (bounds m).2
    rw [push] at estimate
    have kmin : (1:ℕ)≤2*(internalWidth N e)^2 :=
      Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
    have hN : step Q r v≤N := (integers e (step Q r v) 1 (61/50) elo ehi
      (by norm_num) (by norm_num) ne hp hV (by decide) kmin).1
    have HN : step Q r w≤N := (integers e (step Q r w) 1 (61/50) elo ehi
      (by norm_num) (by norm_num) ne Hp HV (by decide) kmin).1
    have bn := budget _ _ ⌊radius N Q r v⌋₊ ⌊radius N Q r w⌋₊ _ _ (request N win) (request N win)
      _ hN HN (by rw [ref_eq]; exact dl) (by rw [ref_eq]; exact dr) estimate
    simp only [ref_eq] at bn
    have finiteRes := addError u u' bn
    have last := (mul_le_mul_of_nonneg_left pay dd0)
    rw [mul_add] at last
    simpa only [residual,OriginalMainRootedResidual.residual,σ,E,d,d',f] using! finiteRes.trans last

end MainRoutedOwnPair
#print axioms MainRoutedOwnPair.actual
