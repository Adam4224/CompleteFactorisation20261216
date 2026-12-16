module

public import OriginalMainPhysicalVolume
public import OriginalMainVolumeBudget
public import MainInternalSpectralPair
public import FirstInternalWeightedMesh

@[expose] public section

/-! Astra 6.2. The signed original-volume estimate on the actual
completed coefficient tape, at one common admissible affine root. -/
noncomputable section
namespace OriginalMainRootedResidual

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming MainInternalRational
open FifthIncomingNormalization MainInternalPhysicalEndpoint OriginalMainCalibration
open OriginalUniformSignedScales OriginalUniformCellGeometry FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid PhysicalPointTest
open FifthChildPairAtSearch (radius strip)
open FifthChildPointCase (value roughUnit)
open FifthSourcePairCase (fixed evaluate)
open FifthOwnRationalPopulation (mainRanges workTop workScale timeTop)
open scoped Classical Topology

set_option maxRecDepth 12000
set_option maxHeartbeats 3100000

def residual {e : ℕ} (N h : ℕ) (o : Request e) (X : ℝ) : ℕ→ℝ :=
  let r := exp (-(printedMeshCost N 100 (mainDegree N)))
  let bins := radialCount X r (X/(((2^e:ℕ):ℝ)^(256:ℝ)))
  SinglePointResidual.read o h N bins 2 X r

def printedTheta (N e : ℕ) : ℝ :=
  if ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e then 61/50 else 69/20

theorem printedStep : ∀ᶠ N : ℕ in atTop,∀e : ℕ,baseBits N≤e → e≤firstBits N →
    let θ := printedTheta N e
    0<θ ∧ θ≤69/20 ∧ next N e θ≤e ∧ (baseBits N<e → next N e θ<e) := by
  filter_upwards [FifthHighBoxes.highRanges,MainInternalPhysicalScale.bounds,timeTop.eventually_ge_atTop 1000]
    with N high scale enough
  intro e lo hi θ
  have Lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have L1 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have tp : 200≤timeBits N := by
    have x := mul_le_mul_of_nonneg_left L1 (Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N)
    exact_mod_cast (show (200:ℝ)≤timeBits N by linarith only [scale.timeLow,x,enough])
  by_cases a : ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e
  · have θeq : θ=61/50 := if_pos a
    rw [θeq]
    have bounds := high e (Or.inl a) hi
    have ep : 0<FifthHighBoxes.E e := by linarith only [bounds.muchLarger,enough]
    have b := bounds.smoothHigh.trans_lt (by linarith only [ep] : (21/50:ℝ)*FifthHighBoxes.E e<FifthHighBoxes.E e)
    simp only [FifthHighBoxes.nextCutoff,Nat.cast_pow,Nat.cast_ofNat,log_pow,FifthHighBoxes.E] at b
    have m : next N e (61/50)<e := Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ Lp).mp b)
    exact ⟨by norm_num,by norm_num,m.le,fun _ => m⟩
  · have θeq : θ=69/20 := if_neg a
    rw [θeq]
    have m (h : baseBits N<e) : next N e (69/20)<e := by
      have p := (ShortDescent.lowStep N e tp).1
      have pos : 0<(ShortDescent.excess N e:ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)
      have b : ShortDescent.excess N (ShortDescent.low N e)<ShortDescent.excess N e := Nat.cast_lt.mp
        (p.trans_lt (by linarith only [pos]))
      have hh : baseBits N≤next N e (69/20) := le_max_left _ _
      change next N e (69/20)-baseBits N<e-baseBits N at b
      omega
    refine ⟨by norm_num,le_rfl,?_,m⟩
    rcases lo.eq_or_lt with h | h
    · subst e
      exact ((ShortDescent.lowStep N (baseBits N) tp).2 (by
        simp [ShortDescent.excess, div_nonneg (Nat.cast_nonneg (timeBits N)) (by norm_num : (0:ℝ)≤100)])).le
    · exact (m h).le

theorem actualCenter : ∀ᶠ N : ℕ in atTop,∀ (n q y Q r V : ℕ) (c e : ℕ→ℤ) (s : ZMod q)
    (v : ℕ×ℕ),n+2=mainDegree N → 0<q → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    PointData q y (M N) V Q r s v →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
    |((FieldIncidences.evaluation (fixed n Q r c e) v:ℤ):ℝ)/(q:ℝ)|≤radius N q Q r v/2 := by
  filter_upwards [FifthBaseCenter.centerAt] with N centers
  intro n q y Q r V c e s v dg qp hQ hr hv anc digits bits
  have hh : (FifthSourceUnit.step Q r v).natAbs=2*FifthSourceIdealPair.rationalHeight Q r v := by
    rw [stepHeight hv,Int.natAbs_mul];rfl
  have den := denominatorLe hv.denominator
  have hb : M N*v.2≤8*(FifthSourceUnit.step Q r v).natAbs := by
    rw [hh]
    have z := Nat.mul_le_mul_left (M N) den
    have x := hv.heightLower
    omega
  have lo := (fieldPrimeData hQ).2.1
  have lo' : 3*ShortScorePhysicalWidth.fieldM N<4*Q := by
    change 3*M N<4*Q
    omega
  rw [evaluate,dg]
  exact centers Q r v.1 v.2 q _ c e (fieldPrimeData hQ).1.pos lo' (fieldPrimeData hQ).2.2
    (offsetLt hQ hr).le qp ((Nat.zero_le _).trans_lt hv.below) hv.below.le hb anc digits bits

theorem widthHeight : ∀ᶠ N : ℕ in atTop,∀e : ℕ,baseBits N≤e → e≤firstBits N →
    internalWidth N e≤3*M N/4 := by
  filter_upwards [mainRanges,FifthChildAlgebra.actualRanges,workTop.eventually_ge_atTop 10] with N data ranges big
  intro e lo hi
  let V := internalWidth N e
  have mp : 0<M N := by
    have b : workScale N≤log (M N:ℝ) := data.2.2.2.2.1
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero,log_zero] at b
    linarith only [b,big]
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have upper := (log_le_log Vp (Nat.cast_le.mpr ((widthRange lo hi).2.trans ranges.widthHigh))).trans data.2.2.2.1
  have cap : log (2*(V:ℝ))≤log (M N:ℝ) := by
    rw [log_mul (by norm_num) Vp.ne']
    have m : workScale N≤log (M N:ℝ) := data.2.2.2.2.1
    linarith only [m,upper,big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h : 2*V≤M N := by
    exact_mod_cast ((log_le_log_iff (mul_pos (by norm_num) Vp) (Nat.cast_pos.mpr mp)).mp cap)
  change V≤3*M N/4
  omega

/-- The native residuals are evaluated on the true divided integers,
with any failure on the coefficient tape contributing zero. Both
observations use the same completed conditional tape. -/
theorem originalBudget (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n e q y Q r : ℕ) [Fact q.Prime] (θ : ℝ) (c b : ℕ→ℤ),
    n+2=mainDegree N → baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    2<q → q≤2^e → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    (∀p : ℕ,p.Prime → p≤y → ¬p∣N) → FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤b j ∧ b j≤1) →
    let f := fixed n Q r c b
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈childBox q y (M N) (internalWidth N e) Q r s → w∈childBox q y (M N) (internalWidth N e) Q r s →
    v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
    ∀ (o o' : Mode e (next N e θ) ω ω0),
    let X := radius N q Q r v
    let X' := radius N q Q r w
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    let d := ref o.ask ⌊X⌋₊ h
    let d' := ref o'.ask ⌊X'⌋₊ h'
    let u := residual N h o.ask X
    let u' := residual N h' o'.ask X'
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let T := fun a => u (value q Q r f v a)*u' (value q Q r f w a)
    let σ := ShortScorePhysicalWidth.sigma N
    let mass := OriginalSignedRootTape.finiteMass N.size σ R
    exp (-(968/1000:ℝ)*H N)≤d ∧ exp (-(968/1000:ℝ)*H N)≤d' ∧
    (o.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d) ∧
    (o'.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d') ∧
    (∀m,|u m|≤1 ∧ |u' m|≤1) ∧
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧
    |OriginalSignedRootTape.finiteMean N.size σ R T|≤d*d'*
      ((D N)^(-8*IntegerInputScales.B N+800001)+(D N)^(-8*IntegerInputScales.B N)) := by
  obtain ⟨A,A0,complete⟩ := OriginalMainPhysicalVolume.complete rh grh ω ω0
  filter_upwards [complete,OriginalMainVolumeBudget.normalize A A0,MainInternalSpectralPair.actual,
    actualCenter,widthHeight,OriginalMainPhysicalVolume.integerSize,FirstInternalWeightedMesh.finiteRootTransfer,geometry]
    with N volume budget lattice center widths integers finite geo
  intro n e q y Q r prime θ c b degree elo ehi θp θhi nextLe q2 qY hQ hr rough anchor digits bits
    f fa bin mon fd s hs v w hv hw ne gap o o' X X' h h' d d' u u' R T σ mass
  let V := internalWidth N e
  have VM := widths e elo ehi
  have vv : PointData q y (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr v hv
  have ww : PointData q y (M N) V Q r s w := by
    with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr w hw
  obtain ⟨g,root,a,l,r₁,sg,gV,rq,ev,ew,h₀,h₁,_,_,_⟩ := lattice n e q y Q r θ f degree elo ehi θp nextLe q2 qY hQ hr s hs v w hv hw ne
  have av : g.a=(v.1:ℤ) := congrArg Prod.fst l
  have bv : g.b=(v.2:ℤ) := congrArg Prod.snd l
  have aw : g.A=(w.1:ℤ) := congrArg Prod.fst r₁
  have bw : g.B=(w.2:ℤ) := congrArg Prod.snd r₁
  have vx := roughUnit VM hQ s vv f rough fa (FifthSourceUnit.binaryParity f v vv.primitive (by omega) bin mon fd)
  have wx := roughUnit VM hQ s ww f rough fa (FifthSourceUnit.binaryParity f w ww.primitive (by omega) bin mon fd)
  have ux := FifthSourceUnit.dividedUnit a.base₁ (show IsCoprime a.F a.h by rw [ev,h₀];exact vx.neg_right)
  have uy := FifthSourceUnit.dividedUnit a.base₂ (show IsCoprime a.F' a.h' by rw [ew,h₁];exact wx.neg_right)
  let form := FifthSourceUnit.fixedField g root a f Q r v w l r₁ ev ew h₀ h₁
  let j := PhysicalPairOmission.zeroTag g n root
  let ax := PhysicalCoefficientGrid.X g n root a j
  let ay := PhysicalCoefficientGrid.Y g n root a j
  have QR : root.q.natAbs=q := by rw [rq];rfl
  have lx : 8*(N.size:ℝ)^11*ax.width=X := by
    have k := (ShortScorePhysicalWidth.leftAxisRadius N n g root a j degree sg).1.symm
    simpa only [ax,X,radius,QR,h₀,bv,av,Int.cast_natCast,Int.natAbs_natCast] using k
  have ly : 8*(N.size:ℝ)^11*ay.width=X' := by
    have k := (FifthSourcePositiveRows.rightAxisRadius N n g root a j degree sg).1.symm
    simpa only [ay,X',radius,QR,h₁,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using k
  have cenx : |ax.center|≤8*(N.size:ℝ)^11*ax.width/2 := by
    rw [lx]
    change |(a.F:ℝ)/root.q|≤_
    rw [rq,ev,Int.cast_natCast]
    exact center n q y Q r V c b s v degree prime.out.pos hQ hr vv anchor digits bits
  have ceny : |ay.center|≤8*(N.size:ℝ)^11*ay.width/2 := by
    rw [ly]
    change |(a.F':ℝ)/root.q|≤_
    rw [rq,ew,Int.cast_natCast]
    exact center n q y Q r V c b s w degree prime.out.pos hQ hr ww anchor digits bits
  obtain ⟨stripv,s0,s1⟩ := strip vv
  obtain ⟨stripw,t0,t1⟩ := strip ww
  have hstrip := stepBound vv
  have wstrip := stepBound ww
  have ha : a.h.natAbs=h := congrArg Int.natAbs h₀
  have hb : a.h'.natAbs=h' := congrArg Int.natAbs h₁
  have gv : (g.a:ℝ)/g.b=(v.1:ℝ)/v.2 := by rw [av,bv];rfl
  have gw : (g.A:ℝ)/g.B=(w.1:ℝ)/w.2 := by rw [aw,bw];rfl
  have sv : (V:ℝ)/2≤(g.b:ℝ) := by simpa only [bv,Int.cast_natCast] using stripv
  have sw : (V:ℝ)/2≤(g.B:ℝ) := by simpa only [bw,Int.cast_natCast] using stripw
  have raw := volume g n e root a form θ degree sg gV elo ehi θp θhi nextLe (QR ▸ qY) ux uy sv sw (ha ▸ hstrip) (hb ▸ wstrip)
    (gv ▸ s0) (gv ▸ s1) (gw ▸ t0) (gw ▸ t1) (by simpa only [gv,gw] using gap) cenx ceny o o'
  obtain ⟨G,G',GX,GX',Gr,Gr',GJ,GJ',dL,d'L,dord,d'ord,units,estimate⟩ := raw
  have volumeX : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.X g n root a (PhysicalPairOmission.zeroTag g n root)).width=X := lx
  have volumeY : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.Y g n root a (PhysicalPairOmission.zeroTag g n root)).width=X' := ly
  simp only [volumeX,volumeY,ha,hb,GX,GX',Gr,Gr',GJ,GJ'] at dL d'L dord d'ord units estimate
  change _ ≤ d at dL
  change _ ≤ d' at d'L
  change _ → _ ≤ d at dord
  change _ → _ ≤ d' at d'ord
  have uu : ∀m,|u m|≤1 ∧ |u' m|≤1 := by simpa only [u,u',residual] using units
  have same := FifthChildAnyModulus.conditionalPlane f q2 s hs vv g root a av bv aw bw rq ev ew h₀ h₁ u u'
  have estimate' : |FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id R T|≤
    74*(SignedPhysicalPlane.bound o.ask N ⌊X⌋₊ h A (power 2048) (32*257*L N)*
      SignedPhysicalPlane.bound o'.ask N ⌊X'⌋₊ h' A (power 2048) (32*257*L N))*(D N)^(-8*IntegerInputScales.B N)+
      3*exp (-(100*H N)) := by
    rw [sg] at same
    change |FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id R
      (fun a => u (value q Q r f v a)*u' (value q Q r f w a))|≤_
    rw [same]
    simpa only [sg,u,u',residual] using estimate
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have hN : h≤N := by
    apply (integers e h 1 θ elo ehi θp θhi nextLe (Int.natAbs_pos.mpr (stepPositive vv).ne') hstrip (by decide) ?_).1
    exact (by decide : 1≤2).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pow_pos (by decide : 0<(2:ℕ))) _))
  have h'N : h'≤N := by
    apply (integers e h' 1 θ elo ehi θp θhi nextLe (Int.natAbs_pos.mpr (stepPositive ww).ne') wstrip (by decide) ?_).1
    exact (by decide : 1≤2).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pow_pos (by decide : 0<(2:ℕ))) _))
  have eH : exp (-H N)≤exp (-(968/1000:ℝ)*H N) := exp_le_exp.mpr (by linarith only [H0])
  have estimate'' := budget (next N e θ) (next N e θ) ⌊X⌋₊ ⌊X'⌋₊ h h' o.ask o'.ask _ hN h'N
    (eH.trans dL) (eH.trans d'L) estimate'
  have one : ∀a,|T a|≤1 := by
    intro a
    change |u _*u' _|≤1
    rw [abs_mul]
    exact (mul_le_mul (uu _).1 (uu _).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have eStrong : exp (-(1538*H N))≤exp (-(968/1000:ℝ)*H N) := exp_le_exp.mpr (by linarith only [H0])
  have result := finite n q Q r degree q2 (qY.trans (Nat.pow_le_pow_right (by decide) ehi)) f s hs T d d' 800001
    one (eStrong.trans dL) (eStrong.trans d'L) estimate''
  exact ⟨dL,d'L,dord,d'ord,uu,result⟩

/- The pointwise estimate with the fixed polynomial allowance absorbed. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n e q y Q r : ℕ) [Fact q.Prime] (θ : ℝ) (c b : ℕ→ℤ),
    n+2=mainDegree N → baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    2<q → q≤2^e → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    (∀p : ℕ,p.Prime → p≤y → ¬p∣N) → FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤b j ∧ b j≤1) →
    let f := fixed n Q r c b
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈childBox q y (M N) (internalWidth N e) Q r s → w∈childBox q y (M N) (internalWidth N e) Q r s →
    v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
    ∀ (o o' : Mode e (next N e θ) ω ω0),
    let X := radius N q Q r v
    let X' := radius N q Q r w
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    let d := ref o.ask ⌊X⌋₊ h
    let d' := ref o'.ask ⌊X'⌋₊ h'
    let u := residual N h o.ask X
    let u' := residual N h' o'.ask X'
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let T := fun a => u (value q Q r f v a)*u' (value q Q r f w a)
    let σ := ShortScorePhysicalWidth.sigma N
    let mass := OriginalSignedRootTape.finiteMass N.size σ R
    exp (-(968/1000:ℝ)*H N)≤d ∧ exp (-(968/1000:ℝ)*H N)≤d' ∧
    (o.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d) ∧
    (o'.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d') ∧
    (∀m,|u m|≤1 ∧ |u' m|≤1) ∧
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧
    |OriginalSignedRootTape.finiteMean N.size σ R T|≤d*d'*(D N)^(-7*IntegerInputScales.B N) := by
  filter_upwards [originalBudget rh grh ω ω0,OriginalMainVolumeBudget.published] with N original pay
  intro n e q y Q r prime θ c b degree elo ehi θp θhi nextLe q2 qY hQ hr rough anchor digits bits
    f fa bin mon fd s hs v w hv hw ne gap o o' X X' h h' d d' u u' R T σ mass
  obtain ⟨dL,d'L,dord,d'ord,uu,low,high,bound⟩ :=
    original n e q y Q r θ c b degree elo ehi θp θhi nextLe q2 qY hQ hr rough anchor digits bits
      fa bin mon fd s hs v w hv hw ne gap o o'
  have d0 := mul_nonneg ((exp_pos _).le.trans dL) ((exp_pos _).le.trans d'L)
  exact ⟨dL,d'L,dord,d'ord,uu,low,high,bound.trans (mul_le_mul_of_nonneg_left pay d0)⟩

end OriginalMainRootedResidual

#print axioms OriginalMainRootedResidual.original
#print axioms OriginalMainRootedResidual.originalBudget
#print axioms OriginalMainRootedResidual.printedStep
