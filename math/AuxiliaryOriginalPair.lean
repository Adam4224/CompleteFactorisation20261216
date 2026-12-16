module

public import AuxiliaryPhysicalVolume
public import AuxiliaryFiniteTransfer
public import OriginalMainVolumeBudget
public import AuxiliaryClosePairs

@[expose] public section

/-! Astra 6.2. Two original separated, tagged auxiliary observations,
including a field with no prescribed coefficient root. -/
noncomputable section
namespace AuxiliaryOriginalPair
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open OriginalMainCalibration OriginalUniformSignedScales
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid PhysicalPointTest
open FifthChildPairAtSearch (strip period)
open FifthChildPointCase (value unitOfCoprimeHeight)
open FifthSourcePairCase (fixed evaluate)
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryPrintedEndpoint
open AuxiliaryDividedAnchors AuxiliarySignedScales OriginalUniformCellGeometry
open AuxiliaryPointDensity (radius)
open FifthWindowCase (baseForm)
open FifthOwnRationalPopulation (rootScale workScale)
open scoped Classical Topology
set_option maxRecDepth 10000
set_option maxHeartbeats 3100000

def residual {e : ℕ} (N h : ℕ) (o : Request e) (X : ℝ) : ℕ→ℝ :=
  let r := exp (-(printedMeshCost N 100 (degree d N)))
  let bins := radialCount X r (X/(((2^e:ℕ):ℝ)^(256:ℝ)))
  SinglePointResidual.read o h N bins 2 X r

theorem stepLower {q y M V Q r : ℕ} {s : ZMod q} {v : ℕ×ℕ} (vv : PointData q y M V Q r s v) :
    (M:ℝ)*(V:ℝ)/8≤(FifthSourceUnit.step Q r v).natAbs := by
  have hk : (FifthSourceUnit.step Q r v).natAbs=2*FifthSourceIdealPair.rationalHeight Q r v := by
    rw [stepHeight vv,Int.natAbs_mul];rfl
  have z : M*V≤8*(FifthSourceUnit.step Q r v).natAbs := by rw [hk];have h := vv.heightLower;omega
  exact (div_le_iff₀ (by norm_num)).mpr (by rw [mul_comm _ (8:ℝ)];exact_mod_cast z)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {rowData : Row} (row : rowData∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q r : ℕ) (c b : ℕ→ℤ),
    n+2=degree d N → 0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests rowData N q p →
    let M := height d N
    let V := alphabet d (value rowData.width) N
    let y := alphabet mainD a N
    Q∈fieldPrimes M → r∈offsets M → (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    FifthBaseCenter.homogeneous c (degree d N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤degree d N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤b j ∧ b j≤1) →
    let f := fixed n Q r c b
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀s : ZMod q,(q=1 ∨ admissible q Q r s) →
    let P := AuxiliaryTaggedPoints.points q p y M V Q r s
    ∀v∈P,∀w∈P,v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
    ∀(o o' : Mode (parentExp rowData N) (exponent rowData N) ω ω0),
    let X := radius d N q Q r v
    let X' := radius d N q Q r w
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    let d₁ := ref o.ask ⌊X⌋₊ h
    let d₂ := ref o'.ask ⌊X'⌋₊ h'
    let u := residual N h o.ask X
    let u' := residual N h' o'.ask X'
    let S := fun x=>u (value q Q r f v x)*u' (value q Q r f w x)
    let mass := if q=1 then (1:ℝ) else OriginalSignedRootTape.finiteMass N.size (noise N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    exp (-(968/1000:ℝ)*H N)≤d₁ ∧ exp (-(968/1000:ℝ)*H N)≤d₂ ∧
    (∀m,|u m|≤1 ∧ |u' m|≤1) ∧ 1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧
    |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s S|≤d₁*d₂*
      ((D N)^(-8*IntegerInputScales.B N+800001)+(D N)^(-8*IntegerInputScales.B N)) := by
  obtain ⟨A,A0,complete⟩ := AuxiliaryPhysicalVolume.complete rh grh row ω ω0
  filter_upwards [complete,OriginalMainVolumeBudget.normalize A A0,AuxiliaryPhysicalPair.actual row,
    AuxiliaryFixedCenter.center,AuxiliaryActualBudget.space d _ constants.1 (realRow row).1,
    AuxiliarySignedScales.priced row,AuxiliarySignedScales.scales row,requestCaps row,
    AuxiliaryFiniteTransfer.original row,AuxiliaryFiniteTransfer.guards row,OriginalSignedRootTape.precisionRate 1 (by norm_num),
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,geometry]
    with N volume budget lattice center space priced bounds caps finite guards precision cutoff geo
  intro n q p Q r c b deg pp tag cond req M V y hQ hr rough anchor digits bits f fa bin mon fd s ad P v hv w hw ne gap o o'
    X X' h h' d₁ d₂ u u' S mass
  have qp : 0<q := cond.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  have qY := (caps q p qp pp req).2.1
  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have ww : PointData q (max y p) M V Q r s w := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hw)
  obtain ⟨g,root,a,l,r₁,sg,gV,rq,ev,ew,h₀,h₁,_,_,_⟩ := lattice q p n Q r pp cond req deg hQ hr s ad f v hv w hw ne
  have av : g.a=(v.1:ℤ) := congrArg Prod.fst l
  have bv : g.b=(v.2:ℤ) := congrArg Prod.snd l
  have aw : g.A=(w.1:ℤ) := congrArg Prod.fst r₁
  have bw : g.B=(w.2:ℤ) := congrArg Prod.snd r₁
  have vx := unitOfCoprimeHeight space.2 hQ s vv f (AuxiliaryTaggedPoints.coprimeHeight s pp tag rough hv) fa (FifthSourceUnit.binaryParity f v vv.primitive (by omega) bin mon fd)
  have wx := unitOfCoprimeHeight space.2 hQ s ww f (AuxiliaryTaggedPoints.coprimeHeight s pp tag rough hw) fa (FifthSourceUnit.binaryParity f w ww.primitive (by omega) bin mon fd)
  have ux := FifthSourceUnit.dividedUnit a.base₁ (show IsCoprime a.F a.h by rw [ev,h₀];exact vx.neg_right)
  have uy := FifthSourceUnit.dividedUnit a.base₂ (show IsCoprime a.F' a.h' by rw [ew,h₁];exact wx.neg_right)
  let form := FifthSourceUnit.fixedField g root a f Q r v w l r₁ ev ew h₀ h₁
  let j := PhysicalPairOmission.zeroTag g n root
  let ax := PhysicalCoefficientGrid.X g n root a j
  let ay := PhysicalCoefficientGrid.Y g n root a j
  have QR : root.q.natAbs=q := by rw [rq];rfl
  have lx : 8*(N.size:ℝ)^11*ax.width=X := by
    have k := (AuxiliaryPhysicalVolume.leftAxisRadius N n g root a j deg sg).1.symm
    simpa only [ax,X,radius,QR,h₀,bv,av,Int.cast_natCast,Int.natAbs_natCast] using k
  have ly : 8*(N.size:ℝ)^11*ay.width=X' := by
    have k := (AuxiliaryPhysicalVolume.rightAxisRadius N n g root a j deg sg).1.symm
    simpa only [ay,X',radius,QR,h₁,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using k
  have cenx : |ax.center|≤8*(N.size:ℝ)^11*ax.width/2 := by
    rw [lx]
    change |(a.F:ℝ)/root.q|≤_
    rw [rq,ev,Int.cast_natCast]
    rw [evaluate,deg]
    exact center q (max y p) V Q r c b s v qp hQ hr vv anchor digits bits
  have ceny : |ay.center|≤8*(N.size:ℝ)^11*ay.width/2 := by
    rw [ly]
    change |(a.F':ℝ)/root.q|≤_
    rw [rq,ew,Int.cast_natCast]
    rw [evaluate,deg]
    exact center q (max y p) V Q r c b s w qp hQ hr ww anchor digits bits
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
  let K := MainInternalSpectralPair.price g n root
  have kp : 0<K := div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (kNonzero g n root))) (PhysicalPairOmission.angles g n).1
  have qone : 1≤(root.q.natAbs:ℝ) := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr root.qpos.ne')
  have kc : K≤8*(V:ℝ)^2 := (period vv ww ne g root av bv aw bw).trans (div_le_self (by positivity) qone)
  have priceL (P : ℕ) (pos : 0<P) (cap : P≤parentCap rowData N) :=
    priced q p P Q r qp pp pos qY (cap.trans bounds.2.2.2.2.1) hQ hr s v hv K kp kc
  have priceR (P : ℕ) (pos : 0<P) (cap : P≤parentCap rowData N) :=
    priced q p P Q r qp pp pos qY (cap.trans bounds.2.2.2.2.1) hQ hr s w hw K kp kc
  have volumeX : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.X g n root a (PhysicalPairOmission.zeroTag g n root)).width=X := lx
  have volumeY : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.Y g n root a (PhysicalPairOmission.zeroTag g n root)).width=X' := ly
  have raw := volume g n root a form deg sg gV (QR ▸ qY) ux uy sv sw (ha ▸ stepLower vv) (hb ▸ stepLower ww)
    (ha ▸ hstrip) (hb ▸ wstrip) (gv ▸ s0) (gv ▸ s1) (gw ▸ t0) (gw ▸ t1)
    (by simpa only [gv,gw] using gap) cenx ceny
    (by simpa only [volumeX,ha,X,K,h] using priceL)
    (by simpa only [volumeY,hb,X',K,h'] using priceR) o o'
  obtain ⟨G,G',GX,GX',Gr,Gr',GJ,GJ',dL,d'L,dord,d'ord,units,estimate⟩ := raw
  simp only [volumeX,volumeY,ha,hb,GX,GX',Gr,Gr',GJ,GJ'] at dL d'L dord d'ord units estimate
  change _ ≤ d₁ at dL
  change _ ≤ d₂ at d'L
  have uu : ∀m,|u m|≤1 ∧ |u' m|≤1 := by simpa only [u,u',residual] using units
  have same : AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s S=
      FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
        (allowed g n root) (CoefficientCellLaw.tests g n root a u u') := by
    rcases cond with eq|⟨prime,low⟩
    · have rq1 : root.q=1 := by simp only [rq,eq,Nat.cast_one]
      simp only [AuxiliaryFiniteTransfer.ideal,if_pos eq]
      unfold FibreWeights.conditioned FibreWeights.mean
      simp_rw [Set.indicator_of_mem (FifthSourcePairCase.targetAllowed g n root rq1 _),
        FifthChildPointCase.testsAt f v w g root a av bv aw bw rq ev ew h₀ h₁ u u',mul_one]
      rw [sg]
    · letI : Fact q.Prime := ⟨prime⟩
      simp only [AuxiliaryFiniteTransfer.ideal,if_neg prime.ne_one,←sg]
      exact FifthChildAnyModulus.conditionalPlane f (cutoff.trans_le low) s (ad.resolve_left prime.ne_one)
        vv g root a av bv aw bw rq ev ew h₀ h₁ u u'
  let μ := AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s S
  have estimate' : |μ|≤
    74*(SignedPhysicalPlane.bound o.ask N ⌊X⌋₊ h A (power 2048) (32*257*L N)*
      SignedPhysicalPlane.bound o'.ask N ⌊X'⌋₊ h' A (power 2048) (32*257*L N))*(D N)^(-8*IntegerInputScales.B N)+
      3*exp (-(100*H N)) := by
    dsimp only [μ]
    rw [same]
    simpa only [u,u',residual] using estimate
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have eH : exp (-H N)≤exp (-(968/1000:ℝ)*H N) := exp_le_exp.mpr (by linarith only [H0])
  have est := budget _ _ ⌊X⌋₊ ⌊X'⌋₊ h h' o.ask o'.ask μ (hstrip.trans bounds.2.2.2.2.2.2.2)
    (wstrip.trans bounds.2.2.2.2.2.2.2) (eH.trans dL) (eH.trans d'L) estimate'
  have one (x) : |S x|≤1 := by
    rw [show S x=u (value q Q r f v x)*u' (value q Q r f w x) by rfl,abs_mul]
    exact (mul_le_mul (uu _).1 (uu _).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have fin := finite n q Q r deg qY (cond.imp_right (fun z=>⟨z.1,cutoff.trans_le z.2⟩)) f s ad S one
  have error := precision q qp (guards q qp qY).2.2.1 (exp (-H N)) (by simp)
  have ez : (exp (-H N))^2≤d₁*d₂ := by
    rw [pow_two]
    exact mul_le_mul (eH.trans dL) (eH.trans d'L) (exp_pos _).le ((exp_pos _).le.trans dL)
  have err := fin.2.2.trans (error.trans (mul_le_mul_of_nonneg_right ez (rpow_nonneg (zero_le_one.trans geo.1) _)))
  refine ⟨dL,d'L,uu,fin.1,fin.2.1,?_⟩
  have tr := abs_sub_le (AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s S) μ 0
  simp only [sub_zero] at tr
  rw [mul_add]
  exact tr.trans (add_le_add err est |>.trans_eq (add_comm _ _))

end AuxiliaryOriginalPair
#print axioms AuxiliaryOriginalPair.original
