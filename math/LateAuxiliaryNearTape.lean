module

public import LateAuxiliaryNearGeometry
public import PhysicalLateAuxiliaryPair
public import PhysicalAuxiliaryBaseCenter
public import LateAuxiliaryRootLaw
public import LateAuxiliaryWeightedSieve
public import AuxiliaryOriginalPair

@[expose] public section

/-! Astra 6.2. Original auxiliary pair and marginal caps at every angle,
with a single dyadic transfer on the completed coefficient vector. -/
noncomputable section
namespace LateAuxiliaryNearTape
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open OriginalMainCalibration OriginalUniformSignedScales
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid PhysicalPointTest
open FifthChildPairAtSearch (strip period)
open FifthChildPointCase (value unitOfCoprimeHeight)
open FifthSourcePairCase (fixed evaluate)
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedEndpoint LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open OriginalUniformCellGeometry

open FifthWindowCase (baseForm)
open FifthOwnRationalPopulation (rootScale workScale)
open AuxiliaryOriginalPair (stepLower)
open scoped Classical Topology
set_option maxRecDepth 10000
set_option maxHeartbeats 3100000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {idx : ℕ} (late : 12≤ idx) {rowData : Row} (row : rowData∈table idx)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q r : ℕ) (c b : ℕ→ℤ),
    n+2=fieldDegree idx N → 0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut idx N≤q) → requests idx rowData N q p →
    let M := fieldHeight idx N
    let V := widthAt idx rowData N
    let y := baseCut idx N
    Q∈fieldPrimes M → r∈offsets M → (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    FifthBaseCenter.homogeneous c (fieldDegree idx N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤fieldDegree idx N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤b j ∧ b j≤1) →
    let f := fixed n Q r c b
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀s : ZMod q,(q=1 ∨ admissible q Q r s) →
    let P := AuxiliaryTaggedPoints.points q p y M V Q r s
    ∀v∈P,∀w∈P,v≠w →
    ∀(o o' : Mode (parentExp idx rowData N) (exponent idx rowData N) ω ω0),
    let X := AuxiliaryPointDensity.radius (du idx) N q Q r v
    let X' := AuxiliaryPointDensity.radius (du idx) N q Q r w
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    let d₁ := ref o.ask ⌊X⌋₊ h
    let d₂ := ref o'.ask ⌊X'⌋₊ h'
    let P₀ := (D N)^(300000:ℝ)
    let R := (N.size:ℝ)
    let U := (2*R+3)*(5*P₀+1)+1
    let u := fun x=>(test o.ask).read (value q Q r f v x)
    let u' := fun x=>(test o'.ask).read (value q Q r f w x)
    let mass := if q=1 then (1:ℝ) else OriginalSignedRootTape.finiteMass N.size (noise N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    exp (-H N)≤d₁ ∧ exp (-H N)≤d₂ ∧ 1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧
    |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s (fun x=>u x*u' x)|≤(8*(U^2+2)+1)*d₁*d₂ ∧
    |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s u|≤(8*(U*(2*R+3)+2)+1)*d₁ := by
  obtain ⟨bp,dp,_⟩ := scalePos late rowData
  have m := LateAuxiliaryRows.all late rowData row
  have wp := (bp.trans_le m.childLower).trans m.room
  have dlt : du idx<2 := by unfold du;linarith only [(baseRange late).2]
  filter_upwards [LateAuxiliaryNearGeometry.positivePair rh grh late row ω ω0,PhysicalLateAuxiliaryPair.actual late row,
    PhysicalAuxiliaryBaseCenter.center (du idx) dp dlt,LateAuxiliaryWeightedSieve.space (du idx) (du idx) rowData.width dp dp wp,
    PhysicalLateAuxiliarySpectrum.priced late row,PhysicalLateAuxiliaryScaleBounds.actual late row,requestCaps late row,
    LateAuxiliaryRootLaw.finite late,LateAuxiliaryRootLaw.guards late,OriginalSignedRootTape.precisionRate 1 (by norm_num),
    (AuxiliaryRationalReference.alphTop mainD (base idx) (by norm_num [mainD]) bp).eventually_gt_atTop 2,geometry]
    with N volume lattice center space priced bounds caps finite guards precision cutoff geo
  intro n q p Q r c b deg pp tag cond req M V y hQ hr rough anchor digits bits f fa bin mon fd s ad P v hv w hw ne o o'
    X X' h h' d₁ d₂ P₀ R U u u' mass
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
  let j := PhysicalPairOmission.zeroTag g n root
  let ax := PhysicalCoefficientGrid.X g n root a j
  let ay := PhysicalCoefficientGrid.Y g n root a j
  have QR : root.q.natAbs=q := by rw [rq];rfl
  have lx : 8*(N.size:ℝ)^11*ax.width=X := by
    have k := (PhysicalAuxiliaryVolumeCore.leftAxisRadius (du idx) N n g root a j deg sg).1.symm
    simpa only [ax,X,AuxiliaryPointDensity.radius,QR,h₀,bv,av,Int.cast_natCast,Int.natAbs_natCast] using k
  have ly : 8*(N.size:ℝ)^11*ay.width=X' := by
    have k := (PhysicalAuxiliaryVolumeCore.rightAxisRadius (du idx) N n g root a j deg sg).1.symm
    simpa only [ay,X',AuxiliaryPointDensity.radius,QR,h₁,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using k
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
  have priceL (P : ℕ) (pos : 0<P) (cap : P≤parentAt idx rowData N) :=
    priced q p P Q r qp pp pos qY (cap.trans bounds.2.2.2.2.1) hQ hr s v hv K kp kc
  have priceR (P : ℕ) (pos : 0<P) (cap : P≤parentAt idx rowData N) :=
    priced q p P Q r qp pp pos qY (cap.trans bounds.2.2.2.2.1) hQ hr s w hw K kp kc
  have volumeX : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.X g n root a (PhysicalPairOmission.zeroTag g n root)).width=X := lx
  have volumeY : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.Y g n root a (PhysicalPairOmission.zeroTag g n root)).width=X' := ly
  have raw := volume g n root a deg sg gV (QR ▸ qY) ux uy sv sw (ha ▸ stepLower vv) (hb ▸ stepLower ww)
    (ha ▸ hstrip) (hb ▸ wstrip) (gv ▸ s0) (gv ▸ s1) (gw ▸ t0) (gw ▸ t1)
    cenx ceny
    (by simpa only [volumeX,ha,X,K,h] using priceL) (by simpa only [volumeY,hb,X',K,h'] using priceR) o o'
  obtain ⟨dl,dr,both,left⟩ := raw
  simp only [volumeX,volumeY,ha,hb] at dl dr both left
  change _ ≤ d₁ at dl
  change _ ≤ d₂ at dr
  have same (u t : ℕ→ℝ) : AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s
      (fun x=>u (value q Q r f v x)*t (value q Q r f w x))=
      FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
        (allowed g n root) (CoefficientCellLaw.tests g n root a u t) := by
    rcases cond with eq|⟨prime,low⟩
    · have rq1 : root.q=1 := by simp only [rq,eq,Nat.cast_one]
      simp only [AuxiliaryFiniteTransfer.ideal,if_pos eq]
      unfold FibreWeights.conditioned FibreWeights.mean
      simp_rw [Set.indicator_of_mem (FifthSourcePairCase.targetAllowed g n root rq1 _),
        FifthChildPointCase.testsAt f v w g root a av bv aw bw rq ev ew h₀ h₁ u t,mul_one]
      rw [sg]
    · letI : Fact q.Prime := ⟨prime⟩
      simp only [AuxiliaryFiniteTransfer.ideal,if_neg prime.ne_one,←sg]
      exact FifthChildAnyModulus.conditionalPlane f (cutoff.trans_le low) s (ad.resolve_left prime.ne_one)
        vv g root a av bv aw bw rq ev ew h₀ h₁ u t
  let S := fun x=>u x*u' x
  have idealB : |AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s S|≤8*(U^2+2)*d₁*d₂ := by
    rw [show S=(fun x=>(test o.ask).read (value q Q r f v x)*(test o'.ask).read (value q Q r f w x)) from rfl,same]
    simpa only [U,P₀,R,d₁,d₂] using both
  have idealL : |AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s u|≤8*(U*(2*R+3)+2)*d₁ := by
    rw [show u=(fun x=>(test o.ask).read (value q Q r f v x)*(fun _ : ℕ=>(1:ℝ)) (value q Q r f w x))
      by funext x;rw [mul_one],same (test o.ask).read (fun _=>1)]
    simpa only [U,P₀,R,d₁] using left
  have small (o : Request (exponent idx rowData N)) (m : ℕ) : |(test o).read m|≤1 := by
    rw [abs_of_nonneg ((test o).unit m).1];exact ((test o).unit m).2
  have one (x) : |S x|≤1 := by
    change |u x*u' x|≤1
    rw [abs_mul]
    exact (mul_le_mul (small o.ask _) (small o'.ask _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have tape := finite n q Q r deg qY (cond.imp_right (fun z=>⟨z.1,cutoff.trans_le z.2⟩)) f s ad
  have fin := tape S one
  have leftfin := tape u (fun x=>small o.ask _)
  have error := precision q qp (guards q qp qY).2.2.1 (exp (-H N)) (by simp)
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have B0 : 0≤IntegerInputScales.B N := pow_nonneg (by linarith only [(Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)]) 3
  have pow1 := rpow_le_one_of_one_le_of_nonpos geo.1 (show -8*IntegerInputScales.B N≤0 by linarith only [B0])
  have err := error.trans (mul_le_of_le_one_right (sq_nonneg _) pow1)
  have ez : (exp (-H N))^2≤d₁*d₂ := by
    rw [pow_two]
    exact mul_le_mul dl dr (exp_pos _).le ((exp_pos _).le.trans dl)
  have ez' : (exp (-H N))^2≤d₁ := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr H0))).trans dl
  refine ⟨dl,dr,fin.1,fin.2.1,?_,?_⟩
  · have tri := abs_sub_le (AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s S)
      (AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s S) 0
    simp only [sub_zero] at tri
    change |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s S|≤_
    nlinarith only [tri,idealB,fin.2.2,err,ez]
  · have tri := abs_sub_le (AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s u)
      (AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s u) 0
    simp only [sub_zero] at tri
    nlinarith only [tri,idealL,leftfin.2.2,err,ez']

end LateAuxiliaryNearTape
#print axioms LateAuxiliaryNearTape.original
