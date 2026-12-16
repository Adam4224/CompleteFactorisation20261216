module

public import FifthChildPointCase
public import FifthChildSignedLaw

@[expose] public section

/-! Astra 6.2. Joint observations on actual ranks in the child box,
with one common sampled field and the original admissible root. -/
noncomputable section
namespace FifthChildPairAtSearch
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open BinaryCoefficientLaw PhysicalCoefficientGrid CoefficientPhaseLattice FifthChildPointCase
open FifthSourcePairCase (fixed evaluate)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

def radius (N q Q r : ℕ) (v : ℕ×ℕ) :=
  ShortScorePhysicalWidth.outer N q (FifthSourceUnit.step Q r v).natAbs v.2 ((v.1:ℝ)/v.2)

theorem strip {q y M V Q r : ℕ} {s : ZMod q} {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) :
    (V:ℝ)/2≤v.2 ∧ 0≤(v.1:ℝ)/v.2 ∧ (v.1:ℝ)/v.2≤11/12 := by
  have b := (denominatorData hv.denominator).2.1
  have b' : (V:ℝ)≤2*v.2 := by exact_mod_cast (show V≤2*v.2 by omega)
  have pos : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hv.below)
  have hs : 12*(v.1:ℝ)≤11*v.2 := by exact_mod_cast hv.strip
  exact ⟨by linarith only [b'],div_nonneg (Nat.cast_nonneg _) pos.le,
    (div_le_iff₀ pos).mpr (by linarith only [hs])⟩

theorem period {n q y M V Q r : ℕ} {s : ZMod q} {v w : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (hw : PointData q y M V Q r s w) (vw : v≠w)
    (g : Geometry) (root : Root g n)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ)) :
    (root.k.natAbs:ℝ)/sinAngle g n≤8*(V:ℝ)^2/root.q.natAbs := by
  let k := (root.k.natAbs:ℝ)
  let τ := sinAngle g n
  have angle : τ⁻¹≤8*(V:ℝ)^2/|(sourceDet v w:ℝ)| := by
    dsimp only [τ,sinAngle,PhysicalCoefficientGrid.l,PhysicalCoefficientGrid.l']
    rw [av,bv,aw,bw]; push_cast
    exact angleRange (n:=n) hv hw vw
  have det : sourceDet v w=root.q*root.k := by
    simpa only [PairGeometry.det,sourceDet,av,bv,aw,bw] using root.detEq
  have eq : |(sourceDet v w:ℝ)|=(root.q.natAbs:ℝ)*k := by
    rw [det,Int.cast_mul,abs_mul]
    simp only [k,Nat.cast_natAbs,Int.cast_abs]
  have kp : 0<k := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (kNonzero g n root))
  have qp : 0<(root.q.natAbs:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr root.qpos.ne')
  change k/τ≤_
  calc
    _ = k*τ⁻¹ := div_eq_mul_inv _ _
    _ ≤ k*(8*(V:ℝ)^2/|(sourceDet v w:ℝ)|) := mul_le_mul_of_nonneg_left angle kp.le
    _ = _ := by rw [eq];field_simp [kp.ne',qp.ne'] <;> ring

theorem center : ∀ᶠ N : ℕ in atTop,∀ (n q y Q r : ℕ) (c e : ℕ→ℤ) (s : ZMod q)
    (v : ℕ×ℕ),n+2=mainDegree N → 0<q →
    let M := ShortScorePhysicalWidth.fieldM N
    Q∈fieldPrimes M → r∈offsets M → PointData q y M (childV N) Q r s v →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
    (∀ j,0≤e j ∧ e j≤1) →
    |((FieldIncidences.evaluation (fixed n Q r c e) v:ℤ):ℝ)/(q:ℝ)|≤radius N q Q r v/2 := by
  filter_upwards [FifthBaseCenter.centerAt] with N cent
  intro n q y Q r c e s v deg qp M hQ hr hv anchor digits bits
  have height := hv.heightLower
  have as : (FifthSourceUnit.step Q r v).natAbs=2*FifthSourceIdealPair.rationalHeight Q r v := by
    rw [stepHeight hv,Int.natAbs_mul];rfl
  have bv := denominatorLe hv.denominator
  have mb : M*v.2≤8*(FifthSourceUnit.step Q r v).natAbs := by
    rw [as];have b := Nat.mul_le_mul_left M bv;omega
  have lo := (fieldPrimeData hQ).2.1
  rw [evaluate,deg]
  exact cent Q r v.1 v.2 q _ c e (fieldPrimeData hQ).1.pos (by omega) (fieldPrimeData hQ).2.2
    (offsetLt hQ hr).le qp ((Nat.zero_le _).trans_lt hv.below) hv.below.le mb anchor digits bits

set_option maxRecDepth 40000 in
theorem ideal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀(n q y Q r : ℕ) [Fact q.Prime] (c e : ℕ→ℤ),n+2=mainDegree N →
    let M := ShortScorePhysicalWidth.fieldM N
    let V := childV N
    2<q → V<q → q≤childY N → V≤3*M/4 → Q∈fieldPrimes M → r∈offsets M →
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
  intro n q y Q r fact c e deg M V q2 qv qY VM hQ hr rough anchor digits bits f fan bin mon fd s hs v w hv hw ne E mean A B x y' o u t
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
  obtain ⟨root,a,rq,ev,ew,h₁,h₂,_⟩ := commonRootInput f q2 qv s hs vv ww g left right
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
  have changeMean (l b : ℕ→ℝ) := conditionalPlane f q2 qv s hs vv g root a av bv aw bw rq ev ew h₁ h₂ l b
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
end FifthChildPairAtSearch
#print axioms FifthChildPairAtSearch.ideal
