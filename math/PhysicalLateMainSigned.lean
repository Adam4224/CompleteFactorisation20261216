module

public import PhysicalLateMainPair
public import PhysicalLateMainCalibration
public import OriginalMainVolumeBudget

@[expose] public section

/-! Astra 6.2. Signed two-site cancellation on the completed bounded main tape for each late schedule, with the actual prime root weight. -/
noncomputable section
namespace PhysicalLateMainSigned
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open FifthOwnRationalPopulation (fieldHeight timeTop)
open NativeLateMainSchedule
open NativeLateMainGeometry (sourceExponent childExponent)
open NativeLateMainDenominator (pointRadius)
open FifthChildPointCase (value)
open FifthIncomingPublic (BaseFamily)
open OriginalMainRootedResidual (residual)
open PhysicalLateMainSourceBounds (profile)
open scoped Classical Topology
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) (i : Fin 5)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q y Q r : ℕ),n+2=mainDegree N → PhysicalLateMainLaw.Kind k N q → q≤childCeiling k N i →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) → (∀p : ℕ,p.Prime → p≤y → ¬p∣N) →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight N) B₂) (s : ZMod q),(q=1 ∨ admissible q Q r s) →
    ∀v w : ℕ×ℕ,PointData q y (fieldHeight N) (sourceWidth k N i) Q r s v →
    PointData q y (fieldHeight N) (sourceWidth k N i) Q r s w → v≠w →
    1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
    ∀o o' : Mode (sourceExponent k N i) (childExponent k N i) ω ω0,
    let X:=pointRadius k N q Q r v
    let X':=pointRadius k N q Q r w
    let h:=(FifthSourceUnit.step Q r v).natAbs
    let h':=(FifthSourceUnit.step Q r w).natAbs
    let d:=ref o.ask ⌊X⌋₊ h
    let d':=ref o'.ask ⌊X'⌋₊ h'
    let u:=residual N h o.ask X
    let u':=residual N h' o'.ask X'
    let f:=base.form Q r
    let S:=fun c=>u (value q Q r f v c)*u' (value q Q r f w c)
    exp (-(968/1000:ℝ)*H N)≤d ∧ exp (-(968/1000:ℝ)*H N)≤d' ∧
    (∀m,|u m|≤1 ∧ |u' m|≤1) ∧ |PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N (sigma k N) f s S|≤
      d*d'*((D N)^(-8*B N+800001)+(D N)^(-8*B N)):=by
  obtain ⟨C,C0,raw⟩:=PhysicalPairedVolume.complete rh grh (profile k i) (PhysicalLateMainCalibration.actual rh grh late i) ω ω0
  filter_upwards [raw,OriginalMainVolumeBudget.normalize C C0,PhysicalLateMainPair.ready late,
    PhysicalLateMainLaw.original late,NativeLateMainRootTape.legalRoot late,PhysicalLateMainMargins.integers late,
    timeTop.eventually_ge_atTop 0,geometry] with N volume budget prepared finite roots bounds H0 geo
  intro n q y Q r deg kind qc hQ hr rough B₂ irr mon bd base s adm v w pv pw ne gap o o' X X' h h' d d' u u' f S
  obtain ⟨g,root,a,l,l',draw,wide,rq,ev,ew,hv,hw,sv,sw⟩:=prepared i n q y Q r deg kind qc hQ hr rough irr mon bd base s adm v w pv pw ne
  have av : g.a=(v.1:ℤ):=congrArg Prod.fst l
  have bv : g.b=(v.2:ℤ):=congrArg Prod.snd l
  have aw : g.A=(w.1:ℤ):=congrArg Prod.fst l'
  have bw : g.B=(w.2:ℤ):=congrArg Prod.snd l'
  have qr : root.q.natAbs=q:=by rw [rq];rfl
  let form:=FifthSourceUnit.fixedField g root a f Q r v w l l' ev ew hv hw
  have sep : 1/(ShortDescent.angleBins N:ℝ)≤|(g.A:ℝ)/g.B-(g.a:ℝ)/g.b|:=by simpa only [av,bv,aw,bw,Int.cast_natCast] using gap
  have out:=volume g n root a form deg draw wide (qr ▸ qc) sv.cop sw.cop sv.bLow sw.bLow sv.hLow sw.hLow
    sv.hHigh sw.hHigh sv.left sv.right sw.left sw.right sep sv.center sw.center sv.charge sw.charge o o'
  obtain ⟨G,G',GX,GX',Gr,Gr',GJ,GJ',dL,dR,_,_,unit,estimate⟩:=out
  have lx:=sv.radius
  have ly:=sw.radius
  have hx : a.h.natAbs=h:=congrArg Int.natAbs hv
  have hy : a.h'.natAbs=h':=congrArg Int.natAbs hw
  simp only [lx,ly,hx,hy,GX,GX',Gr,Gr',GJ,GJ'] at dL dR unit estimate
  have one : ∀m,|u m|≤1 ∧ |u' m|≤1:=unit
  have cond:=PhysicalLateMainLaw.primeOrOne kind (fun p=>(roots p).1)
  have plane:=PhysicalLateMainLaw.plane f s pv g root a av bv aw bw rq ev ew hv hw cond adm u u'
  let μ:=PhysicalLateMainLaw.ideal (Q:=Q) (a:=r) (sigma k N) f s S
  have same : μ=FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root) (CoefficientCellLaw.tests g n root a u u'):=by
    change PhysicalLateMainLaw.ideal (Q:=Q) (a:=r) (sigma k N) f s S=_
    rw [←draw];exact plane
  have model : |μ|≤74*(SignedPhysicalPlane.bound o.ask N ⌊X⌋₊ h C (power 2048) (32*257*L N)*
        SignedPhysicalPlane.bound o'.ask N ⌊X'⌋₊ h' C (power 2048) (32*257*L N))*(D N)^(-8*B N)+3*exp (-(100*H N)):=by
    rw [same];exact estimate
  have eH : exp (-H N)≤exp (-(968/1000:ℝ)*H N):=exp_le_exp.mpr (by linarith only [H0])
  have kfit : 1≤2*(sourceWidth k N i)^2:=Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hN:= (bounds i h 1 1 (Int.natAbs_pos.mpr (stepPositive pv).ne') (stepBound pv) (by decide) kfit (by decide) (Nat.pow_pos (by decide))).1
  have hN':= (bounds i h' 1 1 (Int.natAbs_pos.mpr (stepPositive pw).ne') (stepBound pw) (by decide) kfit (by decide) (Nat.pow_pos (by decide))).1
  have est:=budget _ _ ⌊X⌋₊ ⌊X'⌋₊ h h' o.ask o'.ask μ hN hN' (eH.trans dL) (eH.trans dR) model
  have oneS (x) : |S x|≤1:=by
    change |u _*u' _|≤1
    rw [abs_mul];exact (mul_le_mul (one _).1 (one _).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have err:=finite n q Q r deg kind f s adm S oneS
  have small : (exp (-H N))^2≤d*d':=by
    rw [pow_two];exact mul_le_mul (eH.trans dL) (eH.trans dR) (exp_pos _).le ((exp_pos _).le.trans dL)
  have tr:=abs_sub_le (PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N (sigma k N) f s S) μ 0
  simp only [sub_zero] at tr
  refine ⟨dL,dR,one,?_⟩
  rw [mul_add]
  exact tr.trans (add_le_add (err.trans (mul_le_mul_of_nonneg_right small (rpow_nonneg (zero_le_one.trans geo.1) _))) est |>.trans_eq (add_comm _ _))

end PhysicalLateMainSigned
#print axioms PhysicalLateMainSigned.original
