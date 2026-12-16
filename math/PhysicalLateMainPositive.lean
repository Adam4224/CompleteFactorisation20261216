module

public import PhysicalLateMainPair
public import PhysicalLateMainNearBounds
public import OriginalMainVolumeBudget

@[expose] public section

/-! Astra 6.2. Joint and marginal upper bounds for every distinct pair on the original late main tape, including nearly parallel pairs. -/
noncomputable section
namespace PhysicalLateMainPositive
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
    ∀o o' : Mode (sourceExponent k N i) (childExponent k N i) ω ω0,
    let X:=pointRadius k N q Q r v
    let X':=pointRadius k N q Q r w
    let h:=(FifthSourceUnit.step Q r v).natAbs
    let h':=(FifthSourceUnit.step Q r w).natAbs
    let d:=ref o.ask ⌊X⌋₊ h
    let d':=ref o'.ask ⌊X'⌋₊ h'
    let f:=base.form Q r
    let u:=fun c=>(test o.ask).read (value q Q r f v c)
    let u':=fun c=>(test o'.ask).read (value q Q r f w c)
    let R:=(N.size:ℝ)
    let U:=(2*R+3)*(5*(D N)^(300000:ℝ)+1)+1
    exp (-H N)≤d ∧ exp (-H N)≤d' ∧
    |PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N (sigma k N) f s (fun c=>u c*u' c)|≤(8*(U^2+2)+1)*d*d' ∧
    |PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N (sigma k N) f s u|≤(8*(U*(2*R+3)+2)+1)*d:=by
  have raw:=PhysicalPairedPositive.positivePair rh grh (profile k i) (PhysicalLateMainCalibration.actual rh grh late i)
    (PhysicalLateMainNearBounds.actual rh grh late i) ω ω0
  filter_upwards [raw,PhysicalLateMainPair.ready late,PhysicalLateMainLaw.original late,NativeLateMainRootTape.legalRoot late,
    timeTop.eventually_ge_atTop 0,geometry] with N volume prepared finite roots H0 geo
  intro n q y Q r deg kind qc hQ hr rough B₂ irr mon bd base s adm v w pv pw ne o o' X X' h h' d d' f u u' R U
  obtain ⟨g,root,a,l,l',draw,wide,rq,ev,ew,hv,hw,sv,sw⟩:=prepared i n q y Q r deg kind qc hQ hr rough irr mon bd base s adm v w pv pw ne
  have av : g.a=(v.1:ℤ):=congrArg Prod.fst l
  have bv : g.b=(v.2:ℤ):=congrArg Prod.snd l
  have aw : g.A=(w.1:ℤ):=congrArg Prod.fst l'
  have bw : g.B=(w.2:ℤ):=congrArg Prod.snd l'
  have qr : root.q.natAbs=q:=by rw [rq];rfl
  have out:=volume g n root a deg draw wide (qr ▸ qc) sv.cop sw.cop sv.bLow sw.bLow sv.hLow sw.hLow
    sv.hHigh sw.hHigh sv.left sv.right sw.left sw.right sv.center sw.center sv.charge sw.charge o o'
  obtain ⟨dl,dr,both,left⟩:=out
  have lx:=sv.radius
  have ly:=sw.radius
  have hx : a.h.natAbs=h:=congrArg Int.natAbs hv
  have hy : a.h'.natAbs=h':=congrArg Int.natAbs hw
  simp only [lx,ly,hx,hy] at dl dr both left
  have cond:=PhysicalLateMainLaw.primeOrOne kind (fun p=>(roots p).1)
  have same (l t : ℕ→ℝ) :
      PhysicalLateMainLaw.ideal (Q:=Q) (a:=r) (sigma k N) f s (fun c=>l (value q Q r f v c)*t (value q Q r f w c))=
      FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root) (CoefficientCellLaw.tests g n root a l t):=by
    rw [←draw];exact PhysicalLateMainLaw.plane f s pv g root a av bv aw bw rq ev ew hv hw cond adm l t
  let Z:=fun c=>u c*u' c
  have idealB : |PhysicalLateMainLaw.ideal (Q:=Q) (a:=r) (sigma k N) f s Z|≤8*(U^2+2)*d*d':=by
    change |PhysicalLateMainLaw.ideal (Q:=Q) (a:=r) (sigma k N) f s (fun c=>(test o.ask).read (value q Q r f v c)*(test o'.ask).read (value q Q r f w c))|≤_
    rw [same];exact both
  have idealL : |PhysicalLateMainLaw.ideal (Q:=Q) (a:=r) (sigma k N) f s u|≤8*(U*(2*R+3)+2)*d:=by
    rw [show u=(fun c=>(test o.ask).read (value q Q r f v c)*(fun _ : ℕ=>(1:ℝ)) (value q Q r f w c)) by funext c;rw [mul_one],same (test o.ask).read (fun _=>1)]
    exact left
  have small (o : Request (childExponent k N i)) (m : ℕ) : |(test o).read m|≤1:=by
    rw [abs_of_nonneg ((test o).unit m).1];exact ((test o).unit m).2
  have one (c) : |Z c|≤1:=by
    change |u c*u' c|≤1;rw [abs_mul]
    exact (mul_le_mul (small o.ask _) (small o'.ask _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have B0 : 0≤IntegerInputScales.B N := pow_nonneg (by linarith only [(Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)]) 3
  have power1:=rpow_le_one_of_one_le_of_nonpos geo.1 (show -8*B N≤0 by linarith only [B0])
  have err:=mul_le_of_le_one_right (sq_nonneg (exp (-H N))) power1
  have ez : (exp (-H N))^2≤d*d':=by rw [pow_two];exact mul_le_mul dl dr (exp_pos _).le ((exp_pos _).le.trans dl)
  have ez' : (exp (-H N))^2≤d:=by
    rw [pow_two];exact (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr H0))).trans dl
  have tape:=finite n q Q r deg kind f s adm
  have fin:=tape Z one
  have leftfin:=tape u (fun c=>small o.ask _)
  refine ⟨dl,dr,?_,?_⟩
  · have tri:=abs_sub_le (PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N (sigma k N) f s Z)
        (PhysicalLateMainLaw.ideal (Q:=Q) (a:=r) (sigma k N) f s Z) 0
    simp only [sub_zero] at tri
    change |PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N (sigma k N) f s Z|≤_
    nlinarith only [tri,idealB,fin,err,ez]
  · have tri:=abs_sub_le (PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N (sigma k N) f s u)
        (PhysicalLateMainLaw.ideal (Q:=Q) (a:=r) (sigma k N) f s u) 0
    simp only [sub_zero] at tri
    nlinarith only [tri,idealL,leftfin,err,ez']
end PhysicalLateMainPositive
#print axioms PhysicalLateMainPositive.original
