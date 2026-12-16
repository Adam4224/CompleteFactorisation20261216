module

public import NativeLateMainRootTape
public import PhysicalPointPair

@[expose] public section

/-! Astra 6.2. The actual rounded main degree and coefficient precision, with either the complete unmarked draw or the original root mark. -/
noncomputable section
namespace PhysicalLateMainLaw
open Filter Real IntegerInputScales FifthIncoming FifthWindowCase
open NativeLateMainSchedule NativeLateMainIncoming
open scoped Classical Topology
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000

def Kind (k N q : ℕ) : Prop:=q=1 ∨ ∃p : Incoming k N,p.val=q

theorem primeOrOne {k N q : ℕ} (g : Kind k N q) (odd : ∀p : Incoming k N,2<p.val) :
    q=1 ∨ q.Prime ∧ 2<q:=by
  rcases g with h|⟨p,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨(incomingData p).1,odd p⟩

def finite {n q Q a : ℕ} (N σ : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (F : (Fin (n+2)→ℤ)→ℝ) : ℝ:=
  if q=1 then DyadicCoefficientDraw.tape σ N.size (n+2) (DyadicSearchLaw.completed F)
  else OriginalSignedRootTape.finiteMean N.size σ (FifthChildRootLaw.event (Q:=Q) (r:=a) f s) F

def ideal {n q Q a : ℕ} (σ : ℝ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) (F : (Fin (n+2)→ℤ)→ℝ) : ℝ:=
  if q=1 then FibreWeights.mean (CoefficientLaw.raw σ) F
  else FibreWeights.conditioned (CoefficientLaw.raw σ) id (FifthChildRootLaw.event (Q:=Q) (r:=a) f s) F

theorem original {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(n q Q a : ℕ),n+2=mainDegree N → Kind k N q →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),(q=1 ∨ admissible q Q a s) →
    ∀F : (Fin (n+2)→ℤ)→ℝ,(∀x,|F x|≤1) →
    |finite (Q:=Q) (a:=a) N (sigma k N) f s F-ideal (Q:=Q) (a:=a) (sigma k N) f s F|≤
      (exp (-H N))^2*(D N)^(-8*B N):=by
  filter_upwards [NativeLateMainRootTape.finite late,NativeLateMainRootTape.legalRoot late,
    FifthOwnSeparated.coefficientPrices,OriginalSignedRootTape.precisionRate 1 zero_le_one] with N rooted legal sizes price
  intro n q Q a deg kind f s adm F small
  have dn : n+2≤N.size:=by rw [deg];omega
  have sp:=NativeLateMainRootTape.sigmaPos k sizes.1
  have lim (q : ℕ) (qp : 0<q) (cap : q≤2^N.size) :
      16*(q:ℝ)*exp (-(N.size:ℝ)^10)≤(exp (-H N))^2*(D N)^(-8*B N):=
    price q qp cap _ (by simp)
  rcases kind with eq|⟨q',rfl⟩
  · simp only [finite,ideal,if_pos eq]
    have a:=DyadicSearchLaw.originalSigned N.size (sigma k N) (n+2) sizes.1 sp dn F small
    have b:=lim 1 (by decide) (Nat.pow_pos (by decide))
    simp only [Nat.cast_one,mul_one] at b
    exact a.trans ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤16) (exp_pos _).le).trans b)
  · have pr:=(incomingData q').1
    simp only [finite,ideal,if_neg pr.ne_one]
    exact (rooted n deg q' sizes.1 Q a f s (adm.resolve_left pr.ne_one) F small).2.2.trans
      (lim q'.val pr.pos (legal q').2.1)

theorem plane {n q y M V Q r : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q) {v w : ℕ×ℕ}
    (pv : FifthChildAlgebra.PointData q y M V Q r s v) (g : BinaryCoefficientLaw.Geometry)
    (root : CoefficientPhaseLattice.Root g n) (a : PhysicalCoefficientGrid.Input g n root)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (rq : root.q=(q:ℤ)) (ev : a.F=FieldIncidences.evaluation f v) (ew : a.F'=FieldIncidences.evaluation f w)
    (hv : a.h=FifthSourceUnit.step Q r v) (hw : a.h'=FifthSourceUnit.step Q r w)
    (cond : q=1 ∨ q.Prime ∧ 2<q) (hs : q=1 ∨ admissible q Q r s) (u t : ℕ→ℝ) :
    ideal (Q:=Q) (a:=r) g.σ f s (fun c=>u (FifthChildPointCase.value q Q r f v c)*t (FifthChildPointCase.value q Q r f w c))=
      FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
        (CoefficientPhaseLattice.allowed g n root) (CoefficientCellLaw.tests g n root a u t):=by
  rcases cond with eq|⟨pr,odd⟩
  · have rq1 : root.q=1:=by simp only [rq,eq,Nat.cast_one]
    simp only [ideal,if_pos eq]
    unfold FibreWeights.conditioned FibreWeights.mean
    simp_rw [Set.indicator_of_mem (FifthSourcePairCase.targetAllowed g n root rq1 _),
      FifthChildPointCase.testsAt f v w g root a av bv aw bw rq ev ew hv hw u t,mul_one]
  · letI : Fact q.Prime:=⟨pr⟩
    simp only [ideal,if_neg pr.ne_one]
    exact FifthChildAnyModulus.conditionalPlane f odd s (hs.resolve_left pr.ne_one) pv g root a av bv aw bw rq ev ew hv hw u t

end PhysicalLateMainLaw
#print axioms PhysicalLateMainLaw.original
#print axioms PhysicalLateMainLaw.plane
