module

public import NativeLateMainProxyMoment
public import NativeLateMainProspective
public import NativeMainEarlyIncomingProxy
import all FifthIncomingPublic
import all NativeMainEarlyIncomingProxy

@[expose] public section

/-! Astra 6.2. The growing proxy estimate and its square on the actual
marked late-main rational octave, with all empty boxes retained. -/
noncomputable section
namespace NativeLateMainProxyAll

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards sigma)
open NativeLateMainIncoming NativeLateMainRootTape NativeLateMainGeometry
open NativeLateMainProjection
open NativeLateMainProxyMoment (proxy density)
open FifthOwnRationalPopulation (fieldHeight mesh meshRanges)
open FifthIncomingNormalization (M y)
open FifthIncomingPublic (BaseFamily markedMean)
open OriginalSignedRootTape (finiteMean finiteMass)
open OriginalMainProxyConcentration (order error)
open NativeWeightedPooledCentre (primeBias)
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open scoped Classical BigOperators Topology
open private markov from NativeMainEarlyIncomingProxy
open NativeMainEarlyIncomingProxy (fails prices)
open private markedMono markedScale markedAdd from FifthIncomingPublic
set_option maxRecDepth 22000
set_option maxHeartbeats 9600000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem conditionalOnMarks {k N n q : ℕ} [Fact q.Prime]
    (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (T : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ)
    (G : ℕ→ℕ→ZMod q→ℝ) 
    (h : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t,admissible q Q r t →
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
      let σ := sigma k N
      0<finiteMass N.size σ E ∧ (q:ℝ)*finiteMass N.size σ E≤3 ∧ finiteMean N.size σ E (T Q r t)≤G Q r t) :
    markedMean (originalSampler k N large) (M N) f
      (fun Q r t xs=>T Q r t (PhysicalFiniteSampler.decode (n+2) xs))≤
      markedMean (originalSampler k N large) (M N) f (fun Q r t _=>G Q r t) := by
  let E := fun Q r (t : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
  let σ := sigma k N
  rw [publicTape large f T,
    ←OriginalMainLocalCount.sameTape E T (fun Q hQ r hr t ht=>(h Q hQ r hr t ht).1),
    NativeLateMainMark.projection large f G]
  apply FifthChildRationalGrid.markedMono
  intro Q hQ r hr t ht
  have h := h Q hQ r hr t ht
  change ((q:ℝ)*finiteMass N.size σ (E Q r t))*finiteMean N.size σ (E Q r t) (T Q r t)≤_
  exact mul_le_mul_of_nonneg_left h.2.2 (mul_nonneg (Nat.cast_nonneg q) h.1.le)
def proxySum {n : ℕ} (k N : ℕ) (i : Fin 5) (s q Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) : ℝ :=
  ∑v∈points k N i s q Q r t,proxy k N q Q r (.ordinary : PhysicalPointTest.Request (childExponent k N i)) f v x

def tail {n : ℕ} (k N : ℕ) (i : Fin 5) (s q Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) : ℝ :=
  fails (densitySum k N i s q Q r t) (proxySum k N i s q Q r t f x)

theorem conditional {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀(n : ℕ),n+2=mainDegree N →
      ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂),
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,admissible q.val Q r t →
      let f := base.form Q r
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f t
      let σ := sigma k N
      let siteD := densitySum k N i s q.val Q r t
      let U := proxySum k N i s q.val Q r t f
      0<finiteMass N.size σ E ∧ (q.val:ℝ)*finiteMass N.size σ E≤3 ∧
      finiteMean N.size σ E (tail k N i s q.val Q r t f)≤2*(D N)^(-7*B N) ∧
      finiteMean N.size σ E (fun x=>(U x-siteD)^2)≤2*(error N)^2*siteD^2 := by
  have all := (eventually_all_finset (univ : Finset (Fin 5))).mpr
    (fun i _ => NativeLateMainProxyMoment.rooted late i rh grh 1 zero_lt_one)
  filter_upwards [all,actualGuards late,prices,FifthOwnSeparated.coefficientPrices,
    IntegerInputScales.schedule 2,geometry] with N moment guard prices size sched geo
  intro i s hs n deg q hq B₂ base Q hQ r hr t ht f E σ S U
  let o : OriginalMainCalibration.Mode (sourceExponent k N i) (childExponent k N i) 1 zero_lt_one := .ordinary
  let R := points k N i s q.val Q r t
  have active (v : ℕ×ℕ) (hv : v∈R) :
      FifthChildAlgebra.PointData q.val (2*lowEdge s) (M N) (sourceWidth k N i) Q r t v :=
    FifthChildAlgebra.pointData t hQ hr
      (MainRoutedMarked.sourceSubset (guard i s hs).tagAboveSmooth hQ hr t hv)
  have jge : 2≤order N := by
    have h : 1000*B N≤(order N:ℝ) := Nat.le_ceil _
    exact_mod_cast (show (2:ℝ)≤order N by linarith only [h,sched.2.2.2.2.1])
  have tape j (jle : j≤order N) :=
    moment i (mem_univ _) n (2*lowEdge s) Q r deg q hq hQ hr B₂ base t ht o j jle R active
  obtain ⟨ep,upper,square⟩ := tape 2 jge
  by_cases h : R.Nonempty
  · have sv : 0<S := (square h).1
    have sq : finiteMean N.size σ E (fun x=>|U x/S-1|^2)≤2*(error N)^2 := (square h).2
    have tip : finiteMean N.size σ E (fun x=>|U x/S-1|^order N)≤2*(error N)^order N :=
      ((tape (order N) le_rfl).2.2 h).2
    have h := markov E ((by decide : 0<64).trans_le size.1) (sigmaPos k size.1) ep.le S sv U _ tip
    exact ⟨ep,upper,h.trans prices,NativeRoutedMomentTools.scaleSquare E S sv U _ sq⟩
  · have hz : R=∅ := not_nonempty_iff_eq_empty.mp h
    have z : S=0 := by change (∑v∈R,_)=0;rw [hz,sum_empty]
    have u (x : Fin (n+2)→ℤ) : U x=0 := by change (∑v∈R,_)=0;rw [hz,sum_empty]
    have e : tail k N i s q.val Q r t f=(fun _=>0) := by
      funext x
      change fails S (U x)=_
      simp [z,u,fails]
    refine ⟨ep,upper,?_,?_⟩
    · rw [e,OriginalUniformBandMix.rootMeanConst E ep]
      exact mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
    · simp only [z,u,sub_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
      rw [OriginalUniformBandMix.rootMeanConst E ep]

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀ n,n+2=mainDegree N →
      ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let u := originalSampler k N large
      let ν := markedMean u (M N) base.form (q:=q.val)
      let c := scale k N i s q.val
      ν (fun Q r t xs=>tail k N i s q.val Q r t (base.form Q r) (PhysicalFiniteSampler.decode (n+2) xs))≤
        6*(D N)^(-7*B N) ∧
      ν (fun Q r t xs=>(proxySum k N i s q.val Q r t (base.form Q r) (PhysicalFiniteSampler.decode (n+2) xs)-
        densitySum k N i s q.val Q r t)^2)≤4848*(error N)^2*c^2 := by
  filter_upwards [conditional late rh grh,NativeLateMainProspective.rawEnergy late rh grh,
    NativeLateMainMark.original late rh,actualGuards late,meshRanges,geometry] with
    N localProof energy measure geom meshInfo geo
  intro i s hs n deg req hq B₂ base large u ν c
  let q := req.val
  letI : Fact q.Prime := ⟨(incomingData req).1⟩
  let η := (D N)^(-7*B N)
  let R := fun Q r (t : ZMod q)=>densitySum k N i s q Q r t
  let T := fun Q r (t : ZMod q)=>tail k N i s q Q r t (base.form Q r)
  let U := fun Q r (t : ZMod q) x=>proxySum k N i s q Q r t (base.form Q r) x
  let one := fun (_ _ : ℕ) (_ : ZMod q) (_ : List (Option ℤ)) => (1:ℝ)
  let δ := reserve N
  let J := (mesh N:ℝ)
  have cp := (energy i s hs req hq n deg large base.form).1
  have mass := (measure n deg req large base.form).2.1
  have mass' : ν one≤3 := mass
  have weight : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have tailBound := conditionalOnMarks (k:=k) (q:=q) large base.form T (fun _ _ _=>2*η)
    (fun Q hQ r hr t ht=>by
      obtain ⟨ep,up,tail,_⟩ := localProof i s hs n deg req hq base Q hQ r hr t ht
      exact ⟨ep,up,tail⟩)
  have tai : ν (fun Q r t _=>2*η)≤6*η := by
    have id : (fun (_ _ : ℕ) (_ : ZMod q) (_ : List (Option ℤ))=>2*η)=
        fun Q r t xs=>(2*η)*one Q r t xs := by funext; simp [one]
    rw [id]
    change markedMean u (M N) base.form _≤_
    rw [markedScale]
    exact (mul_le_mul_of_nonneg_left mass' (mul_nonneg (by norm_num) weight)).trans_eq (by ring)
  refine ⟨tailBound.trans tai,?_⟩
  have square := conditionalOnMarks (k:=k) (q:=q) large base.form (fun Q r t x=>(U Q r t x-R Q r t)^2)
    (fun Q r t=>2*(error N)^2*(R Q r t)^2)
    (fun Q hQ r hr t ht=>by
      obtain ⟨ep,up,_,sq⟩ := localProof i s hs n deg req hq base Q hQ r hr t ht
      exact ⟨ep,up,sq⟩)
  let A := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>(densityGap k N i s q Q r t)^2
  let B := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>(R Q r t)^2
  have p := markedMono u (M N) base.form B (fun Q r t xs=>2*A Q r t xs+(8*c^2)*one Q r t xs)
    (fun Q hQ r _ t _ _=>by
      dsimp only [A,B,one,R,densityGap,c]
      let b := primeBias (M N) Q
      have bb := NativeJointRoutedBound.bias (geom i s hs).fieldLarge hQ
      have b0 : 0≤b := zero_le_one.trans bb.1
      have b2 : b≤2 := bb.2
      let c := scale k N i s q
      let g := densitySum k N i s q Q r t
      have t := pow_le_pow_left₀ (mul_nonneg cp.le b0) (mul_le_mul_of_nonneg_left b2 cp.le) 2
      change g^2≤2*(g-c*b)^2+8*c^2*1
      nlinarith only [t,sq_nonneg (g-2*(c*b))])
  rw [markedAdd,markedScale,markedScale] at p
  have a := (energy i s hs req hq n deg large base.form).2
  have DJ : 1/J^2≤1 := by
    have J1 : 1≤J := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshInfo.1)
    exact (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le J1))).mpr (by nlinarith only [le_self_pow₀ J1 (by decide : (2:ℕ)≠0),J1])
  have jr : 1152/J^2≤1152 := by
    have h := mul_le_mul_of_nonneg_left DJ (by norm_num : (0:ℝ)≤1152)
    simpa only [mul_one_div,mul_one] using h
  have dr : δ^2≤1 := by
    have h := rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)
    have h0 := rpow_nonneg (zero_le_one.trans geo.1) (-(1/4:ℝ))
    have p : 0≤δ ∧ δ≤1 := by dsimp only [δ,reserve,OriginalScalarScoreTypical.delta];constructor <;> linarith only [h,h0]
    exact (pow_le_pow_left₀ p.1 p.2 2).trans_eq (by norm_num)
  have cmp : 1152/J^2+48*δ^2≤1200 := by linarith only [jr,dr]
  have a' := a.trans (mul_le_mul_of_nonneg_right cmp (sq_nonneg c))
  have b' := mul_le_mul_of_nonneg_left mass' (mul_nonneg (by norm_num : (0:ℝ)≤8) (sq_nonneg c))
  have sum := p.trans (add_le_add (mul_le_mul_of_nonneg_left a' (by norm_num)) b')
  have total : ν B≤2424*c^2 := sum.trans_eq (by ring)
  have f0 : 0≤2*(error N)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  change _≤markedMean u (M N) base.form (fun Q r t xs=>2*(error N)^2*B Q r t xs) at square
  rw [markedScale] at square
  exact square.trans ((mul_le_mul_of_nonneg_left total f0).trans_eq (by ring))

end NativeLateMainProxyAll
