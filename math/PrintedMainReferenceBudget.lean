module

public import PrintedMainDenominatorReference
public import PrintedMainWeightScale

@[expose] public section

/-! Astra 6.2. Normalize by the deterministic weighted denominator sum
and bound the physical envelope across every displayed main internal box. -/
noncomputable section
namespace PrintedMainReferenceBudget

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalMainLocalCount
open OriginalUniformSignedScales PhysicalPointTest FixedContentBand
open AuxiliaryOuterReferences (Site)
open PrintedMainDenominatorReference
open NativeMainIncomingDenominator (edge)
open NativeWeightedPooledCentre NativeWeightedRationalPoints
open scoped Classical BigOperators Topology
set_option maxHeartbeats 7600000
set_option maxRecDepth 19500

def K (ω : ℝ) := 2*AuxiliaryOuterBand.factor ω

theorem factorPos (ω : ℝ) : 0<AuxiliaryOuterBand.factor ω :=
  (exp_pos _).trans_le (le_max_left _ _)

theorem Kpos (ω : ℝ) : 0<K ω := mul_pos (by norm_num) (factorPos ω)

theorem Kone (ω : ℝ) : 1≤K ω := by
  have u : 1≤exp (160*8192+1) := one_le_exp (by norm_num)
  exact u.trans ((le_max_left _ _).trans (le_mul_of_one_le_left (factorPos ω).le (by norm_num)))

def scale {N e q : ℕ} {θ : ℝ} (o : Request (next N e θ)) :=
  NativeWeightedPooledCentre.scale q (M N) (childNumerators q (y N) (M N) (internalWidth N e))
    (childDenominatorsAt q (internalWidth N e)) (weight N e q θ o)

def anchor {N e q : ℕ} {θ : ℝ} (o : Request (next N e θ)) :=
  weight N e q θ o (internalWidth N e)

def normalized {N e q : ℕ} {θ : ℝ} (ω : ℝ) (o : Request (next N e θ)) (b : ℕ) :=
  weight N e q θ o b/(K ω*anchor (q:=q) o)

theorem all (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (e q : ℕ) (θ : ℝ) (o : Mode e (next N e θ) ω ω0),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → 0<ShortScorePhysicalWidth.sigma N →
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let a := scale (q:=q) o.ask
    0<anchor (q:=q) o.ask ∧ 0<a ∧
    m*envelope N q V o.ask≤(K ω)^2*a ∧
    ∀b∈childDenominatorsAt q V,1/(K ω)^2≤normalized (q:=q) ω o.ask b ∧
      |normalized (q:=q) ω o.ask b|≤1 := by
  filter_upwards [MainOuterReferences.original rh grh ω ω0,mask rh grh ω (1/2) ω0 (by norm_num),
    OriginalMainCalibration.outerReference rh grh ω ω0,OriginalMainPhysicalVolume.integerSize,
    MainInternalRational.referenceFloor rh,FifthIncomingPooledBudget.parentDenominatorLower rh,
    MainInternalRational.baseTop.eventually_ge_atTop 32] with N cmp prune floor sizes refFloor many base32
  intro e q θ o elo ehi θp θhi step pr qlo qhi sp V m a
  letI : Fact q.Prime := ⟨pr⟩
  let J := K ω
  let F := AuxiliaryOuterBand.factor ω
  let c := anchor (q:=q) o.ask
  have Jp : 0<J := Kpos ω
  have Fp : 0<F := factorPos ω
  have Mp : 0<M N := (by decide : 0<32).trans_le many.1
  have Vp : 0<V := (by decide : 0<32).trans_le (base32.trans (widthRange elo ehi).1)
  have mv : 0<M N*V := Nat.mul_pos Mp Vp
  have Pk : 1≤2*V^2 := by have z : 0<V^2 := Nat.pow_pos Vp;omega
  have hN (v : Site (M N) V) : v.h≤N :=
    (sizes e v.h 1 θ elo ehi θp θhi step v.pos v.high (by decide) Pk).1
  let make (b : ℕ) (lo : (V:ℝ)/2≤b) (hi : b≤V) : Site (M N) V :=
    ⟨M N*V,b,0,mv,
      (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num : (1:ℝ)≤8)).trans_eq
        (Nat.cast_mul _ _).symm,le_rfl,lo,hi,le_rfl,zero_le_one⟩
  let C:=make V (div_le_self (Nat.cast_nonneg _) (by norm_num)) le_rfl
  let refAt := fun v : Site (M N) V=>PhysicalPointTest.ref o.ask (MainOuterReferences.radius N q v) v.h
  have cc : refAt C≤c := weakMask _ _ _
  have cpower : exp (-(968/1000:ℝ)*H N)≤refAt C :=
    (floor e q C.h C.b θ C.t o elo ehi θp θhi step pr.pos qhi C.pos C.high (hN C)
      C.left C.right C.t0 C.t1).2.1
  have cp : 0<c := ((exp_pos _).trans_le cpower).trans_le cc
  have comparison (v w : Site (M N) V) : refAt w≤F*refAt v :=
    cmp e q θ v w o elo ehi θp θhi step pr.pos qhi (hN v) sp
  have cropped (v : Site (M N) V) :
      weight N e q θ o.ask v.b≤2*ref o.ask ⌊edge N e q v.b⌋₊ v.h := by
    have h := prune e q θ v o elo ehi θp θhi step pr.pos qhi (hN v)
    linarith only [h]
  have edgeC : c≤2*refAt C := by
    change weight N e q θ o.ask C.b≤2*ref o.ask ⌊edge N e q C.b⌋₊ C.h
    exact cropped C
  have uniform (b : ℕ) (hb : b∈childDenominatorsAt q V) :
      c≤J*weight N e q θ o.ask b ∧ weight N e q θ o.ask b≤J*c := by
    have v := (mem_filter.mp hb).1
    have bL : (V:ℝ)/2≤b := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by exact_mod_cast (show V≤b*2 by have d:=(denominatorData v).2.1;omega))
    let U:=make b bL (denominatorLe v)
    have u : refAt U≤weight N e q θ o.ask b := weakMask _ _ _
    have w : weight N e q θ o.ask b≤2*refAt U := cropped U
    exact ⟨edgeC.trans ((mul_le_mul_of_nonneg_left ((comparison U C).trans
      (mul_le_mul_of_nonneg_left u Fp.le)) (by norm_num)).trans_eq (by dsimp only [J,K,F];ring)),
      w.trans ((mul_le_mul_of_nonneg_left ((comparison C U).trans
      (mul_le_mul_of_nonneg_left cc Fp.le)) (by norm_num)).trans_eq (by dsimp only [J,K,F];ring))⟩
  have eb : envelope N q V o.ask≤F*c := by
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact (cpower.trans cc).trans (le_mul_of_one_le_left cp.le
        ((one_le_exp (by norm_num)).trans (le_max_left _ _)))
    · obtain ⟨Q,hQ,hx⟩:=mem_biUnion.mp hx
      obtain ⟨r,hr,hx⟩:=mem_biUnion.mp hx
      obtain ⟨s,_,hx⟩:=mem_biUnion.mp hx
      obtain ⟨v,vm,rfl⟩:=mem_image.mp hx
      let U:=AuxiliaryEnvelopeAtPoint.site (FifthChildAlgebra.pointData s hQ hr vm)
      exact (comparison C U).trans (mul_le_mul_of_nonneg_left cc Fp.le)
  have wl (b : ℕ) (hb : b∈childDenominatorsAt q V) : c/J≤weight N e q θ o.ask b :=
    (div_le_iff₀ Jp).mpr ((uniform b hb).1.trans_eq (mul_comm _ _))
  have al : (c/J)*m≤a :=
    PrintedMainWeightScale.scaleLower pr.pos Mp (div_nonneg cp.le Jp.le) _ wl
  have mp : 0<m := (exp_pos _).trans_le (refFloor e q elo ehi pr qlo qhi)
  have ap : 0<a := (mul_pos (div_pos cp Jp) mp).trans_le al
  have vs : m*envelope N q V o.ask≤J^2*a := by
    have h := mul_le_mul_of_nonneg_left al (sq_nonneg J)
    have eq : J^2*(c/J*m)=m*(J*c) := by field_simp [Jp.ne']
    rw [eq] at h
    have j : F≤J := le_mul_of_one_le_left Fp.le (by norm_num)
    exact (mul_le_mul_of_nonneg_left (eb.trans (mul_le_mul_of_nonneg_right j cp.le)) mp.le).trans h
  refine ⟨cp,ap,vs,?_⟩
  intro b hb
  change 1/J^2≤weight N e q θ o.ask b/(J*c) ∧ |weight N e q θ o.ask b/(J*c)|≤1
  have pc := mul_pos Jp cp
  refine ⟨(le_div_iff₀ pc).mpr ((show (1/J^2)*(J*c)=c/J by field_simp [Jp.ne']).le.trans (wl b hb)),?_⟩
  rw [abs_of_nonneg (div_nonneg ((div_pos cp Jp).le.trans (wl b hb)) pc.le)]
  exact (div_le_one pc).mpr (uniform b hb).2

end PrintedMainReferenceBudget
#print axioms PrintedMainReferenceBudget.all
