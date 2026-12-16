module

public import PhysicalCrtGuardTransfer
public import OriginalSignedRootTape
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. Relative root masses for the actual finite coefficient tape,
at every compatible root in the printed main cutoff range. -/
noncomputable section
namespace SamplingPrimeRootFlat

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation CompatibleFiniteRoots GaussianFibres
open OriginalSignedRootTape
open private slotOverhead from OriginalPhysicalSetupPool
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2300000

theorem gaussian {ι : Type*} [Fintype ι] {d σ : ℕ} (g : System ι d)
    (sp : 0<σ) (flat : 2≤(σ:ℝ)/g.modulus) {r : ℝ} (r0 : 0≤r)
    (width : r+log (1024*((d:ℝ)+1))≤Real.pi*((σ:ℝ)/g.modulus)^2) :
    |(g.index:ℝ)*mass σ g.event-1|≤exp (-r)/16 := by
  have s1 : (1:ℝ)≤σ := Nat.one_le_cast.mpr sp
  let s := (σ:ℝ)/g.modulus
  have s2 : 2≤s := flat
  have s0 : 0<s := by linarith only [s2]
  let ε := thetaError s
  have ε0 : 0≤ε := thetaErrorNonneg s0
  have ε1 : ε<1 := ((thetaErrorAntitone (by norm_num : (0:ℝ)<2) s2).trans
    GaussianContent.flatTwo).trans_lt (by norm_num)
  let b := ((1+ε)/(1-ε))^d
  have charge : b-1≤exp (-r)/16 := by
    simpa only [b,ε,div_pow] using GaussianErrorPrices.tilted d s r s0 r0 width
  have base : 1≤(1+ε)/(1-ε) := (le_div_iff₀ (sub_pos.mpr ε1)).mpr (by linarith only [ε0])
  have b1 : 1≤b := one_le_pow₀ (n := _) base
  have invlo : 1-(b-1)≤b⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ (zero_lt_one.trans_le b1)).mpr
    nlinarith only [sq_nonneg (b-1)]
  have part := RootLikelihood.systemProbability g.modPos σ (Nat.cast_pos.mpr sp) ε1 g.solutions g.index g.count
  have dp := ResidueVectorMass.selected s1 g.solutions
  have eq (c : Fin d → ℤ) : g.event.indicator (fun _ => (1:ℝ)) c =
      (g.solutions:Set (Fin d→ZMod g.modulus)).indicator (fun _ => (1:ℝ))
        (ResidueVectorMass.residues g.modulus c) := rfl
  have identify : mass σ g.event = ∑ v ∈ g.solutions, ∏ j, RootLikelihood.probability σ (v j) := by
    unfold mass FibreWeights.mean
    simp only [eq,VectorCoefficientLaw.normalization s1 d]
    exact dp
  dsimp only at part
  rw [←identify] at part
  have lower : b⁻¹≤(g.index:ℝ)*mass σ g.event := by
    simpa only [b,ε,←inv_pow,inv_div] using part.1
  have upper : (g.index:ℝ)*mass σ g.event≤b := part.2
  rw [abs_le]
  constructor <;> linarith only [invlo.trans lower,upper,charge]

theorem finite {ι : Type*} [Fintype ι] {d σ j : ℕ} (g : System ι d)
    (jl : 64≤j) (sp : 0<σ) (dj : d≤j) (flat : 2≤(σ:ℝ)/g.modulus) {r : ℝ} (r0 : 0≤r)
    (width : r+log (1024*((d:ℝ)+1))≤Real.pi*((σ:ℝ)/g.modulus)^2) :
    |(g.index:ℝ)*finiteMass j σ g.event-1|≤exp (-r)/16+
      2*(g.index:ℝ)*exp (-(j:ℝ)^10) := by
  have m := DyadicSearchLaw.originalSigned j σ d jl sp dj
    (g.event.indicator (fun _=>1)) (by intro c;by_cases h:c∈g.event <;> simp [Set.indicator,h])
  change |finiteMass j σ g.event-mass σ g.event|≤_ at m
  have b := gaussian g sp flat r0 width
  let q := (g.index:ℝ)
  let p := finiteMass j σ g.event
  let u := mass σ g.event
  change |q*p-1|≤_
  rw [show q*p-1=(q*u-1)+q*(p-u) by ring]
  refine (abs_add_le _ _).trans (add_le_add b ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg g.index : 0≤q)]
  exact (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg g.index)).trans_eq (by ring)


theorem affine {n q Q t σ j : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (a : ZMod q) (q2 : 2<q) (ad : admissible q Q t a)
    (jl : 64≤j) (sp : 0<σ) (dj : n+2≤j) (flat : 2≤(σ:ℝ)/q) {r : ℝ} (r0 : 0≤r)
    (width : r+log (1024*(((n+2:ℕ):ℝ)+1))≤Real.pi*((σ:ℝ)/q)^2) :
    |(q:ℝ)*finiteMass j σ (FifthChildRootLaw.event (Q:=Q) (r:=t) f a)-1|≤
      exp (-r)/16+2*(q:ℝ)*exp (-(j:ℝ)^10) := by
  let g := FifthChildRootLaw.system f a q2 ad
  obtain ⟨m,i⟩:=FifthChildRootLaw.systemSize f a q2 ad
  have ev := FifthChildRootLaw.systemEvent f a q2 ad
  have h:=finite g jl sp dj (m.symm ▸ flat) r0 (m.symm ▸ width)
  rw [show g.index=q from i,show g.event=FifthChildRootLaw.event (Q:=Q) (r:=t) f a from ev] at h
  exact h

theorem mainPrices (K : ℝ) (k0 : 0≤K) : ∀ᶠ N : ℕ in atTop,∀ q : ℕ,0<q →
    q≤PhysicalRootIndexRoom.cap N →
    let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
    2≤σ/q ∧ K*H N+log (1024*((mainDegree N:ℝ)+1))≤Real.pi*(σ/q)^2 ∧
    q≤2^N.size := by
  filter_upwards [PhysicalRootIndexRoom.ranges,scaleTop.eventually_ge_atTop (200*(K+1)),slotOverhead,
    timeTop.eventually_ge_atTop (max 1 (log 1024)),FifthOwnSeparated.coefficientPrices]
    with N range scale bits large prices
  intro q qp qc σ
  have h1 := (le_max_left _ _).trans large
  have h0 := (by norm_num : (0:ℝ)<1).trans_le h1
  have cutoff : log (1024:ℝ)≤H N := (le_max_right _ _).trans large
  have d : mainDegree N≤N.size := (Nat.le_mul_of_pos_left _ (by decide : 0<8)).trans prices.2.1
  have jr : (mainDegree N:ℝ)≤N.size := by exact_mod_cast d
  have sr : 0<σ := Nat.cast_pos.mpr prices.2.2.1
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qlog := log_le_log qr (Nat.cast_le.mpr qc)
  have reserve : (200*(K+1))*H N≤workScale N := mul_le_mul_of_nonneg_right scale h0.le
  have W : 0≤workScale N := le_trans (mul_nonneg (by linarith only [k0]) h0.le) reserve
  have ratio : exp ((K+1)*H N)≤σ/q := (le_log_iff_exp_le (div_pos sr qr)).mp (by
    rw [log_div sr.ne' qr.ne']
    linarith only [range.1,qlog,reserve])
  have first := add_one_le_exp ((K+1)*H N)
  have twice : 2≤σ/q := by nlinarith only [first,ratio,h1,mul_nonneg k0 h0.le]
  have bound : log ((mainDegree N:ℝ)+1)≤H N :=
    (log_le_iff_le_exp (by positivity)).mpr (by linarith only [bits,jr])
  have squared := pow_le_pow_left₀ (exp_pos ((K+1)*H N)).le ratio 2
  rw [←exp_nat_mul] at squared
  push_cast at squared
  have plus := add_one_le_exp (2*((K+1)*H N))
  have pi := le_mul_of_one_le_left (sq_nonneg (σ/q)) (by linarith only [Real.pi_gt_three] : (1:ℝ)≤Real.pi)
  have room : log (q:ℝ)≤log ((2:ℕ)^topBits N : ℕ) := by
    push_cast
    rw [log_pow]
    linarith only [qlog,range.2,W]
  have u : q≤2^topBits N := by
    have uR : (q:ℝ)≤((2^topBits N:ℕ):ℝ) :=
      (log_le_log_iff qr (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp room
    exact_mod_cast uR
  have top : topBits N≤N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  refine ⟨twice,?_,u.trans (Nat.pow_le_pow_right (by decide) top)⟩
  rw [log_mul (by norm_num) (by positivity)]
  nlinarith only [cutoff,bound,plus,squared,pi,mul_nonneg k0 h0.le]

theorem main (K : ℝ) (k0 : 0≤K) : ∀ᶠ N : ℕ in atTop,
    ∀ (n q Q r : ℕ) [Fact q.Prime],n+2=mainDegree N → 2<q → q≤PhysicalRootIndexRoom.cap N →
    ∀ (f : FieldIncidences.Form (n+2)) (a : ZMod q),admissible q Q r a →
    |(q:ℝ)*finiteMass N.size (ShortScorePhysicalWidth.sigma N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f a)-1|≤
      exp (-(K*H N)) := by
  filter_upwards [mainPrices K k0,precisionRate K k0,FifthOwnSeparated.coefficientPrices,geometry,
    timeTop.eventually_gt_atTop 0] with N room prec size geo hp
  intro n q Q r qp dn q2 qc f a ad
  have qpos := (Fact.out : q.Prime).pos
  obtain ⟨flat,width,bits⟩:=room q qpos qc
  rw [←dn] at width
  have dim : n+2≤N.size:=by omega
  have test:=affine f a q2 ad size.1 size.2.2.1 dim flat (mul_nonneg k0 hp.le) width
  let δ:=exp (-(K*H N))
  have δ0 := exp_pos (-(K*H N))
  have δ1 : δ≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg k0 hp.le))
  have de := prec q qpos bits δ (by simp only [δ,neg_mul,le_refl])
  have B0 : 0≤B N:=by unfold B;positivity
  have rate : (D N)^(-8*B N)≤1:=rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0])
  have ss : δ^2≤δ:=by rw [pow_two];exact mul_le_of_le_one_left δ0.le δ1
  have budget : 16*(q:ℝ)*exp (-(N.size:ℝ)^10) ≤ δ :=
    de.trans ((mul_le_of_le_one_right (sq_nonneg δ) rate).trans ss)
  have nn := mul_nonneg (Nat.cast_nonneg q : (0:ℝ)≤q) (exp_pos (-(N.size:ℝ)^10)).le
  exact test.trans (by dsimp only [δ] at budget ⊢; linarith only [budget,δ0.le,nn])

end SamplingPrimeRootFlat
#print axioms SamplingPrimeRootFlat.finite
#print axioms SamplingPrimeRootFlat.main
