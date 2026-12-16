module

public import OriginalMainScalarTypical
public import OriginalMainScalarBad
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

/-! Astra 6.2. Growing relative moments of the actual sum of main proxies,
on one common root-conditioned finite coefficient tape. -/
noncomputable section
namespace OriginalMainProxyConcentration

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalSignedRootTape
open OriginalMainLocalCount FifthChildAlgebra OriginalMainProxyMoment
open OriginalUniformBandMix (rootMeanMono rootMeanSum rootMeanConst)
open FifthOwnRationalPopulation (rootScale workScale scaleTop)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def order (N : ℕ) : ℕ := ⌈1000*B N⌉₊
def error (N : ℕ) : ℝ := (D N)^(-(1/4:ℝ))
def cap (N : ℕ) : ℝ := exp (9001*L N)

theorem reserve :
    ∀ᶠ N : ℕ in atTop,∀k≤order N,1+exp (9000*L N)≤cap N ∧
      (cap N)^k*(53*exp (-OriginalMainScalarBad.rate N))≤(error N)^k := by
  filter_upwards [IntegerInputScales.bits,IntegerInputScales.geometry,
    Ltop.eventually_ge_atTop (100000000:ℝ)] with N bits geo huge
  intro k km
  let ℓ := L N
  have l1 : 1≤ℓ := (by norm_num : (1:ℝ)≤100000000).trans huge
  have lp := zero_lt_one.trans_le l1
  have dp := zero_lt_one.trans_le geo.1
  have b0 : 0≤B N := by unfold B;positivity
  have orderB : (order N:ℝ)≤1000*B N+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ)≤1000) b0)).le
  have l3 : 1≤ℓ^3 := one_le_pow₀ (n := _) l1
  have l4 : 1≤ℓ^4 := one_le_pow₀ (n := _) l1
  have k0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have ks : (k:ℝ)≤512001*ℓ^3 :=
    (Nat.cast_le.mpr km).trans (orderB.trans (by change B N≤512*ℓ^3 at bits;linarith only [bits,l3]))
  have kl : (k:ℝ)*ℓ≤512001*ℓ^4 :=
    (mul_le_mul_of_nonneg_right ks lp.le).trans_eq (by ring)
  have lp8 : (100000000:ℝ)^2≤ℓ^8 :=
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100000000) huge 2).trans (pow_le_pow_right₀ l1 (by decide))
  have big : (100000000:ℝ)^2*ℓ^4≤ℓ^12 :=
    (mul_le_mul_of_nonneg_right lp8 (pow_nonneg lp.le 4)).trans_eq (by ring)
  have lg := log_le_log dp (show D N≤2*D N by linarith only [dp])
  change log (D N)≤ℓ at lg
  have klg := mul_le_mul_of_nonneg_left lg k0
  have l53 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<53)
  refine ⟨?_,?_⟩
  · have e : 1≤exp (9000*ℓ) := one_le_exp (mul_nonneg (by norm_num) lp.le)
    have two : 2≤exp ℓ := by linarith only [add_one_le_exp ℓ,l1]
    have eq : exp (9000*ℓ)*exp ℓ=cap N := by rw [←exp_add];dsimp only [cap,ℓ];congr 1;ring
    exact (show 1+exp (9000*ℓ)≤exp (9000*ℓ)*2 by linarith only [e]).trans
      ((mul_le_mul_of_nonneg_left two (exp_pos _).le).trans_eq eq)
  · dsimp only [cap,error,OriginalMainScalarBad.rate]
    rw [rpow_def_of_pos dp,←exp_nat_mul,←exp_nat_mul,
      ←exp_log (by norm_num : (0:ℝ)<53),←exp_add,←exp_add,exp_le_exp]
    change (↑k:ℝ)*(9001*ℓ)+(log 53+ -(ℓ^12/20000))≤(↑k:ℝ)*(log (D N)* -(1/4:ℝ))
    linarith only [kl,klg,big,l4,l53]

theorem badIndicator (N h : ℕ) (X : ℝ) (m : ℕ) :
    OriginalMainScalarBad.test N h X m=if OriginalMainScalarTypical.bad N h X m then 1 else 0 := by
  unfold OriginalMainScalarBad.test PhysicalScalarException.test
  refine if_congr ?_ rfl rfl
  simp only [OriginalMainScalarTypical.bad,PhysicalScalarException.event,Int.natAbs_natCast,
    Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ)≤m)]

/-- Pass from the actual scalar moments to the sum using the true density weights. -/
theorem jensen {ι : Type*} {d j σ : ℕ} (E : Set (Fin d→ℤ)) (jp : 0<j) (sp : 0<σ)
    (S : Finset ι) (ds : ι→ℝ) (A : ι→(Fin d→ℤ)→ℝ) (k : ℕ) (C : ℝ)
    (E0 : 0≤finiteMass j σ E) (δp : ∀i∈S,0<ds i) (Sn : S.Nonempty)
    (control : ∀i∈S,finiteMean j σ E (fun a => |A i a/ds i-1|^k)≤C) :
    finiteMean j σ E (fun a => |(∑i∈S,A i a)/(∑i∈S,ds i)-1|^k)≤C := by
  let D := ∑i∈S,ds i
  have Dp : 0<D := sum_pos δp Sn
  let w := fun i => ds i/D
  have wz (i : ι) (im : i∈S) : 0≤w i := div_nonneg (δp i im).le Dp.le
  have one : ∑i∈S,w i=1 := by dsimp only [w];rw [←sum_div];exact div_self Dp.ne'
  have tri (a : Fin d→ℤ) : |(∑i∈S,A i a)/D-1|≤∑i∈S,w i*|A i a/ds i-1| := by
    have comp : (∑i∈S,A i a)/D-1=∑i∈S,w i*(A i a/ds i-1) := by
      rw [sum_congr rfl (show ∀i∈S,w i*(A i a/ds i-1)=A i a/D-w i from fun i im => by
        dsimp only [w];field_simp [Dp.ne',(δp i im).ne'] <;> ring),sum_sub_distrib,←sum_div,one]
    rw [comp]
    apply (abs_sum_le_sum_abs _ _).trans_eq
    exact sum_congr rfl fun i im => by rw [abs_mul,abs_of_nonneg (wz i im)]
  have per (a : Fin d→ℤ) : |(∑i∈S,A i a)/D-1|^k≤∑i∈S,w i*|A i a/ds i-1|^k := by
    have convex := (convexOn_pow (𝕜:=ℝ) k).map_sum_le (t:=S) (p:=fun i => |A i a/ds i-1|) wz one
      (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
    simp only [smul_eq_mul] at convex
    exact (pow_le_pow_left₀ (abs_nonneg _) (tri a) k).trans convex
  have b := rootMeanMono sp jp E E0 per
  apply b.trans
  rw [rootMeanSum]
  calc
    _ ≤ ∑i∈S,w i*C := sum_le_sum (fun i im => by
      rw [rootMeanScale]
      exact mul_le_mul_of_nonneg_left (control i im) (wz i im))
    _ = C := by rw [←sum_mul,one,one_mul]

theorem field (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q y : ℕ) [Fact q.Prime],n+2=mainDegree N →
    baseBits N≤e → e≤firstBits N → 2<q → q≤2^e → ∀θ : ℝ,0<θ → θ≤69/20 → next N e θ≤e →
    ∀(A : BaseFamily N n) (Q : ℕ),Q∈fieldPrimes (M N) →
    ∀r : ℕ,r∈offsets (M N) → ∀s : ZMod q,admissible q Q r s →
    ∀o : Mode e (next N e θ) ω ω0,∀k≤order N,
    let S := childBox q y (M N) (internalWidth N e) Q r s
    let f := fieldForm A Q r
    let σ := ShortScorePhysicalWidth.sigma N
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
    let X := fun v : ℕ×ℕ => FifthChildPairAtSearch.radius N q Q r v
    let δ := fun v : ℕ×ℕ => density N q Q r o.ask v
    let U := fun (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) =>
      OriginalMainProxyRadial.read N (h v) o.ask (X v) (FifthChildPointCase.value q Q r f v a)
    S.Nonempty → 0<finiteMass N.size σ E ∧ 0<(∑v∈S,δ v) ∧
    finiteMean N.size σ E (fun a => |(∑v∈S,U v a)/(∑v∈S,δ v)-1|^k)≤2*(error N)^k := by
  filter_upwards [OriginalMainScalarTypical.arithmetic rh grh ω ω0,OriginalMainScalarBad.original,
    OriginalMainCalibration.outerReference rh grh ω ω0,OriginalMainProxyCap.point rh ω ω0,
    OriginalMainPhysicalVolume.integerSize,OriginalMainProxyMoment.prices,reserve,
    FifthOwnSeparated.coefficientPrices,InputDegreeScale.sizeTop.eventually_ge_atTop 1,geometry]
    with N typical bad den clips integer prices reserve coeff big geo
  intro n e q y prime deg elo ehi q2 qU θ θp θU ne A Q hQ r hr s hs o k km S f σ E h X δ U Sn
  let V := internalWidth N e
  let badm := fun v : ℕ×ℕ => fun a : Fin (n+2)→ℤ =>
    OriginalMainScalarBad.test N (h v) (X v) (FifthChildPointCase.value q Q r f v a)
  have nonempty := Sn
  obtain ⟨v₀,vS⟩ := Sn
  have ep : 0<finiteMass N.size σ E := (bad n e q y deg elo ehi q2 qU θ θp θU ne A Q hQ r hr s hs v₀ vS).1
  have ⟨cap1,paid⟩ := reserve k km
  have site (v : ℕ×ℕ) (vm : v∈S) :
      0<δ v ∧ finiteMean N.size σ E (fun a => |U v a/δ v-1|^k)≤2*(error N)^k := by
    let t := (v.1:ℝ)/v.2
    have vd : PointData q y (M N) V Q r s v := by
      with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr v vm
    have hp : 0<h v := Int.natAbs_pos.mpr (stepPositive vd).ne'
    have hV := stepBound vd
    have bU := denominatorLe vd.denominator
    have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
    have t1' : t≤1 := t1.trans (by norm_num)
    have vp : 0<V := ((Nat.zero_le _).trans_lt vd.below).trans_le bU
    have kcap : 1≤2*V^2 := by have z : 0<V^2 := Nat.pow_pos vp;omega
    have hN := (integer e (h v) 1 θ elo ehi θp θU ne hp hV (by decide) kcap).1
    have dL := (den e q (h v) v.2 θ t o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1').2.1
    have δp : 0<δ v := (exp_pos _).trans_le dL
    have poly := (prices e q (h v) v.2 θ t elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1').2.2.2
    have bd := (bad n e q y deg elo ehi q2 qU θ θp θU ne A Q hQ r hr s hs v vm).2
    change finiteMean N.size σ E (badm v)≤_ at bd
    have per (a : Fin (n+2)→ℤ) : |U v a/δ v-1|^k≤(error N)^k+(cap N)^k*badm v a := by
      let m := FifthChildPointCase.value q Q r f v a
      change _≤_+(cap N)^k*OriginalMainScalarBad.test N (h v) (X v) m
      rw [badIndicator]
      by_cases ex : OriginalMainScalarTypical.bad N (h v) (X v) m
      · rw [if_pos ex,mul_one]
        have h := (clips e q (h v) v.2 θ t o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1' m).2
        have H0 : 0≤U v a := h.1
        have hcap : U v a≤exp (9000*L N)*δ v := h.2.trans (mul_le_mul_of_nonneg_right poly δp.le)
        have u0 := div_nonneg H0 δp.le
        have ub := (div_le_iff₀ δp).mpr hcap
        have cabs : |U v a/δ v-1|≤cap N := abs_le.mpr (by
          have u := exp_pos (9000*L N)
          constructor <;> linarith only [u0,ub,cap1,u.le])
        exact (pow_le_pow_left₀ (abs_nonneg _) cabs k).trans
          (le_add_of_nonneg_left (pow_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) _))
      · rw [if_neg ex,mul_zero,add_zero]
        have b := typical e q (h v) v.2 θ t o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1' m ex
        change |U v a-δ v|≤error N*δ v at b
        have near : |U v a/δ v-1|≤error N := by
          rw [show U v a/δ v-1=(U v a-δ v)/δ v by field_simp [δp.ne'],abs_div,abs_of_pos δp]
          exact (div_le_iff₀ δp).mpr b
        exact pow_le_pow_left₀ (abs_nonneg _) near k
    have t := rootMeanMono coeff.2.2.1 big E ep.le per
    rw [rootMeanAdd,rootMeanConst E ep,rootMeanScale] at t
    have h := (mul_le_mul_of_nonneg_left bd (pow_nonneg (exp_pos (9001*L N)).le k)).trans paid
    change (cap N)^k*finiteMean N.size σ E (badm v)≤(error N)^k at h
    change _≤(error N)^k+(cap N)^k*finiteMean N.size σ E (badm v) at t
    exact ⟨δp,t.trans (by linarith only [h])⟩
  refine ⟨ep,sum_pos (fun v vm => (site v vm).1) nonempty,?_⟩
  exact jensen E big coeff.2.2.1 S δ U k (2*(error N)^k) ep.le (fun v vm => (site v vm).1) nonempty
    (fun v vm => (site v vm).2)

end OriginalMainProxyConcentration
#print axioms OriginalMainProxyConcentration.field
