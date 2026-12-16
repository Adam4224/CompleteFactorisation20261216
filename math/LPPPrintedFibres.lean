module

public import LPPPicardQuintics
public import LPPLogConstants

@[expose] public section

/-! Astra 6.2. The central prime-field interval of LPP II, Theorem 1.1,
on the exact raw-quintic type used by the recognition routine. The
analytic class-number theorem and geometric realization are explicit. -/
noncomputable section
namespace LPPPrintedFibres
open LPPActualPicard LPPPicardQuintics LPPWeilBox LPPWeilSupply LPPLogConstants
open CantorRawQuinticFibre
open scoped BigOperators Polynomial
set_option maxHeartbeats 4200000
set_option maxRecDepth 11000

def discriminantScale (p : ℕ) (a b : ℤ) : ℝ :=
  Real.sqrt (deltaOne a b : ℝ)*Real.sqrt (deltaTwo p a b : ℝ)

def classDenominator (p : ℕ) : ℝ :=
  95000*(Real.log (p:ℝ))^2*(Real.log (Real.log (p:ℝ)))^2

/-- The exact arithmetic cardinality assertion of LPP II, 7.7, for the
actual nonmaximal order and its actual positive ideal class quotient. -/
def ClassNumberInput : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b) (_ : ¬∃ d : ℤ,d^2=deltaTwo p a b),
    discriminantScale p a b/classDenominator p≤mass R

/-- The remaining geometric content of Propositions 2.1, 2.2, 2.3 and
8.2. This names the specialization on principally polarized modules
and marked raw quintic orbits, not a probability hypothesis. -/
def GeometricInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ)
    (R : Regular p a b) (_ : Odd a) (_ : ¬(p:ℤ)∣b) (_ : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (z : ℕ) (_ : (weilPolynomial p a b).eval 1=z), Nonempty (GeometricRealization R z)

theorem published (analytic : ClassNumberInput) (geometry : GeometricInput) :
    GuardedCantorRecognition.PublishedFibres := by
  intro p _ _ _ large
  let prime : p.Prime := Fact.out
  have big : 8100≤p := large.le
  refine ⟨allModels p,naturalExceptions p,
    (LPPWeilSupply.proposition24b prime big).1,fun f hf=>memAllModels.mp hf,?_⟩
  intro z lo hi good
  have li : (p:ℝ)^2-(p:ℝ)*Real.sqrt p/2≤((z:ℤ):ℝ) := by exact_mod_cast lo
  have ui : ((z:ℤ):ℝ)≤(p:ℝ)^2+(p:ℝ)*Real.sqrt p/2 := by exact_mod_cast hi
  have ez : (z:ℤ)∉exceptions p := fun hz=>good
    (Finset.mem_image.mpr ⟨(z:ℤ),hz,Int.toNat_natCast z⟩)
  obtain ⟨a,b,box,odd,ordinary,reg1,reg2,order,_,_⟩ := central prime big li ui ez
  let R : Regular p a b := ⟨big,box,reg1⟩
  obtain ⟨G⟩ := geometry p a b R odd ordinary reg2 z order
  have two : (2:ZMod p)≠0 := by
    intro e
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast e)
    have small := Nat.le_of_dvd (by decide : 0<2) d
    omega
  have lower := LPPWeilSupply.discriminantScale big box
  have den : 0≤classDenominator p := by unfold classDenominator; positivity
  exact LPPPicardQuintics.published_constant G two
    ((div_le_div_of_nonneg_right lower den).trans (analytic p a b R reg2))

structure IndexData {p : ℕ} {a b : ℤ} (R : Regular p a b) where
  deltaK : ℕ
  deltaReal : ℕ
  indexR : ℕ
  indexReal : ℕ
  overReal : ℕ
  deltaK_gt_one : 1<deltaK
  deltaReal_gt_one : 1<deltaReal
  index_pos : 0 < indexR
  real_pos : 0 < indexReal
  over_pos : 0<overReal
  total_index : indexR=overReal*indexReal^2
  full_discriminant : (indexR:ℝ)^2*deltaK=(deltaOne a b:ℝ)^2*(deltaTwo p a b:ℝ)
  real_discriminant : (indexReal:ℝ)^2*deltaReal=(deltaOne a b:ℝ)
  relative_index : overReal^2∣(deltaTwo p a b).toNat

def IndexData.radical {p : ℕ} {a b : ℤ} {R : Regular p a b} (D : IndexData R) : ℕ :=
  ∏ l∈D.indexR.primeFactors,l

theorem IndexData.radical_le {p : ℕ} {a b : ℤ} {R : Regular p a b} (D : IndexData R) :
    (D.radical:ℝ)≤conductorCeiling p := by
  have box := LPPRawDiscriminantMax.actual R.large R.box
  dsimp only at box
  let q : ℝ := p
  have q0 : 0<q := by have h:=R.large; change 0<(p:ℝ); exact_mod_cast (show 0<p by omega)
  have factors : D.indexR.primeFactors=(D.overReal*D.indexReal).primeFactors := by
    rw [D.total_index,Nat.primeFactors_mul D.over_pos.ne' (pow_ne_zero _ D.real_pos.ne'),
      Nat.primeFactors_pow _ (by decide : (2:ℕ)≠0),
      Nat.primeFactors_mul D.over_pos.ne' D.real_pos.ne']
  have prod : D.radical≤D.overReal*D.indexReal := by
    unfold IndexData.radical
    rw [factors]
    exact Nat.le_of_dvd (Nat.mul_pos D.over_pos D.real_pos) (Nat.prod_primeFactors_dvd _)
  have d2 : (D.overReal:ℝ)^2≤(deltaTwo p a b:ℝ) := by
    have zy : 0<(deltaTwo p a b:ℝ) := box.2.2.1
    have zi : (0:ℤ)<deltaTwo p a b := by exact_mod_cast zy
    have zint : ((deltaTwo p a b).toNat:ℤ)=deltaTwo p a b := Int.toNat_of_nonneg zi.le
    have zn : 0<(deltaTwo p a b).toNat := Int.natCast_pos.mp (zint.symm ▸ zi)
    have d := Nat.le_of_dvd zn D.relative_index
    have cast : ((D.overReal:ℕ):ℝ)^2≤((deltaTwo p a b).toNat:ℝ) := by exact_mod_cast d
    have e : ((deltaTwo p a b).toNat:ℝ)=(deltaTwo p a b:ℝ) := by exact_mod_cast Int.toNat_of_nonneg zi.le
    rwa [e] at cast
  have d1 : (D.indexReal:ℝ)^2≤(deltaOne a b:ℝ) := by
    have e : (1:ℝ)≤D.deltaReal := by exact_mod_cast D.deltaReal_gt_one.le
    have le := mul_le_mul_of_nonneg_left e (sq_nonneg (D.indexReal:ℝ))
    simpa only [mul_one,D.real_discriminant] using le
  have sq : (D.radical:ℝ)^2≤(1024/27:ℝ)*q^3 := by
    have rp : (D.radical:ℝ)≤(D.overReal:ℝ)*(D.indexReal:ℝ) := by exact_mod_cast prod
    calc
      _ ≤ ((D.overReal:ℝ)*(D.indexReal:ℝ))^2 := pow_le_pow_left₀ (by positivity) rp 2
      _ = (D.overReal:ℝ)^2*(D.indexReal:ℝ)^2 := by ring
      _ ≤ (deltaTwo p a b:ℝ)*(deltaOne a b:ℝ) :=
        mul_le_mul d2 d1 (sq_nonneg _) box.2.2.1.le
      _ ≤ _ := by rw [mul_comm]; exact box.2.2.2.2
  have eq : (conductorCeiling q)^2=(1024/27:ℝ)*q^3 := by
    unfold conductorCeiling
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  by_contra! nb
  have pos : 0≤conductorCeiling q := by unfold conductorCeiling; positivity
  have less := pow_lt_pow_left₀ nb pos (show 2≠(0:ℕ) by decide)
  exact (less.trans_le sq).ne eq

theorem IndexData.log_bounds {p : ℕ} {a b : ℤ} {R : Regular p a b} (D : IndexData R) :
    Real.log (D.deltaK:ℝ) ≤4*Real.log (4*(p:ℝ)) ∧
      Real.log (D.deltaReal:ℝ)≤Real.log (16*(p:ℝ)) := by
  have box := LPPRawDiscriminantMax.actual R.large R.box
  dsimp only at box
  have k1 : (1:ℝ)≤(D.indexR:ℝ)^2 := by
    have n := Nat.pow_le_pow_left (Nat.succ_le_of_lt D.index_pos) 2
    exact_mod_cast (show 1≤D.indexR^2 from n)
  have r1 : (1:ℝ)≤(D.indexReal:ℝ)^2 := by
    have n := Nat.pow_le_pow_left (Nat.succ_le_of_lt D.real_pos) 2
    exact_mod_cast (show 1≤D.indexReal^2 from n)
  have pk : (0:ℝ)<D.deltaK := Nat.cast_pos.mpr (by have h := D.deltaK_gt_one; omega)
  have pr : (0:ℝ)<D.deltaReal := Nat.cast_pos.mpr (by have h := D.deltaReal_gt_one; omega)
  have k : (D.deltaK:ℝ)≤(4*(p:ℝ))^4 := by
    have m := mul_le_mul_of_nonneg_right k1 pk.le
    rw [one_mul,D.full_discriminant] at m
    have u := m.trans box.2.2.2.1
    convert u using 1; ring
  have r : (D.deltaReal:ℝ)≤16*(p:ℝ) := by
    have m := mul_le_mul_of_nonneg_right r1 pr.le
    rw [one_mul,D.real_discriminant] at m
    exact m.trans box.2.1.le
  refine ⟨?_,Real.log_le_log pr r⟩
  have h := Real.log_le_log pk k
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

/-- Exact layout of the external quartic CM class-number lower bound
after LPP II Theorem 6.2, with the actual maximal-order index data. -/
def OrderClassNumberInput : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b) (_ : ¬∃d : ℤ,d^2=deltaTwo p a b),
    ∃ D : IndexData R,
      discriminantScale p a b/
        (10000*(Real.log (Real.log (max (D.radical:ℝ) 6000)))^2*
          Real.log (D.deltaReal:ℝ)*Real.log (D.deltaK:ℝ))≤mass R

theorem derive77 (H : OrderClassNumberInput) : ClassNumberInput := by
  intro p a b R reg2
  obtain ⟨D,low⟩ := H p a b R reg2
  have q : (8100:ℝ)≤p := by exact_mod_cast R.large
  let T := Real.log (Real.log (max (D.radical:ℝ) 6000))
  let S := Real.log (Real.log (max (conductorCeiling (p:ℝ)) 6000))
  let L := Real.log (D.deltaReal:ℝ)
  let M := Real.log (D.deltaK:ℝ)
  have maxb : (6000:ℝ)≤max (D.radical:ℝ) 6000 := le_max_right _ _
  have basep : 0<max (D.radical:ℝ) 6000 := by linarith only [maxb]
  have t0 : 0<T := by
    have bot : Real.exp 1 < max (D.radical:ℝ) 6000 :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286:ℝ)<6000)).trans_le maxb
    exact Real.log_pos ((Real.lt_log_iff_exp_lt basep).mpr bot)
  have ts : T≤S := by
    have le := max_le_max D.radical_le (le_refl (6000:ℝ))
    have log := Real.log_le_log basep le
    have lo : 0<Real.log (max (D.radical:ℝ) 6000) := Real.log_pos (by linarith only [maxb])
    exact Real.log_le_log lo log
  have lp : 0<L := Real.log_pos (by exact_mod_cast D.deltaReal_gt_one)
  have mp : 0<M := Real.log_pos (by exact_mod_cast D.deltaK_gt_one)
  have maxDen := normalized_denominator q
  have between : 10000*T^2*L*M ≤ classDenominator p := by
    calc
      _ ≤ 10000*S^2*Real.log (16*(p:ℝ))*(4*Real.log (4*(p:ℝ))) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le ts 2)
          (by norm_num)) D.log_bounds.2 lp.le (by positivity)) D.log_bounds.1 mp.le
          (by
            have h : 0≤Real.log (16*(p:ℝ)) := Real.log_nonneg (by linarith only [q])
            positivity)
      _ = 40000*S^2*Real.log (16*(p:ℝ))*Real.log (4*(p:ℝ)) := by ring
      _ ≤ _ := maxDen
  exact (div_le_div_of_nonneg_left (by unfold discriminantScale;positivity)
    (by positivity : 0<10000*T^2*L*M) between).trans low

end LPPPrintedFibres

set_option linter.hashCommand false in
#print axioms LPPPrintedFibres.published
set_option linter.hashCommand false in
#print axioms LPPPrintedFibres.derive77
