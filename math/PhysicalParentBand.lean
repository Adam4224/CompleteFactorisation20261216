module

public import PhysicalSmoothShift
public import ScalarContentBounds
public import PrivateSplitWindow

@[expose] public section

/-! Astra 6.2. A compulsory parent pays for its lost reciprocal on the
complete physical dyadic band. The weights may vary within their stated range. -/
noncomputable section
namespace PhysicalParentBand
open Finset Filter Real SmoothRatios PhysicalSmoothProjection TiltedLimits TiltedPrimeBand
open PrivateSplitSupply ScalarContentBounds
open scoped Classical BigOperators Topology

def parents (P h : ℕ) := (PrimeCharacteristic.primes P (2*P)).filter (fun p => p.Coprime h)

theorem population (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ P : ℕ in atTop,∀ h : ℕ,0<h → Real.log h≤(P:ℝ)/8 →
      (P:ℝ)/(8*Real.log (2*P:ℕ))≤((parents P h).card:ℝ) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [PrivateSplitWindow.dyadic rh grh (by norm_num : (0:ℝ)<1/2),grows.eventually_ge_atTop (Real.log 4),
    eventually_ge_atTop (2:ℕ)] with P split big two
  intro h hp hsize
  let J := PrimeCharacteristic.primes P (2*P)
  let S := primesIn 1 P (2*P)
  let bad := J.filter (·∣h)
  let good := parents P h
  have all : S⊆good∪bad := by
    intro p ph;have inJ : p∈J := (mem_filter.mp ph).1
    have pr := (mem_filter.mp inJ).2
    by_cases dv : p∣h
    · exact mem_union_right _ (mem_filter.mpr ⟨inJ,dv⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨inJ,pr.coprime_iff_not_dvd.mpr dv⟩)
  have dis : Disjoint good bad := disjoint_left.mpr (fun p a b =>
    ((mem_filter.mp (mem_filter.mp a).1).2.coprime_iff_not_dvd.mp (mem_filter.mp a).2) (mem_filter.mp b).2)
  have sum : logMass S≤logMass good+logMass bad := by
    simpa only [logMass,sum_union dis] using sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log p) all (fun p _ _ => Real.log_natCast_nonneg p)
  have bnd := ramified hp J (fun _ pp => (mem_filter.mp pp).2)
  have small : Real.log (4*1:ℕ)≤(P:ℝ)^(1/10:ℝ) := by simpa using big
  have mass := (abs_le.mp (split 1 (by decide) small)).1
  change -((1/2:ℝ)*P)≤2*logMass S-P at mass
  have lg : 0<Real.log (2*P:ℕ) := Real.log_pos (by exact_mod_cast (show 1<2*P by omega))
  have high : logMass good≤(good.card:ℝ)*Real.log (2*P:ℕ) := by
    apply (sum_le_sum (s:=good) (g:=fun _ => Real.log (2*P:ℕ)) ?_).trans_eq
    · simp
    · intro p ph
      obtain ⟨bounds,prime⟩ := mem_filter.mp (mem_filter.mp ph).1
      exact Real.log_le_log (Nat.cast_pos.mpr prime.pos) (Nat.cast_le.mpr (mem_Ioc.mp bounds).2)
  apply (div_le_iff₀ (mul_pos (by norm_num) lg)).mpr
  change logMass bad≤Real.log h at bnd
  change _≤(good.card:ℝ)*(8*Real.log (2*P:ℕ))
  linarith only [bnd,hsize,sum,mass,high]

theorem charge (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ P : ℕ in atTop,∀(h : ℕ) (ω : ℝ),0<h → Real.log h≤(P:ℝ)/8 → 0<ω →
      (2*(P:ℝ))*(Real.exp 5/ω)/((parents P h).card:ℝ)≤16*Real.log (2*P:ℕ)*(Real.exp 5/ω) := by
  filter_upwards [population rh grh,eventually_ge_atTop (2:ℕ)] with P count big
  intro h ω hp tiny pos
  have c := count h hp tiny
  have logPos : 0<Real.log (2*P:ℕ) := Real.log_pos (by exact_mod_cast (show 1<2*P by omega))
  have den := mul_pos (by norm_num : (0:ℝ)<8) logPos
  have p0 : 0<(P:ℝ) := Nat.cast_pos.mpr (by omega)
  have card := (div_pos p0 den).trans_le c
  apply (div_le_iff₀ card).mpr
  have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ den).mp c) (div_nonneg (Real.exp_pos 5).le pos.le)
  nlinarith only [b]

theorem comparable (rh : RiemannHypothesis) :
    ∃T : ℝ,0<T ∧ ∀(e P p q : ℕ) (X : ℝ),64≤e → 0<P → p∈Ioc P (2*P) → q∈Ioc P (2*P) → 0<X →
      let y : ℕ := 2^e
      let Y := Real.log y
      let u := Real.log (X/q)/Y
      T≤u → u≤Y → Y≤u^4 →
      density y (X/p)≤Real.exp 5*density y (X/q) := by
  obtain ⟨T,all⟩ := eventually_atTop.mp ((PhysicalSmoothShift.logRatio rh).and ((PhysicalSmoothWindow.tolerable).and TiltedPhysicalBand.parameters))
  refine ⟨max 2048 T,by linarith only [le_max_left (2048:ℝ) T],?_⟩
  intro e P p q X wide pp ph qh xp y Y u below uy yu
  obtain ⟨law,tol,big,L1,slow⟩ := all u ((le_max_right _ _).trans below)
  have p0 := pp.trans (mem_Ioc.mp ph).1
  have q0 := pp.trans (mem_Ioc.mp qh).1
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr p0
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr q0
  have ub : 2048≤u := (le_max_left _ _).trans below
  have up : 0<u := by linarith only [ub]
  have yp := up.trans_le uy
  let J := Real.log ((p:ℝ)/q)
  have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have bounds (p q : ℕ) (ph : p∈Ioc P (2*P)) (qh : q∈Ioc P (2*P)) :
      Real.log ((p:ℝ)/q)≤1 := by
    have q1 := pp.trans (mem_Ioc.mp qh).1
    have pq : p≤2*q := (mem_Ioc.mp ph).2.trans (Nat.mul_le_mul_left _ (mem_Ioc.mp qh).1.le)
    exact (Real.log_le_log (div_pos (Nat.cast_pos.mpr (pp.trans (mem_Ioc.mp ph).1)) (Nat.cast_pos.mpr q1))
      (show (p:ℝ)/q≤2 from (div_le_iff₀ (Nat.cast_pos.mpr q1)).mpr (by exact_mod_cast pq))).trans (by linarith only [log2])
  have flip := bounds q p qh ph
  rw [Real.log_div qr.ne' pr.ne'] at flip
  have absJ : |J|≤1 := abs_le.mpr ⟨by dsimp only [J];rw [Real.log_div pr.ne' qr.ne'];linarith only [flip],bounds p q ph qh⟩
  have bigY : 2≤Y := by linarith only [ub,uy]
  have cut : |J|≤Y*(L u)^5/2 := absJ.trans (by nlinarith only [bigY,mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 5) L1) yp.le])
  let t := u*Y
  let β := saddle e t
  have eq : t=Real.log (X/q) := div_mul_cancel₀ _ yp.ne'
  have s := (abs_le.mp (law e J wide uy yu cut)).2
  have beta := TiltedPhysicalPrefix.saddleAt e wide big slow uy
  have coeff : |1-β|≤1 := abs_le.mpr ⟨by linarith only [beta.2.1],by linarith only [beta.1]⟩
  have adjust : (1-β)*J≤1 := (le_abs_self _).trans (by rw [abs_mul];exact (mul_le_mul coeff absJ (abs_nonneg J) zero_le_one).trans_eq (one_mul 1))
  have xq := div_pos xp qr
  have qexp : Real.exp t=X/q := eq ▸ Real.exp_log xq
  have pexp : Real.exp (t-J)=X/p := by rw [Real.exp_sub,qexp,Real.exp_log (div_pos pr qr)];field_simp [qr.ne',pr.ne']
  change Real.log (density y (Real.exp (t-J))/density y (Real.exp t))-(1-β)*J≤8*TiltedPrefix.tolerance u at s
  rw [pexp,qexp] at s
  have ratio : Real.log (density y (X/p)/density y (X/q))≤5 := by linarith only [s,tol,adjust]
  have qlarge : 1≤X/q := qexp ▸ Real.one_le_exp (mul_nonneg up.le yp.le)
  have plarge : 1≤X/p := pexp ▸ Real.one_le_exp (by
    dsimp only [t];nlinarith only [mul_le_mul_of_nonneg_left bigY up.le,ub,(abs_le.mp absJ).2])
  have dq := div_pos (SmoothRatios.positive (y:=y) qlarge) xq
  have dp := div_pos (SmoothRatios.positive (y:=y) plarge) (div_pos xp pr)
  exact (div_le_iff₀ dq).mp ((Real.log_le_iff_le_exp (div_pos dp dq)).mp ratio)

end PhysicalParentBand
#print axioms PhysicalParentBand.population
#print axioms PhysicalParentBand.comparable
