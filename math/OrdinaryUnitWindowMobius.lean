module

public import PhysicalSmoothWindow
public import Mathlib.Data.Nat.Size
public import SmoothEuler
public import TotientLoss
public import PhysicalSignedPhase
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

/-! Astra 6.2. The exact Möbius expansion of the pooled ordinary unit-window
count over the physical divided integer intervals. -/
noncomputable section
namespace OrdinaryUnitWindowMobius

open Filter Real Finset SmoothIntervals SmoothRatios ArithmeticFunction
open scoped Classical BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

def population (y x len : ℕ) : Finset ℕ := (Ioc x (x+len)).filter (smooth y)
def count (y x len h : ℕ) : ℝ := ((population y x len).filter (fun n => n.Coprime h)).card

theorem unitIndicator (h n : ℕ) (hp : 0<h) :
    (∑d∈h.divisors,(if d∣n then (μ d:ℝ) else 0))=if n.Coprime h then 1 else 0 := by
  rw [←sum_filter]
  have filter : h.divisors.filter (fun d => d∣n)=(n.gcd h).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    have gz : n.gcd h≠0 := Nat.gcd_ne_zero_right hp.ne'
    constructor
    · intro a
      exact ⟨Nat.dvd_gcd a.2 a.1.1,gz⟩
    · intro a
      exact ⟨⟨a.1.trans (Nat.gcd_dvd_right _ _),hp.ne'⟩,a.1.trans (Nat.gcd_dvd_left _ _)⟩
  rw [filter]
  have z : (∑d∈(n.gcd h).divisors,μ d)=(1:ArithmeticFunction ℤ) (n.gcd h) := by
    rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta]
  have cast := congrArg (fun a : ℤ => (a:ℝ)) z
  simp only [ArithmeticFunction.one_apply,Int.cast_sum] at cast
  by_cases unit : n.Coprime h
  · change n.gcd h=1 at unit
    simpa only [Nat.Coprime,unit,if_true,Int.cast_one] using cast
  · change n.gcd h≠1 at unit
    simpa only [Nat.Coprime,unit,if_false,Int.cast_zero] using cast

theorem divisibleCount (y x len d : ℕ) (dp : 0<d) (sm : smooth y d) :
    ((population y x len).filter (fun n => d∣n)).card=(ScalarPopulations.segment y x len d).card := by
  have eq : (population y x len).filter (fun n => d∣n)=
      (ScalarPopulations.segment y x len d).image (fun k => d*k) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn, k, rk⟩ := mem_filter.mp hn
      obtain ⟨range,ord⟩ := mem_filter.mp hn
      obtain ⟨lo,hi⟩ := mem_Ioc.mp range
      rw [rk] at lo hi
      refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,rk.symm⟩
      · exact (Nat.div_lt_iff_lt_mul dp).mpr (by simpa only [mul_comm] using lo)
      · exact (Nat.le_div_iff_mul_le dp).mpr (by simpa only [mul_comm] using hi)
      · exact Nat.mem_smoothNumbers_of_dvd ord ⟨d,by rw [rk,mul_comm]⟩
    · intro hn
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
      obtain ⟨range,ord⟩ := mem_filter.mp hk
      obtain ⟨lo,hi⟩ := mem_Ioc.mp range
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,dvd_mul_right d k⟩
      · have p := (Nat.div_lt_iff_lt_mul dp).mp lo
        simpa only [mul_comm] using p
      · have p := (Nat.le_div_iff_mul_le dp).mp hi
        simpa only [mul_comm] using p
      · apply Nat.mem_smoothNumbers'.mpr
        intro p pr dv
        exact ((Nat.Prime.dvd_mul pr).mp dv).elim (fun h => Nat.mem_smoothNumbers'.mp sm p pr h)
          (fun h => Nat.mem_smoothNumbers'.mp ord p pr h)
  rw [eq]
  exact card_image_iff.mpr (fun _ _ _ _ z => (Nat.mul_right_inj dp.ne').mp z)

theorem expansion (y x len h : ℕ) (hp : 0<h) :
    count y x len h=∑d∈h.divisors.filter (smooth y),
      (μ d:ℝ)*(Ψ y (((x+len:ℕ):ℝ)/d)-Ψ y ((x:ℝ)/d)) := by
  unfold count
  rw [card_eq_sum_ones]
  push_cast
  rw [sum_filter]
  simp_rw [←unitIndicator h _ hp]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro d hd
  split
  · rename_i smooth
    have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hp
    have z := divisibleCount y x len d dp smooth
    have inner : (∑n∈population y x len,if d∣n then (μ d:ℝ) else 0)=
        (μ d:ℝ)*((ScalarPopulations.segment y x len d).card:ℝ) := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,z,mul_comm]
    simp only [inner,SmoothRatios.actualInterval,Nat.cast_add]
  · rename_i rough
    exact sum_eq_zero (fun n hn => if_neg (fun dN => rough (Nat.mem_smoothNumbers_of_dvd (mem_filter.mp hn).2 dN)))

theorem divisorEuler (g : ArithmeticFunction ℝ) (mult : g.IsMultiplicative)
    (higher : ∀p k : ℕ,p.Prime → 2≤k → g (p^k)=0) {h : ℕ} (hp : 0<h) :
    (∑d∈h.divisors,g d)=∏p∈h.primeFactors,(1+g p) := by
  let f := g*(ζ : ArithmeticFunction ℝ)
  have fm : f.IsMultiplicative := mult.mul isMultiplicative_zeta.natCast
  rw [←coe_mul_zeta_apply, fm.multiplicative_factorization f hp.ne']
  simp only [Finsupp.prod,Nat.support_factorization]
  apply prod_congr rfl
  intro p ph
  have pr := Nat.prime_of_mem_primeFactors ph
  have e : 0<h.factorization p := by
    have ne : p∈h.factorization.support := by rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ne)
  obtain ⟨k,ke⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
  change f (p^h.factorization p)=1+g p
  rw [ke]
  dsimp only [f]
  rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow pr,sum_range_succ',Nat.pow_zero,mult.1,
    sum_range_succ',show p^(0+1)=p by simp]
  suffices h : (∑j∈range k,g (p^(j+1+1)))=0 by
    rw [show (∑j∈range k,g (p^(j+1+1)))=0 from h]
    ring
  exact sum_eq_zero (fun j _ => higher p (j+1+1) pr (by omega))

def weight (y : ℕ) (β : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if smooth y d then (μ d:ℝ)*(d:ℝ)^(-β) else 0,by simp⟩

theorem weightMul (y : ℕ) (β : ℝ) : (weight y β).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  have one : smooth y 1 := Nat.mem_smoothNumbers'.mpr
    (fun p pp pd => False.elim (pp.ne_one (Nat.eq_one_of_dvd_one pd)))
  refine ⟨by simp [weight,one],?_⟩
  intro a b _ _ cop
  have ab : smooth y (a*b) ↔ smooth y a ∧ smooth y b := by
    constructor
    · intro h
      exact ⟨Nat.mem_smoothNumbers_of_dvd h (dvd_mul_right a b),Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left b a)⟩
    · rintro ⟨ha,hb⟩
      apply Nat.mem_smoothNumbers'.mpr
      intro p pp pd
      exact ((Nat.Prime.dvd_mul pp).mp pd).elim (fun pd => Nat.mem_smoothNumbers'.mp ha p pp pd)
        (fun pd => Nat.mem_smoothNumbers'.mp hb p pp pd)
  change (if smooth y (a*b) then (μ (a*b):ℝ)*((a*b:ℕ):ℝ)^(-β) else 0)=
    (if smooth y a then (μ a:ℝ)*(a:ℝ)^(-β) else 0)*(if smooth y b then (μ b:ℝ)*(b:ℝ)^(-β) else 0)
  by_cases ay : smooth y a
  · by_cases by' : smooth y b
    · rw [if_pos (ab.mpr ⟨ay,by'⟩),if_pos ay,if_pos by',
        isMultiplicative_moebius.map_mul_of_coprime cop,Int.cast_mul,Nat.cast_mul,
        mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    · rw [if_neg (fun z => by' (ab.mp z).2),if_neg by',mul_zero]
  · rw [if_neg (fun z => ay (ab.mp z).1),if_neg ay,zero_mul]

theorem signedEuler (y h : ℕ) (hp : 0<h) (β : ℝ) :
    (∑d∈h.divisors.filter (smooth y),(μ d:ℝ)*(d:ℝ)^(-β))=
      ∏p∈h.primeFactors.filter (fun p => p≤y),(1-(p:ℝ)^(-β)) := by
  have hi (p k : ℕ) (pr : p.Prime) (ge : 2≤k) : weight y β (p^k)=0 := by
    change (if smooth y (p^k) then (μ (p^k):ℝ)*((p^k:ℕ):ℝ)^(-β) else 0)=0
    rw [moebius_apply_prime_pow pr (by omega : k≠0)]
    simp only [if_neg (by omega : k≠1),Int.cast_zero,zero_mul,ite_self]
  rw [sum_filter,show (∑d∈h.divisors,if smooth y d then (μ d:ℝ)*(d:ℝ)^(-β) else 0)=
    ∑d∈h.divisors,weight y β d by rfl,divisorEuler _ (weightMul y β) hi hp,prod_filter]
  apply prod_congr rfl
  intro p ph
  have pr := Nat.prime_of_mem_primeFactors ph
  have sy : smooth y p ↔ p≤y := by
    constructor
    · intro s
      have z := Nat.mem_smoothNumbers'.mp s p pr (dvd_refl p)
      omega
    · intro z
      apply Nat.mem_smoothNumbers'.mpr
      intro l lp ld
      have eq := (Nat.prime_dvd_prime_iff_eq lp pr).mp ld
      omega
  change 1+(if smooth y p then (μ p:ℝ)*(p:ℝ)^(-β) else 0)=_
  rw [moebius_apply_prime pr]
  by_cases py : p≤y
  · rw [if_pos (sy.mpr py),if_pos py]
    simp [sub_eq_add_neg]
  · rw [if_neg (fun z => py (sy.mp z)),if_neg py,add_zero]

def absWeight (y : ℕ) (β : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => |weight y β d|,by simp⟩

theorem absoluteEuler (y h : ℕ) (hp : 0<h) (β : ℝ) :
    (∑d∈h.divisors.filter (smooth y),|(μ d:ℝ)| *(d:ℝ)^(-β))=
      ∏p∈h.primeFactors.filter (fun p => p≤y),(1+(p:ℝ)^(-β)) := by
  have multi : (absWeight y β).IsMultiplicative := by
    refine ⟨?_,?_⟩
    · change |weight y β 1|=1
      rw [(weightMul y β).1,abs_one]
    · intro a b cop
      change |weight y β (a*b)|=|weight y β a| *|weight y β b|
      rw [(weightMul y β).map_mul_of_coprime cop,abs_mul]
  have hi (p k : ℕ) (pr : p.Prime) (ge : 2≤k) : absWeight y β (p^k)=0 := by
    change |if smooth y (p^k) then (μ (p^k):ℝ)*((p^k:ℕ):ℝ)^(-β) else 0|=0
    rw [moebius_apply_prime_pow pr (by omega : k≠0)]
    simp only [if_neg (by omega : k≠1),Int.cast_zero,zero_mul,ite_self,abs_zero]
  have h_eq (d : ℕ) : absWeight y β d=(if smooth y d then |(μ d:ℝ)| *(d:ℝ)^(-β) else 0) := by
    change |if smooth y d then (μ d:ℝ)*(d:ℝ)^(-β) else 0|=_
    by_cases sm : smooth y d
    · rw [if_pos sm,if_pos sm,abs_mul,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
    · rw [if_neg sm,if_neg sm,abs_zero]
  rw [sum_filter,←show (∑d∈h.divisors,absWeight y β d)=_ from sum_congr rfl (fun d _ => h_eq d),
    divisorEuler _ multi hi hp,prod_filter]
  apply prod_congr rfl
  intro p ph
  have pr := Nat.prime_of_mem_primeFactors ph
  have sy : smooth y p ↔ p≤y := by
    constructor
    · intro s
      have z := Nat.mem_smoothNumbers'.mp s p pr (dvd_refl p)
      omega
    · intro z
      apply Nat.mem_smoothNumbers'.mpr
      intro l lp ld
      have eq := (Nat.prime_dvd_prime_iff_eq lp pr).mp ld
      omega
  rw [h_eq,moebius_apply_prime pr]
  by_cases py : p≤y
  · rw [if_pos (sy.mpr py),if_pos py]
    norm_num
  · rw [if_neg (fun z => py (sy.mp z)),if_neg py,add_zero]

theorem differenceRange (y x len d : ℕ) :
    0≤Ψ y (((x+len:ℕ):ℝ)/d)-Ψ y ((x:ℝ)/d) ∧
    Ψ y (((x+len:ℕ):ℝ)/d)-Ψ y ((x:ℝ)/d)≤((x+len:ℕ):ℝ)/d := by
  rw [←SmoothRatios.actualInterval]
  refine ⟨Nat.cast_nonneg _,?_⟩
  have h : ScalarPopulations.segment y x len d⊆Ioc 0 ((x+len)/d) := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt lo,hi⟩
  have z : ((ScalarPopulations.segment y x len d).card:ℝ)≤((Ioc 0 ((x+len)/d)).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card h)
  rw [Nat.card_Ioc,Nat.sub_zero] at z
  exact z.trans Nat.cast_div_le

/-- The exact ordinary unit count obtained from the primary smooth short
interval theorem. The only guard on retained Möbius divisors is their
logarithmic displacement from the same physical anchor. -/
theorem shortWindow (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀ (e x len h A : ℕ),64≤e → 0<x → 0<len → 0<h →
    let y : ℕ := 2^e
    let Y := log (y:ℝ)
    let X := exp (u*Y)
    let β := saddle e (u*Y)
    let r := (len:ℝ)/x
    let Q := h.divisors.filter (smooth y)
    let L := r*Ψ y X*exp (-β*log (X/x))
    let Tail := Q.filter (fun d => A<d)
    u≤Y → Y≤u^4 → exp (-(TiltedLimits.eta u))≤r → r≤1/u →
    (∀d∈Q,d≤A → |log (X/((x:ℝ)/d))|≤Y*(TiltedPrimeBand.L u)^5) →
    L*( (∏p∈h.primeFactors.filter (fun p => p≤y),(1-(p:ℝ)^(-β)))-
      PhysicalSmoothWindow.precision u*(∏p∈h.primeFactors.filter (fun p => p≤y),(1+(p:ℝ)^(-β)))-
      (∑d∈Tail,|(μ d:ℝ)| *(d:ℝ)^(-β)))-
      ((x+len:ℕ):ℝ)*(∑d∈Tail,|(μ d:ℝ)| /(d:ℝ))≤count y x len h := by
  filter_upwards [PhysicalSmoothWindow.fromRH rh,eventually_ge_atTop (1:ℝ)] with u window u1
  intro e x len h A e64 xp lenp hp y Y X β r Q L Tail uY Yu rL rU shift
  let κ := PhysicalSmoothWindow.precision u
  let b (d : ℕ) := (μ d:ℝ)*(d:ℝ)^(-β)
  let a (d : ℕ) := |(μ d:ℝ)| *(d:ℝ)^(-β)
  let τ (d : ℕ) := |(μ d:ℝ)| /(d:ℝ)
  let V (d : ℕ) := Ψ y (((x+len:ℕ):ℝ)/d)-Ψ y ((x:ℝ)/d)
  have Xp : 0<X := exp_pos _
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have r0 : 0≤r := (div_pos (Nat.cast_pos.mpr lenp) xr).le
  have Ψ0 : 0≤Ψ y X := Nat.cast_nonneg _
  have L0 : 0≤L := mul_nonneg (mul_nonneg r0 Ψ0) (exp_pos _).le
  have κ0 : 0≤κ := by
    have C4 := TiltedMoments.constantNonneg 3
    dsimp only [κ,PhysicalSmoothWindow.precision,PhysicalSmoothWindow.constant,
      TiltedCentralScale.errorConst,TiltedCentralScale.k4,TiltedCentralScale.k3]
    positivity
  have product (d : ℕ) (hd : d∈Q) (small : d≤A) :
      |V d-L*(d:ℝ)^(-β)|≤(L*(d:ℝ)^(-β))*κ := by
    let J := log (X/((x:ℝ)/d))
    have dp : 0<d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hp
    have dr : 0<(d:ℝ) := Nat.cast_pos.mpr dp
    have zx : X*exp (-J)=(x:ℝ)/d := by
      rw [show -J=-(log (X/((x:ℝ)/d))) by rfl,exp_neg,exp_log (div_pos Xp (div_pos xr dr))]
      field_simp [Xp.ne',xr.ne',dr.ne'] <;> ring
    have zlen : (1+r)*X*exp (-J)=((x+len:ℕ):ℝ)/d := by
      rw [mul_assoc,zx,Nat.cast_add]
      dsimp only [r]
      field_simp [xr.ne',dr.ne']
    have jEq : J=log (X/(x:ℝ))+log (d:ℝ) := by
      dsimp only [J]
      rw [log_div Xp.ne' (div_pos xr dr).ne',log_div xr.ne' dr.ne',log_div Xp.ne' xr.ne']
      ring
    have rz : r*Ψ y X*exp (-β*J)=L*(d:ℝ)^(-β) := by
      dsimp only [L]
      rw [jEq,mul_add,exp_add,rpow_def_of_pos dr]
      ring_nf
    have z := (window e r J e64 uY Yu rL rU (shift d hd small)).2
    change |Ψ y ((1+r)*X*exp (-J))-Ψ y (X*exp (-J))-r*Ψ y X*exp (-β*J)|≤
      r*Ψ y X*exp (-β*J)*κ at z
    rwa [zlen,zx,rz] at z
  have point (d : ℕ) (hd : d∈Q) :
      L*b d-L*κ*a d-(if A<d then L*a d+((x+len:ℕ):ℝ)*τ d else 0)≤(μ d:ℝ)*V d := by
    have tilt (d : ℕ) : 0≤(d:ℝ)^(-β) := rpow_nonneg (Nat.cast_nonneg _) _
    have a0 : 0≤a d := mul_nonneg (abs_nonneg _) (tilt _)
    by_cases large : A<d
    · obtain ⟨v0,vU⟩ := differenceRange y x len d
      change 0≤V d at v0
      change V d≤((x+len:ℕ):ℝ)/d at vU
      have down : -(((x+len:ℕ):ℝ)*τ d)≤(μ d:ℝ)*V d := by
        have p := mul_le_mul_of_nonneg_right (neg_abs_le (μ d:ℝ)) v0
        have q := mul_le_mul_of_nonneg_left vU (abs_nonneg (μ d:ℝ))
        calc
          _ = -(|(μ d:ℝ)| *(((x+len:ℕ):ℝ)/d)) := by dsimp only [τ];ring
          _ ≤ -|(μ d:ℝ)| *V d := by linarith only [q]
          _ ≤ _ := p
      have control : b d≤a d := mul_le_mul_of_nonneg_right (le_abs_self _) (tilt d)
      have q := mul_le_mul_of_nonneg_left control L0
      rw [if_pos large]
      nlinarith only [down,q,mul_nonneg (mul_nonneg L0 κ0) a0]
    · have bound := product d hd (le_of_not_gt large)
      have r := mul_le_mul_of_nonneg_left bound (abs_nonneg (μ d:ℝ))
      have s := neg_abs_le ((μ d:ℝ)*(V d-L*(d:ℝ)^(-β)))
      rw [abs_mul] at s
      rw [if_neg large]
      dsimp only [a,b]
      nlinarith only [r,s]
  have lower := sum_le_sum (s:=Q) point
  simp only [sum_sub_distrib,←mul_sum,←sum_filter] at lower
  rw [sum_add_distrib,←mul_sum,←mul_sum] at lower
  change _≤count y x len h
  rw [expansion y x len h hp]
  change _≤∑d∈Q,(μ d:ℝ)*V d
  rw [←signedEuler y h hp β,←absoluteEuler y h hp β]
  dsimp only [Tail,a,b,τ,κ] at lower
  convert lower using 1
  ring

theorem unitPool (y x len h : ℕ) :
    (∑n∈PhasePooling.pool (x+1) len h 1,ScalarPopulations.ordinary y n)=count y x len h := by
  unfold ScalarPopulations.ordinary count
  rw [←sum_filter]
  have e : (PhasePooling.pool (x+1) len h 1).filter (smooth y)=
      (population y x len).filter (fun n => n.Coprime h) := by
    ext k
    simp only [PhasePooling.pool,population,mem_filter,mem_Ico,mem_Ioc,Nat.Coprime]
    constructor
    · rintro ⟨⟨⟨p,q⟩,u⟩,s⟩
      exact ⟨⟨⟨by omega,by omega⟩,s⟩,u⟩
    · rintro ⟨⟨⟨p,q⟩,s⟩,u⟩
      exact ⟨⟨⟨by omega,by omega⟩,u⟩,s⟩
  rw [e,sum_const,nsmul_eq_mul,mul_one]

theorem ordinaryPhaseLower (grh : CharacterAbel.GRH) :
    ∃ C : ℝ,0≤C ∧ ∀ (y x len h a : ℕ) (d : ℝ),0<h → a.Coprime h →
    (len:ℝ)*d*((h.totient:ℝ)/h)/4≤count y x len h →
    PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C h x len≤((len:ℝ)/h)*d/8 →
    ((len:ℝ)/h)*d/8≤∑n∈ProgressionSieve.progression (x+1) len h a,ScalarPopulations.ordinary y n := by
  obtain ⟨C,C0,raw⟩ := PhysicalSignedPhase.rawPhase grh
  refine ⟨C,C0,?_⟩
  intro y x len h a d hp unit pooled debt
  let S := ∑n∈ProgressionSieve.progression (x+1) len h a,ScalarPopulations.ordinary y n
  have φ : 0<(h.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)
  have phase := raw y x len h a (.ordinary (y:=y)) hp
  have gcd : a.gcd h=1 := unit
  dsimp only [PhysicalSignedPhase.Test.read] at phase
  rw [gcd,Nat.div_one,unitPool] at phase
  have lo : ((len:ℝ)/h)*d/4≤count y x len h/(h.totient:ℝ) := by
    apply (le_div_iff₀ φ).mpr
    convert pooled using 1
    ring
  have b := (abs_le.mp phase).1
  change -PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C h x len≤S-count y x len h/(h.totient:ℝ) at b
  change ((len:ℝ)/h)*d/8≤S
  linarith only [lo,b,debt]

theorem anchorLower (y x len : ℕ) {X β : ℝ} (xp : 0<x) (xX : (x:ℝ)≤X) (β1 : β≤1) :
    (len:ℝ)*(Ψ y X/X)≤((len:ℝ)/x)*Ψ y X*exp (-β*log (X/x)) := by
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have Xp := xr.trans_le xX
  have r0 := div_pos Xp xr
  have r1 := (one_le_div xr).mpr xX
  have Λ0 : 0≤(len:ℝ)*(Ψ y X/X) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) Xp.le)
  calc
    _ ≤ (len:ℝ)*(Ψ y X/X)*exp ((1-β)*log (X/x)) :=
      le_mul_of_one_le_right Λ0 (one_le_exp (mul_nonneg (sub_nonneg.mpr β1) (log_nonneg r1)))
    _ = _ := by
      rw [sub_mul,one_mul,sub_eq_add_neg,←neg_mul,exp_add,exp_log r0]
      field_simp [Xp.ne',xr.ne'] <;> ring

/-- The remaining arithmetic comparison after the exact short-window
expansion is a bound on the two divisor tails and the two Euler products. -/
theorem payEuler {L d q s w r e : ℝ} (d0 : 0≤d) (q0 : 0≤q) (scale : d≤L)
    (euler : q/2≤s) (cuts : w+r≤q/8) (raw : e≤d*q/8) :
    d*q/4≤L*(s-w-r)-e := by
  have z : 3*q/8≤s-w-r := by linarith only [euler,cuts]
  have t := mul_le_mul scale z (by linarith only [q0] : 0≤3*q/8) (d0.trans scale)
  nlinarith only [t,raw]

theorem tailEuler (y h A : ℕ) (hp : 0<h) (Ap : 0<A) (β γ : ℝ) (le : γ≤β) :
    (∑d∈(h.divisors.filter (smooth y)).filter (fun d => A<d),|(μ d:ℝ)| *(d:ℝ)^(-β))≤
      (A:ℝ)^(γ-β)*(∏p∈h.primeFactors.filter (fun p => p≤y),(1+(p:ℝ)^(-γ))) := by
  let Q := h.divisors.filter (smooth y)
  let T := Q.filter (fun d => A<d)
  let f := fun d : ℕ => |(μ d:ℝ)| *(d:ℝ)^(-γ)
  let c := (A:ℝ)^(γ-β)
  have c0 : 0≤c := rpow_nonneg (Nat.cast_nonneg _) _
  have f0 (d : ℕ) : 0≤f d := mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)
  have point (d : ℕ) (hd : d∈T) : |(μ d:ℝ)| *(d:ℝ)^(-β)≤c*f d := by
    have alt : (A:ℝ)≤d := Nat.cast_le.mpr (mem_filter.mp hd).2.le
    have dr : 0<(d:ℝ) := (Nat.cast_pos.mpr Ap).trans_le alt
    have z := rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr Ap) alt (sub_nonpos.mpr le)
    change (d:ℝ)^(γ-β)≤c at z
    have eq : (d:ℝ)^(-β)=(d:ℝ)^(γ-β)*(d:ℝ)^(-γ) := by
      rw [←rpow_add dr]
      congr 1
      ring
    rw [eq]
    have rr := mul_le_mul_of_nonneg_right z (rpow_nonneg dr.le (-γ))
    exact (mul_le_mul_of_nonneg_left rr (abs_nonneg _)).trans_eq (by dsimp only [f];ring)
  change (∑d∈T,_)≤_
  calc
    _ ≤ ∑d∈T,c*f d := sum_le_sum point
    _ = c*(∑d∈T,f d) := (mul_sum ..).symm
    _ ≤ c*(∑d∈Q,f d) := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => f0 d)) c0
    _ = _ := by rw [absoluteEuler y h hp γ]

theorem twoTails (y h A : ℕ) (hp : 0<h) (Ap : 0<A) (β : ℝ) (βL : 3/4≤β) :
    let T := (h.divisors.filter (smooth y)).filter (fun d => A<d)
    let S := ∏p∈h.primeFactors.filter (fun p => p≤y),(1+(p:ℝ)^(-(1/2:ℝ)))
    (∑d∈T,|(μ d:ℝ)| *(d:ℝ)^(-β))≤(A:ℝ)^(-(1/4:ℝ))*S ∧
    (∑d∈T,|(μ d:ℝ)| /(d:ℝ))≤(A:ℝ)^(-(1/2:ℝ))*S := by
  intro T S
  have S0 : 0≤S := prod_nonneg (fun p _ => add_nonneg zero_le_one (rpow_nonneg (Nat.cast_nonneg p) _))
  have tilt := tailEuler y h A hp Ap β (1/2) (by linarith only [βL])
  have raw := tailEuler y h A hp Ap 1 (1/2) (by norm_num)
  refine ⟨tilt.trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr Ap) (by linarith only [βL])) S0),?_⟩
  rw [show (1/2:ℝ)-1= -(1/2) by norm_num] at raw
  simpa only [T,S,rpow_neg_one,div_eq_mul_inv] using raw

theorem prodLoss {ι : Type*} (S : Finset ι) (u : ι→ℝ)
    (bound : ∀i∈S,0≤u i ∧ u i≤1) :
    1-(∑i∈S,u i)≤∏i∈S,(1-u i) := by
  induction' S using Finset.induction_on with i S hs ih
  · simp
  ·
    have s := ih (fun j hj => bound j (mem_insert_of_mem hj))
    have get := bound i (mem_insert_self i S)
    have N := sum_nonneg (s:=S) (fun j hj => (bound j (mem_insert_of_mem hj)).1)
    rw [sum_insert hs,prod_insert hs]
    have p := mul_le_mul_of_nonneg_left s (sub_nonneg.mpr get.2)
    nlinarith only [p,mul_nonneg get.1 N]

theorem phiProduct (h : ℕ) (hp : 0<h) :
    (h.totient:ℝ)/h=∏p∈h.primeFactors,(1-1/(p:ℝ)) := by
  have val := congrArg (fun a : ℚ => (a:ℝ)) (Nat.totient_eq_mul_prod_factors h)
  push_cast at val
  simp_rw [one_div]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr (by simpa only [mul_comm] using val)

/-- A perturbative estimate with the exact φ(h)/h for all positive h. -/
theorem correctedEuler (y h : ℕ) (hp : 0<h) {β : ℝ} (βp : 0<β) (β1 : β≤1)
    (small : (∑p∈h.primeFactors.filter (fun p => p≤y),((p:ℝ)^(-β)-1/(p:ℝ)))≤1/4) :
    ((h.totient:ℝ)/h)/2≤∏p∈h.primeFactors.filter (fun p => p≤y),(1-(p:ℝ)^(-β)) := by
  let S := h.primeFactors.filter (fun p => p≤y)
  let v := fun p : ℕ => (1:ℝ)/p
  let t := fun p : ℕ => (p:ℝ)^(-β)
  let u := fun p : ℕ => (t p-v p)/(1-v p)
  have vals (p : ℕ) (ph : p∈h.primeFactors) : 0≤v p ∧ v p≤1/2 ∧ v p≤t p ∧ t p≤1 := by
    have pp := (Nat.prime_of_mem_primeFactors ph).pos
    have p2 : (2:ℝ)≤p := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors ph).two_le
    have p1 : (1:ℝ)≤p := (by norm_num : (1:ℝ)≤2).trans p2
    have vL : 0≤v p := (div_pos zero_lt_one (Nat.cast_pos.mpr pp)).le
    have vU : v p≤1/2 := one_div_le_one_div_of_le (by norm_num) p2
    have b : v p≤t p := by
      change 1/(p:ℝ)≤(p:ℝ)^(-β)
      rw [one_div,←rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le p1 (by linarith only [β1])
    exact ⟨vL,vU,b,rpow_le_one_of_one_le_of_nonpos p1 (neg_nonpos.mpr βp.le)⟩
  have vd (p : ℕ) (ph : p∈h.primeFactors) : 0<1-v p := by
    linarith only [(vals p ph).2.1]
  have bd (p : ℕ) (ph : p∈S) : 0≤u p ∧ u p≤1 := by
    have P := (mem_filter.mp ph).1
    obtain ⟨_,_,q,w⟩ := vals p P
    change 0≤(t p-v p)/(1-v p) ∧ (t p-v p)/(1-v p)≤1
    exact ⟨div_nonneg (sub_nonneg.mpr q) (vd p P).le,
      (div_le_iff₀ (vd p P)).mpr (by linarith only [w])⟩
  have sum : (∑p∈S,u p)≤1/2 := by
    have per (p : ℕ) (ph : p∈S) : u p≤2*(t p-v p) := by
      have pp := (mem_filter.mp ph).1
      have ⟨_,q,a,_⟩ := vals p pp
      apply (div_le_iff₀ (vd p pp)).mpr
      have z := mul_le_mul_of_nonneg_left (show 0≤1-2*v p by linarith only [q]) (sub_nonneg.mpr a)
      nlinarith only [z]
    have z := sum_le_sum per
    rw [←mul_sum] at z
    have small' : (∑p∈S,(t p-v p))≤1/4 := small
    linarith only [z,small']
  have loss : 1/2≤∏p∈S,(1-u p) := by
    refine le_trans ?_ (prodLoss S u bd)
    linarith only [sum]
  have all : (∏p∈h.primeFactors,(1-v p))≤∏p∈S,(1-v p) := by
    have part := Finset.prod_sdiff (s₁:=S) (s₂:=h.primeFactors) (f:=fun p => 1-v p) (filter_subset _ _)
    rw [←part]
    have rest : (∏p∈h.primeFactors \ S,(1-v p))≤1 := by
      apply prod_le_one₀
      · exact fun p pp => (vd p (mem_sdiff.mp pp).1).le
      · exact fun p pp => by linarith only [(vals p (mem_sdiff.mp pp).1).1]
    exact mul_le_of_le_one_left (prod_nonneg (fun p pp => (vd p (mem_filter.mp pp).1).le)) rest
  have eq : (∏p∈S,(1-t p))=(∏p∈S,(1-v p))*(∏p∈S,(1-u p)) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p ph
    dsimp only [u]
    field_simp [(vd p (mem_filter.mp ph).1).ne'] <;> ring
  change ((h.totient:ℝ)/h)/2≤∏p∈S,(1-t p)
  rw [eq,phiProduct h hp]
  have pos : 0≤∏p∈h.primeFactors,(1-v p) := prod_nonneg (fun p pp => (vd p pp).le)
  calc
    _ = (∏p∈h.primeFactors,(1-v p))*(1/2) := by ring
    _ ≤ _ := mul_le_mul all loss (by norm_num) (pos.trans all)

theorem primeReciprocal {S : Finset ℕ} {A : ℕ} (Ap : 0<A)
    (sub : S⊆(A+1).primesBelow) :
    (∑p∈S,1/(p:ℝ))≤exp 1*log (1+log (2*(A:ℝ))) := by
  let t := 1/log (2*(A:ℝ))
  have A0 : (1:ℝ)≤A := Nat.one_le_cast.mpr Ap
  have a1 : 1<2*(A:ℝ) := by linarith only [A0]
  have lg : 0<log (2*(A:ℝ)) := log_pos a1
  have tp : 0<t := div_pos zero_lt_one lg
  have f0 (p : ℕ) : 0≤(p:ℝ)^(-1-t) := rpow_nonneg (Nat.cast_nonneg _) _
  have term (p : ℕ) (ph : p∈S) : 1/(p:ℝ)≤exp 1*(p:ℝ)^(-1-t) := by
    have ph := sub ph
    have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesBelow ph).pos
    have top : (p:ℝ)≤2*A := by
      have z : (p:ℝ)≤A := Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow ph))
      exact z.trans (by linarith only [A0])
    have l := mul_le_mul_of_nonneg_left (log_le_log p0 top) tp.le
    have lt : t*log (2*(A:ℝ))=1 := div_mul_cancel₀ _ lg.ne'
    rw [lt] at l
    have k : (p:ℝ)^t≤exp 1 := by rwa [rpow_def_of_pos p0,exp_le_exp,mul_comm]
    have eq : 1/(p:ℝ)=(p:ℝ)^t*(p:ℝ)^(-1-t) := by
      rw [←rpow_add p0,show t+(-1-t)=(-1:ℝ) by ring,rpow_neg_one,one_div]
    rw [eq]
    exact mul_le_mul_of_nonneg_right k (f0 p)
  have z := sum_le_sum term
  rw [←mul_sum] at z
  have sums := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => f0 p)
  have K : (∑p∈S,(p:ℝ)^(-1-t))≤log (1+log (2*(A:ℝ))) := by
    have e := (SmoothEuler.reciprocalLower A (show -1-t<0 by linarith only [tp])).trans
      (log_le_log (SmoothEuler.eulerPos A (show -1-t<0 by linarith only [tp])) (SmoothEuler.rightEuler A tp))
    have id : (1+1/t)=1+log (2*(A:ℝ)) := by
      dsimp only [t]
      field_simp [lg.ne']
    rw [id] at e
    exact sums.trans e
  exact z.trans (mul_le_mul_of_nonneg_left K (exp_pos _).le)

/-- Uniform perturbation from the unweighted prime reciprocals with respect
to an arbitrary cutoff. -/
theorem tiltDeviation (y h A : ℕ) (hp : 0<h) (Ap : 0<A) {β : ℝ} (βp : 0<β) (β1 : β≤1) :
    (∑p∈h.primeFactors.filter (fun p => p≤y),((p:ℝ)^(-β)-1/(p:ℝ)))≤
      (exp ((1-β)*log (2*(A:ℝ)))-1)*(exp 1*log (1+log (2*(A:ℝ))))+
      (h.size:ℝ)*(A:ℝ)^(-β) := by
  let S := h.primeFactors.filter (fun p => p≤y)
  let a := S.filter (fun p => p≤A)
  let b := S.filter (fun p => ¬p≤A)
  let f := fun p : ℕ => (p:ℝ)^(-β)-1/(p:ℝ)
  let B := exp ((1-β)*log (2*(A:ℝ)))-1
  have A1 : (1:ℝ)≤A := Nat.one_le_cast.mpr Ap
  have log0 : 0≤log (2*(A:ℝ)) := log_nonneg (by linarith only [A1])
  have B0 : 0≤B := sub_nonneg.mpr (one_le_exp (mul_nonneg (sub_nonneg.mpr β1) log0))
  have small (p : ℕ) (pa : p∈a) : f p≤B*(1/(p:ℝ)) := by
    have ps := (mem_filter.mp pa).1
    have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp ps).1
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr pr.pos
    have lt : (p:ℝ)≤2*(A:ℝ) :=
      (Nat.cast_le.mpr (mem_filter.mp pa).2).trans (by linarith only [A1])
    have e := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (log_le_log pp lt) (sub_nonneg.mpr β1))
    have z : f p=(exp ((1-β)*log (p:ℝ))-1)*(1/(p:ℝ)) := by
      dsimp only [f]
      have en : exp ((1-β)*log (p:ℝ))=(p:ℝ)^(1-β) := by
        rw [rpow_def_of_pos pp,mul_comm]
      have g : 1/(p:ℝ)=(p:ℝ)^(-1:ℝ) := by rw [rpow_neg_one,one_div]
      rw [sub_mul,one_mul,en,g,←rpow_add pp,show 1-β+(-1:ℝ)= -β by ring]
    rw [z]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right e _) (div_nonneg zero_le_one pp.le)
  have smallSum := sum_le_sum (s:=a) small
  rw [←mul_sum] at smallSum
  have sub : a⊆(A+1).primesBelow := by
    intro p pa
    have ps := (mem_filter.mp pa).1
    exact Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_of_le (mem_filter.mp pa).2,Nat.prime_of_mem_primeFactors (mem_filter.mp ps).1⟩
  have aSum := smallSum.trans (mul_le_mul_of_nonneg_left (primeReciprocal Ap sub) B0)
  have large (p : ℕ) (pb : p∈b) : f p≤(A:ℝ)^(-β) := by
    have z : (A:ℝ)≤p := Nat.cast_le.mpr (Nat.le_of_lt (lt_of_not_ge (mem_filter.mp pb).2))
    exact (sub_le_self _ (div_nonneg zero_le_one (Nat.cast_nonneg _))).trans
      (rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr Ap) z (neg_nonpos.mpr βp.le))
  have bSum := sum_le_sum (s:=b) large
  simp only [sum_const,nsmul_eq_mul] at bSum
  have cb : (b.card:ℝ)≤(h.size:ℝ) := Nat.cast_le.mpr
    ((card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans (TotientLoss.primeCount h hp).le)
  have total := add_le_add aSum (bSum.trans (mul_le_mul_of_nonneg_right cb (rpow_nonneg (Nat.cast_nonneg _) _)))
  change (∑p∈S,f p)≤_
  rw [show (∑p∈S,f p)=(∑p∈a,f p)+(∑p∈b,f p) from (sum_filter_add_sum_filter_not S (fun p => p≤A) f).symm]
  exact total

theorem halfPower {x : ℝ} (xp : 0<x) : x^(-(1/2:ℝ))=1/sqrt x := by
  simp only [rpow_neg xp.le,sqrt_eq_rpow,one_div]

theorem sumHalfPower (A : ℕ) :
    (∑p∈Ico 1 (A+1),(p:ℝ)^(-(1/2:ℝ)))≤2*sqrt A := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  have step (i : ℕ) :
      ((i+1:ℕ):ℝ)^(-(1/2:ℝ))≤2*(sqrt ((i+1:ℕ):ℝ)-sqrt (i:ℝ)) := by
    rw [Nat.cast_add,Nat.cast_one,halfPower (by positivity)]
    let x := sqrt ((i:ℝ)+1)
    let y := sqrt (i:ℝ)
    have X : 0<x := sqrt_pos.mpr (by positivity)
    have xy : y≤x := sqrt_le_sqrt (by linarith)
    have x2 := sq_sqrt (show 0≤(i:ℝ)+1 by positivity)
    have y2 := sq_sqrt (show 0≤(i:ℝ) by exact Nat.cast_nonneg _)
    have g : (x-y)*(x+y)=1 := by
      calc
        _ = x^2-y^2 := by ring
        _ = 1 := by dsimp only [x,y];rw [x2,y2];ring
    have v := mul_le_mul_of_nonneg_left (show x+y≤2*x by linarith only [xy]) (sub_nonneg.mpr xy)
    change 1/x≤2*(x-y)
    apply (div_le_iff₀ X).mpr
    nlinarith only [g,v]
  have t := sum_le_sum (s:=range A) (fun i _ => step i)
  rw [←mul_sum,sum_range_sub (fun i : ℕ => sqrt (i:ℝ)),Nat.cast_zero,sqrt_zero,sub_zero] at t
  simpa only [Nat.add_comm 1] using t

/-- A bound for the half-power product that pays both omitted divisor tails. -/
theorem tailProduct (y h : ℕ) (hp : 0<h) :
    (∏p∈h.primeFactors.filter (fun p => p≤y),(1+(p:ℝ)^(-(1/2:ℝ))))≤exp (3*sqrt (h.size:ℝ)) := by
  let S := h.primeFactors.filter (fun p => p≤y)
  let A := h.size
  let a := S.filter (fun p => p≤A)
  let b := S.filter (fun p => ¬p≤A)
  let f := fun p : ℕ => (p:ℝ)^(-(1/2:ℝ))
  have Ap : 0<(A:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr hp)
  have f0 (p : ℕ) : 0≤f p := rpow_nonneg (Nat.cast_nonneg _) _
  have asub : a⊆Ico 1 (A+1) := by
    intro p pa
    have p0 := (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp pa).1).1).pos
    exact mem_Ico.mpr ⟨p0,Nat.lt_succ_of_le (mem_filter.mp pa).2⟩
  have aSum := (sum_le_sum_of_subset_of_nonneg asub (fun p _ _ => f0 p)).trans (sumHalfPower A)
  have bSum : (∑p∈b,f p)≤sqrt A := by
    have per (p : ℕ) (pb : p∈b) : f p≤(A:ℝ)^(-(1/2:ℝ)) := by
      exact rpow_le_rpow_of_nonpos Ap
        (Nat.cast_le.mpr (lt_of_not_ge (mem_filter.mp pb).2).le) (by norm_num)
    have z := sum_le_sum (s:=b) per
    simp only [sum_const,nsmul_eq_mul] at z
    have C : (b.card:ℝ)≤A := Nat.cast_le.mpr
      ((card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans (TotientLoss.primeCount h hp).le)
    have id : (A:ℝ)*(A:ℝ)^(-(1/2:ℝ))=sqrt A := by
      rw [halfPower Ap,mul_one_div,div_eq_iff (sqrt_pos.mpr Ap).ne',←pow_two,sq_sqrt Ap.le]
    exact z.trans ((mul_le_mul_of_nonneg_right C (f0 A)).trans_eq id)
  have split := sum_filter_add_sum_filter_not S (fun p => p≤A) f
  change (∑p∈a,f p)+(∑p∈b,f p)=(∑p∈S,f p) at split
  have sum : (∑p∈S,f p)≤3*sqrt A := by
    rw [←split]
    linarith only [aSum,bSum]
  have per (p : ℕ) : 1+f p≤exp (f p) := by linarith only [add_one_le_exp (f p)]
  change (∏p∈S,(1+f p))≤_
  exact (prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (f0 p)) (fun p _ => per p)).trans
    (by rw [←exp_sum];exact exp_le_exp.mpr sum)

theorem sumTilt (y h A : ℕ) (hp : 0<h) (Ap : 0<A) {β : ℝ} (βp : 0<β) (β1 : β≤1) :
    (∑p∈h.primeFactors.filter (fun p => p≤y),(p:ℝ)^(-β))≤
      exp ((1-β)*log (2*(A:ℝ)))*(exp 1*log (1+log (2*(A:ℝ))))+
      (h.size:ℝ)*(A:ℝ)^(-β) := by
  let S := h.primeFactors.filter (fun p => p≤y)
  let a := S.filter (fun p => p≤A)
  let b := S.filter (fun p => ¬p≤A)
  let f := fun p : ℕ => (p:ℝ)^(-β)
  let B := exp ((1-β)*log (2*(A:ℝ)))
  have A1 : (1:ℝ)≤A := Nat.one_le_cast.mpr Ap
  have small (p : ℕ) (pa : p∈a) : f p≤B*(1/(p:ℝ)) := by
    have ps := (mem_filter.mp pa).1
    have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp ps).1
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr pr.pos
    have lt : (p:ℝ)≤2*(A:ℝ) :=
      (Nat.cast_le.mpr (mem_filter.mp pa).2).trans (by linarith only [A1])
    have e := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (log_le_log pp lt) (sub_nonneg.mpr β1))
    have en : exp ((1-β)*log (p:ℝ))=(p:ℝ)^(1-β) := by
      rw [rpow_def_of_pos pp,mul_comm]
    have eq : f p=(exp ((1-β)*log (p:ℝ)))*(1/(p:ℝ)) := by
      dsimp only [f]
      rw [en,one_div,←rpow_neg_one,←rpow_add pp,show 1-β+(-1:ℝ)= -β by ring]
    rw [eq]
    exact mul_le_mul_of_nonneg_right e (div_nonneg zero_le_one pp.le)
  have smallSum := sum_le_sum (s:=a) small
  rw [←mul_sum] at smallSum
  have sub : a⊆(A+1).primesBelow := by
    intro p pa
    have ps := (mem_filter.mp pa).1
    exact Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_of_le (mem_filter.mp pa).2,Nat.prime_of_mem_primeFactors (mem_filter.mp ps).1⟩
  have aSum := smallSum.trans (mul_le_mul_of_nonneg_left (primeReciprocal Ap sub) (exp_pos _).le)
  have large (p : ℕ) (pb : p∈b) : f p≤(A:ℝ)^(-β) := by
    have z : (A:ℝ)≤p := Nat.cast_le.mpr (Nat.le_of_lt (lt_of_not_ge (mem_filter.mp pb).2))
    exact rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr Ap) z (neg_nonpos.mpr βp.le)
  have bSum := sum_le_sum (s:=b) large
  simp only [sum_const,nsmul_eq_mul] at bSum
  have cb : (b.card:ℝ)≤(h.size:ℝ) := Nat.cast_le.mpr
    ((card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans (TotientLoss.primeCount h hp).le)
  have total := add_le_add aSum (bSum.trans (mul_le_mul_of_nonneg_right cb (rpow_nonneg (Nat.cast_nonneg _) _)))
  change (∑p∈S,f p)≤_
  rw [show (∑p∈S,f p)=(∑p∈a,f p)+(∑p∈b,f p) from (sum_filter_add_sum_filter_not S (fun p => p≤A) f).symm]
  exact total

/-- The absolute Möbius Euler mass relative to its positive signed mass. -/
theorem ratioEuler (y h : ℕ) {β : ℝ} (βL : 3/4≤β) :
    let S := h.primeFactors.filter (fun p => p≤y)
    let f := fun p : ℕ => (p:ℝ)^(-β)
    (∏p∈S,(1+f p))≤(∏p∈S,(1-f p))*exp (5*(∑p∈S,f p)) := by
  intro S f
  have bound (p : ℕ) (pp : p∈S) : 0≤f p ∧ f p≤3/4 := by
    have prime := Nat.prime_of_mem_primeFactors (mem_filter.mp pp).1
    have p2 : (2:ℝ)≤p := Nat.cast_le.mpr prime.two_le
    have p1 : (1:ℝ)≤p := (by norm_num : (1:ℝ)≤2).trans p2
    have e : f p≤(2:ℝ)^(-(1/2:ℝ)) :=
      (rpow_le_rpow_of_exponent_le p1 (by linarith only [βL])).trans
        (rpow_le_rpow_of_nonpos (by norm_num) p2 (by norm_num))
    have k : (2:ℝ)^(-(1/2:ℝ))≤3/4 := by
      rw [halfPower (by norm_num : (0:ℝ)<2),div_le_iff₀ (sqrt_pos.mpr (by norm_num : (0:ℝ)<2))]
      nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg (2:ℝ),
        sq_nonneg (sqrt (2:ℝ)-4/3)]
    exact ⟨rpow_nonneg (Nat.cast_nonneg _) _,e.trans k⟩
  have cmp (p : ℕ) (pp : p∈S) : 1+f p≤(1-f p)*exp (5*f p) := by
    obtain ⟨z,b⟩ := bound p pp
    have o : 0<1+f p := by linarith only [z]
    have d : 0<1-f p := by linarith only [b]
    have L := log_le_sub_one_of_pos o
    have U := log_le_sub_one_of_pos (inv_pos.mpr d)
    have eq : (1-f p)⁻¹-1=f p/(1-f p) := by field_simp [d.ne'] <;> ring
    rw [eq,log_inv] at U
    have div : f p/(1-f p)≤4*f p := (div_le_iff₀ d).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left b z])
    have fee : log ((1+f p)/(1-f p))≤5*f p := by rw [log_div o.ne' d.ne'];linarith only [L,U,div]
    exact (div_le_iff₀ d).mp ((log_le_iff_le_exp (div_pos o d)).mp fee) |>.trans_eq (mul_comm _ _)
  have pos (p : ℕ) (pp : p∈S) : 0≤1+f p := by linarith only [(bound p pp).1]
  have P := prod_le_prod₀ pos cmp
  rw [prod_mul_distrib,←exp_sum,←mul_sum] at P
  exact P

/-- Ordinary progression lower count with quantitative charges only.
The arithmetic hypotheses are the saddle window, one finite prime sum
and the two explicit large-divisor prices. -/
theorem pricedPhase (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ u : ℝ in atTop,∀(e x len h A a : ℕ),
    64≤e → 0<x → 0<len → 0<h → 0<A → a.Coprime h →
    let y : ℕ := 2^e
    let Y := log (y:ℝ)
    let X := exp (u*Y)
    let β := saddle e (u*Y)
    let d := Ψ y X/X
    let R := (len:ℝ)/x
    let Q := h.divisors.filter (smooth y)
    let Z := h.primeFactors.filter (fun p => p≤y)
    let φ := (h.totient:ℝ)/h
    (x:ℝ)≤X → 3/4≤β → β≤1 →
    u≤Y → Y≤u^4 → exp (-(TiltedLimits.eta u))≤R → R≤1/u →
    (∀j∈Q,j≤A → |log (X/((x:ℝ)/j))|≤Y*(TiltedPrimeBand.L u)^5) →
    (∑p∈Z,((p:ℝ)^(-β)-1/(p:ℝ)))≤1/4 →
    PhysicalSmoothWindow.precision u*exp (5*(∑p∈Z,(p:ℝ)^(-β)))≤1/4 →
    (A:ℝ)^(-(1/4:ℝ))*exp (3*sqrt (h.size:ℝ))≤φ/16 →
    ((x+len:ℕ):ℝ)*((A:ℝ)^(-(1/2:ℝ))*exp (3*sqrt (h.size:ℝ)))≤(len:ℝ)*d*φ/16 →
    PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C h x len≤((len:ℝ)/h)*d/8 →
    ((len:ℝ)/h)*d/8≤∑n∈ProgressionSieve.progression (x+1) len h a,ScalarPopulations.ordinary y n := by
  obtain ⟨C,C0,phase⟩ := ordinaryPhaseLower grh
  refine ⟨C,C0,?_⟩
  filter_upwards [shortWindow rh] with u short
  intro e x len h A a e64 xp lp hp Ap unit y Y X β d R Q Z φ xX βL β1 uY Yu rL rU shift dev
    precision tailPrice tailRaw debt
  let L := R*Ψ y X*exp (-β*log (X/x))
  let Plus := ∏p∈Z,(1+(p:ℝ)^(-β))
  let Minus := ∏p∈Z,(1-(p:ℝ)^(-β))
  let Tail := Q.filter (fun j => A<j)
  let W := ∑j∈Tail,|(μ j:ℝ)| *(j:ℝ)^(-β)
  let U := ∑j∈Tail,|(μ j:ℝ)| /(j:ℝ)
  have d0 : 0≤d := div_nonneg (Nat.cast_nonneg _) (exp_pos _).le
  have α0 : 0≤(len:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) d0
  have φ0 : 0≤φ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have M : φ/2≤Minus := correctedEuler y h hp (by linarith only [βL]) β1 dev
  have M0 : 0≤Minus := (div_nonneg φ0 (by norm_num : (0:ℝ)≤2)).trans M
  have S : PhysicalSmoothWindow.precision u*Plus≤Minus/4 := by
    have q := ratioEuler y h βL
    change Plus≤Minus*exp (5*(∑p∈Z,(p:ℝ)^(-β))) at q
    have P0 : 0≤PhysicalSmoothWindow.precision u := by
      have cu := TiltedMoments.constantNonneg 3
      have up : 0<u := by
        have z : 0<R := div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr xp)
        exact one_div_pos.mp (z.trans_le rU)
      dsimp only [PhysicalSmoothWindow.precision,PhysicalSmoothWindow.constant,TiltedCentralScale.errorConst,
        TiltedCentralScale.k4,TiltedCentralScale.k3]
      exact div_nonneg (by positivity) up.le
    exact (mul_le_mul_of_nonneg_left q P0).trans (by
      have p := mul_le_mul_of_nonneg_left precision M0
      nlinarith only [p])
  have rel : (len:ℝ)*d≤L := anchorLower y x len xp xX β1
  obtain ⟨w,uw⟩ := twoTails y h A hp Ap β βL
  have tails := tailProduct y h hp
  have w' : W≤φ/16 := w.trans ((mul_le_mul_of_nonneg_left tails (rpow_nonneg (Nat.cast_nonneg _) _)).trans tailPrice)
  have u' : ((x+len:ℕ):ℝ)*U≤(len:ℝ)*d*φ/16 := by
    have u'' : U≤(A:ℝ)^(-(1/2:ℝ))*exp (3*sqrt (h.size:ℝ)) :=
      uw.trans (mul_le_mul_of_nonneg_left tails (rpow_nonneg (Nat.cast_nonneg _) _))
    exact (mul_le_mul_of_nonneg_left u'' (Nat.cast_nonneg _)).trans tailRaw
  have z := short e x len h A e64 xp lp hp uY Yu rL rU shift
  change L*(Minus-PhysicalSmoothWindow.precision u*Plus-W)-((x+len:ℕ):ℝ)*U≤_ at z
  have q : 5*φ/16≤Minus-PhysicalSmoothWindow.precision u*Plus-W := by
    linarith only [M,S,w']
  have q0 : 0≤5*φ/16 := by positivity
  have qty := mul_le_mul rel q q0 (α0.trans rel)
  apply phase y x len h a d hp unit _ debt
  exact (show (len:ℝ)*d*φ/4≤L*(Minus-PhysicalSmoothWindow.precision u*Plus-W)-((x+len:ℕ):ℝ)*U by
    nlinarith only [qty,u']).trans z

end OrdinaryUnitWindowMobius

#print axioms OrdinaryUnitWindowMobius.expansion

#print axioms OrdinaryUnitWindowMobius.signedEuler

#print axioms OrdinaryUnitWindowMobius.shortWindow

#print axioms OrdinaryUnitWindowMobius.ordinaryPhaseLower

#print axioms OrdinaryUnitWindowMobius.twoTails

#print axioms OrdinaryUnitWindowMobius.correctedEuler

#print axioms OrdinaryUnitWindowMobius.tiltDeviation

#print axioms OrdinaryUnitWindowMobius.tailProduct

#print axioms OrdinaryUnitWindowMobius.ratioEuler

#print axioms OrdinaryUnitWindowMobius.pricedPhase
