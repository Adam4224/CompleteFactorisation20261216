module

public import PatternArithmetic
public import SmoothEuler

@[expose] public section

/-! Astra 6.2. Uniform estimate for a given clipped pattern in any
single phase, with the ideal density determined by the phase content. -/
namespace PatternFrequency
open Finset PatternArithmetic ProgressionSieve
open scoped BigOperators Classical

noncomputable def phaseDensity (m a Q s : ℕ) : ℝ :=
  if compatible m a Q s then (m:ℝ)/(m.lcm s)*density (free m Q s) else 0

theorem invariant (m a b Q s : ℕ) (same : a.gcd m=b.gcd m) :
    phaseDensity m a Q s=phaseDensity m b Q s := by
  simp only [phaseDensity,compatibleContent m a b Q s same]

theorem compatibleCount (x len m a Q s k : ℕ) (mp : 0<m) (qp : 0<Q) (sq : s∣Q)
    (ok : compatible m a Q s) :
    |((withContent x len m a Q s).card:ℝ) -
      (len:ℝ)/(m.lcm s)*density (free m Q s)| ≤
      2*((len:ℝ)/(m.lcm s))*errorSum (free m Q s) k +
      (1+((free m Q s).card:ℝ))^(k+1) := by
  classical
  let o := (progression x len m a).filter (s∣·)
  let E := free m Q s
  let b := fun n p : ℕ => if p∣n/s then (1:ℝ) else 0
  let ref := fun p : ℕ => 1/(p:ℝ)
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have primes (p) (hp : p∈E) := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have joint (v : Finset ℕ) (vs : v⊆E) (_vk : v.card≤k) :
      |(∑ n∈o,(1:ℝ)*(∏ p∈v,b n p)) - (len:ℝ)/(m.lcm s)*(∏ p∈v,ref p)|≤1 := by
    let d := ∏ p∈v,p
    have dp : 0<d := prod_pos fun p hp => (primes p (vs hp)).pos
    have localPrime (p) (hp : p∈v) := primes p (vs hp)
    have cop : (residual m s).Coprime d := Nat.coprime_prod_right_iff.mpr
      (fun p hp => ((localPrime p hp).coprime_iff_not_dvd.mpr (mem_filter.mp (vs hp)).2).symm)
    obtain ⟨gr,lr⟩ := reducedSpacing mp cop
    have hit (n) : (∏ p∈v,b n p) = if d∣n/s then 1 else 0 := by
      rw [show (∏ p∈v,b n p) = (if ∀ p∈v, p∣n/s then 1 else 0) from indicators v (· ∣ n/s)]
      by_cases h : d∣n/s
      · rw [if_pos ((productDvd v localPrime _).mp h),if_pos h]
      · rw [if_neg (fun all => h ((productDvd v localPrime _).mpr all)),if_neg h]
    have sets : o.filter (fun n => d∣n/s)=(progression x len m a).filter (s*d∣·) := by
      ext n
      simp only [o,mem_filter,and_assoc]
      apply and_congr_right; intro _
      constructor
      · rintro ⟨sn,dn⟩; exact (Nat.dvd_div_iff_mul_dvd sn).mp dn
      · intro hn
        have sn := (dvd_mul_right s d).trans hn
        exact ⟨sn,(Nat.dvd_div_iff_mul_dvd sn).mpr hn⟩
    have aa : (∏ p∈v,ref p)=(d:ℝ)⁻¹ := by simp only [ref,one_div,prod_inv_distrib,d,Nat.cast_prod]
    simp only [one_mul,hit,aa]
    rw [ContentProjection.sumInd,one_mul,sets]
    have out := forcedError x len m a (s*d) mp (Nat.mul_pos sp dp) (gr ▸ ok.1)
    rw [lr,Nat.cast_mul] at out
    simpa only [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm (d:ℝ)⁻¹] using out
  have bound := SieveObservations.comparison E o ref b (fun _ => 1) ((len:ℝ)/(m.lcm s)) 1 k
    (by positivity) (fun _ _ => zero_le_one) (fun p hp => ⟨by dsimp [ref]; positivity,
      (div_le_one (by exact_mod_cast (primes p hp).pos)).mpr (by exact_mod_cast (primes p hp).one_lt.le)⟩)
    (fun n _ p _ => by dsimp [b]; split <;> norm_num) joint
  have avoid (n) : (∏ p∈E,(1-b n p))=if ∀p∈E,¬p∣n/s then 1 else 0 := by
    apply Eq.trans _ (indicators E (fun p => ¬p∣n/s))
    apply prod_congr rfl
    intro p _
    by_cases h : p∣n/s <;> simp [b,h]
  have phys : o.filter (fun n => ∀p∈E, ¬p∣n/s)=withContent x len m a Q s := by
    ext n
    simp only [withContent,o,mem_filter,and_assoc]
    apply and_congr_right
    intro hn
    rw [physicalPattern mp qp sq (mem_filter.mp hn).2]
    simp only [ok,true_and,E]
  simp only [one_mul,avoid] at bound
  rw [ContentProjection.sumInd,one_mul,phys] at bound
  apply bound.trans
  rw [errorSum,mul_div_assoc]
  exact add_le_add le_rfl (SieveObservations.termCount E k)

theorem densityPositive (s : Finset ℕ) (primes : ∀p∈s,p.Prime) : 0<density s := by
  apply prod_pos
  intro p hp
  exact sub_pos.mpr ((div_lt_one (by exact_mod_cast (primes p hp).pos)).mpr (by exact_mod_cast (primes p hp).one_lt))

theorem fullPhase (x len m a Q s k : ℕ) (mp : 0<m) (qp : 0<Q) (sq : s∣Q) (lp : 0<len) :
    let E := free m Q s
    let ref := ((len:ℝ)/m)*phaseDensity m a Q s
    |((withContent x len m a Q s).card:ℝ)-ref| ≤
      ref * ((2*errorSum E k + (1+(E.card:ℝ))^(k+1)*((m:ℝ)*s/len))/density E) := by
  classical
  intro E ref
  by_cases ok : compatible m a Q s
  · have sp := Nat.pos_of_dvd_of_pos sq qp
    let R := (len:ℝ)/(m.lcm s)
    let Z := (1+(E.card:ℝ))^(k+1)
    have de : 0<density E := densityPositive E (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    have kp' : ((m.lcm s:ℕ):ℝ)≠0 := by exact_mod_cast (Nat.lcm_pos mp sp).ne'
    have mp' : (m:ℝ)≠0 := by exact_mod_cast mp.ne'
    have lp' : (len:ℝ)≠0 := by exact_mod_cast lp.ne'
    have id : ref=R*density E := by dsimp only [ref,phaseDensity,R,E];rw [if_pos ok]; field_simp [mp',kp'] <;> ring
    rw [id]
    have actual := compatibleCount x len m a Q s k mp qp sq ok
    apply actual.trans
    have natural := Nat.le_of_dvd (Nat.mul_pos mp sp) (Nat.lcm_dvd_mul m s)
    have ub : (m.lcm s:ℝ)≤(m:ℝ)*s := by exact_mod_cast natural
    have large : 1≤R*((m:ℝ)*s/len) := by
      change 1≤(len:ℝ)/(m.lcm s)*((m:ℝ)*s/len)
      rw [show (len:ℝ)/(m.lcm s)*((m:ℝ)*s/len)=((m:ℝ)*s)/(m.lcm s) by field_simp [lp',kp'] <;> ring]
      exact (one_le_div (by exact_mod_cast Nat.lcm_pos mp sp)).mpr ub
    change 2*R*errorSum E k + Z ≤ R*density E*((2*errorSum E k + Z*((m:ℝ)*s/len))/density E)
    have cancel (j : ℝ) : R*density E*(j/density E)=R*j := by field_simp [de.ne'] <;> ring
    rw [cancel]
    have add := mul_le_mul_of_nonneg_left large (show 0≤Z by dsimp only [Z];positivity)
    nlinarith only [add]
  · have empty : withContent x len m a Q s=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨ap,hs⟩ := mem_filter.mp hn
      exact ok (((physicalPattern mp qp sq (mem_filter.mp ap).2).mp hs).1)
    simp [empty,ref,phaseDensity,ok]

end PatternFrequency
#print axioms PatternFrequency.invariant
#print axioms PatternFrequency.compatibleCount
#print axioms PatternFrequency.fullPhase
