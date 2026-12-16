module

public import ProgressionSieve

@[expose] public section

/-! Astra 6.2. Exact prime-power compatibility of a small-content pattern in
one determinant phase. Compulsory and forbidden lifts are handled before
the sieve, including when the moduli have common prime powers. -/
namespace PatternArithmetic
open Finset ProgressionSieve
open scoped BigOperators

def residual (m s : ℕ) := m/(m.gcd s)
def free (m Q s : ℕ) := (Q/s).primeFactors.filter (fun p => ¬ p∣residual m s)
def compatible (m a Q s : ℕ) : Prop := m.gcd s∣a ∧
  ∀ p∈(Q/s).primeFactors, p∣residual m s → ¬ (m.gcd s)*p∣a

def withContent (x len m a Q s : ℕ) :=
  (progression x len m a).filter (fun n => n.gcd Q = s)

theorem compatibleContent (m a b Q s : ℕ) (same : a.gcd m=b.gcd m) :
    compatible m a Q s ↔ compatible m b Q s := by
  have eq (d) (h : d∣m) : d∣a ↔ d∣b := by
    constructor
    · intro da; exact (same ▸ Nat.dvd_gcd da h).trans (Nat.gcd_dvd_left b m)
    · intro db; exact (same.symm ▸ Nat.dvd_gcd db h).trans (Nat.gcd_dvd_left a m)
  have gm := Nat.gcd_dvd_left m s
  unfold compatible
  rw [eq _ gm]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  apply forall_congr'
  intro dm
  apply not_congr
  have div := Nat.mul_dvd_mul_left (m.gcd s) dm
  change m.gcd s*p ∣ m.gcd s*(m/(m.gcd s)) at div
  rw [Nat.mul_div_cancel' gm] at div
  exact eq _ div

theorem forcedError (x len m a D : ℕ) (mp : 0<m) (dp : 0<D) (ok : m.gcd D∣a) :
    |(((progression x len m a).filter (D∣·)).card:ℝ)-(len:ℝ)/(m.lcm D)|≤1 := by
  let r := Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr ok)
  have sets : (progression x len m a).filter (D∣·) = progression x len (m.lcm D) r := by
    ext n
    simp only [progression,mem_filter,and_assoc]
    apply and_congr_right; intro _
    constructor
    · rintro ⟨ha,hn⟩
      exact Nat.mod_lcm (ha.trans r.prop.1.symm) ((Nat.modEq_zero_iff_dvd.mpr hn).trans r.prop.2.symm)
    · intro h
      exact ⟨(h.of_dvd (Nat.dvd_lcm_left _ _)).trans r.prop.1,
        Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (Nat.dvd_lcm_right _ _)).trans r.prop.2)⟩
  rw [sets]
  exact phaseError _ _ _ _ (Nat.lcm_pos mp dp)

theorem reducedSpacing {m s d : ℕ} (mp : 0<m) (cop : (residual m s).Coprime d) :
    m.gcd (s*d)=m.gcd s ∧ m.lcm (s*d)=(m.lcm s)*d := by
  let g := m.gcd s
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ mp
  have um : g*residual m s=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have us : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have base : (residual m s).Coprime (s/g) := Nat.coprime_div_gcd_div_gcd gp
  have cnt : m.gcd (s*d)=g := by
    calc
      _ = (g*residual m s).gcd (g*((s/g)*d)) := by rw [um,← Nat.mul_assoc,us]
      _ = g := by rw [Nat.gcd_mul_left,(base.mul_right cop).gcd_eq_one,mul_one]
  refine ⟨cnt,Nat.mul_left_cancel gp ?_⟩
  calc
    _ = m*(s*d) := cnt ▸ Nat.gcd_mul_lcm m (s*d)
    _ = g*(m.lcm s*d) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.gcd_mul_lcm]

theorem gcdPattern {n Q s : ℕ} (sp : 0<s) (sq : s∣Q) :
    n.gcd Q=s ↔ s∣n ∧ (n/s).Coprime (Q/s) := by
  constructor
  · intro eq
    have sn : s∣n := eq ▸ Nat.gcd_dvd_left n Q
    refine ⟨sn,Nat.mul_left_cancel sp ?_⟩
    change s*((n/s).gcd (Q/s))=s*1
    rw [← Nat.gcd_mul_left,Nat.mul_div_cancel' sn,Nat.mul_div_cancel' sq,eq,mul_one]
  · rintro ⟨sn,cop⟩
    calc
      _ = (s*(n/s)).gcd (s*(Q/s)) := by rw [Nat.mul_div_cancel' sn,Nat.mul_div_cancel' sq]
      _ = s := by rw [Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]

theorem avoidPrimeFactors {j b : ℕ} (bp : 0<b) :
    j.Coprime b ↔ ∀p∈b.primeFactors, ¬p∣j := by
  constructor
  · intro h p hp dp
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) h.symm)) dp
  · intro h
    by_contra bad
    obtain ⟨p,pp,pj,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact h p (Nat.mem_primeFactors.mpr ⟨pp,pb,bp.ne'⟩) pj

theorem lockedPrime {m a s n p : ℕ} (mp : 0<m) (locked : p∣residual m s)
    (phase : n ≡ a [MOD m]) (sn : s∣n) :
    p∣n/s ↔ m.gcd s*p∣a := by
  let g := m.gcd s
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ mp
  have gm : g*(residual m s)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gs : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : p.Coprime (s/g) := Nat.Coprime.coprime_dvd_left locked (Nat.coprime_div_gcd_div_gcd gp)
  have eg : g*p∣m := gm ▸ Nat.mul_dvd_mul_left _ locked
  have number : n=g*((s/g)*(n/s)) := by rw [← Nat.mul_assoc,gs,Nat.mul_div_cancel' sn]
  rw [← phase.dvd_iff eg]
  change _ ↔ g*p∣n
  conv_rhs => rw [number]
  rw [Nat.mul_dvd_mul_iff_left gp]
  exact ⟨fun h => h.trans (dvd_mul_left (n/s) (s/g)),cop.dvd_of_dvd_mul_left⟩

theorem physicalPattern {m a Q s n : ℕ} (mp : 0<m) (Qp : 0<Q) (sq : s∣Q)
    (phase : n ≡ a [MOD m]) :
    n.gcd Q=s ↔ compatible m a Q s ∧ s∣n ∧ ∀p∈free m Q s, ¬p∣n/s := by
  have sp := Nat.pos_of_dvd_of_pos sq Qp
  have bp := Nat.div_pos (Nat.le_of_dvd Qp sq) sp
  rw [gcdPattern sp sq,avoidPrimeFactors bp]
  constructor
  · rintro ⟨sn,avoid⟩
    have first : m.gcd s∣a := (phase.dvd_iff (Nat.gcd_dvd_left _ _)).mp ((Nat.gcd_dvd_right _ _).trans sn)
    exact ⟨⟨first,fun p hp lock h => avoid p hp
      ((lockedPrime mp lock phase sn).mpr h)⟩,
      sn,fun p hp => avoid p (mem_filter.mp hp).1⟩
  · rintro ⟨ok,sn,avoid⟩
    refine ⟨sn,fun p hp => ?_⟩
    by_cases lock : p∣residual m s
    · exact fun hit => ok.2 p hp lock ((lockedPrime mp lock phase sn).mp hit)
    · exact avoid p (mem_filter.mpr ⟨hp,lock⟩)

end PatternArithmetic
#print axioms PatternArithmetic.compatibleContent
#print axioms PatternArithmetic.forcedError
#print axioms PatternArithmetic.reducedSpacing
#print axioms PatternArithmetic.physicalPattern
