module

public import UnitCellPattern

@[expose] public section

/-! Astra 6.2. Exact inclusion-exclusion for the numerator of the physical
conditional smoothness probability. Every summand is an ordinary smooth
count on its actual divided integer interval. -/
namespace SmoothPatternCounts
open Finset ContentProjection ScalarPopulations SmoothIntervals PatternArithmetic ProgressionSieve
open scoped BigOperators Classical

def forbidden (y h Q s : ℕ) := (h.primeFactors.filter (·≤y)) ∪ (Q/s).primeFactors
noncomputable def numerator (y x len h Q s : ℕ) :=
  ((cell x len h).filter (fun n => n.gcd Q=s)).filter (smooth y)

theorem interval {j y x len a : ℕ} (ap : 0<a) :
    j∈segment y x len a ↔ smooth y j ∧ x<a*j ∧ a*j≤x+len := by
  simp only [ScalarPopulations.segment,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul ap,Nat.le_div_iff_mul_le ap]
  rw [Nat.mul_comm a j]
  tauto

theorem smoothProduct (v : Finset ℕ) (y : ℕ) (all : ∀p∈v,smooth y p) : smooth y (∏ p∈v,p) := by
  induction v using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact Nat.mem_smoothNumbers'.mpr (fun p prime dvd => (prime.ne_one (Nat.eq_one_of_dvd_one dvd)).elim)
  | @insert p v pn ih =>
    rw [prod_insert pn]
    exact Nat.mul_mem_smoothNumbers (all p (mem_insert_self p v)) (ih fun q hq => all q (mem_insert_of_mem hq))

theorem avoidSupport (s j y h Q : ℕ) (hp : 0<h) (qp : 0<Q) (sq : s∣Q)
    (sm : smooth y j) :
    (j.Coprime h ∧ j.Coprime (Q/s)) ↔ ∀p∈forbidden y h Q s, ¬p∣j := by
  have sp := Nat.pos_of_dvd_of_pos sq qp
  rw [avoidPrimeFactors hp,avoidPrimeFactors (Nat.div_pos (Nat.le_of_dvd qp sq) sp)]
  constructor
  · rintro ⟨a,b⟩ p hm
    rcases mem_union.mp hm with h'|h'
    · exact a p (mem_filter.mp h').1
    · exact b p h'
  · intro avoid
    constructor
    · intro p ph pj
      have py := Nat.mem_smoothNumbers'.mp sm p (Nat.prime_of_mem_primeFactors ph) pj
      exact avoid p (mem_union_left _ (mem_filter.mpr ⟨ph,Nat.le_of_lt_succ py⟩)) pj
    · exact fun p pp => avoid p (mem_union_right _ pp)

theorem actual (y x len h Q s : ℕ) (hp : 0<h) (qp : 0<Q) (sq : s∣Q)
    (cs : s.Coprime h) (ss : smooth y s) :
    (numerator y x len h Q s).card =
      ((segment y x len s).filter (fun j => ∀p∈forbidden y h Q s,¬p∣j)).card := by
  classical
  let vals := (segment y x len s).filter (fun j => ∀p∈forbidden y h Q s,¬p∣j)
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have sets : numerator y x len h Q s = vals.image (s*·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨h1,nsm⟩ := mem_filter.mp hn
      obtain ⟨hc,qeq⟩ := mem_filter.mp h1
      obtain ⟨intr,unit⟩ := mem_filter.mp hc
      obtain ⟨sn,co⟩ := (gcdPattern sp sq).mp qeq
      have nd := Nat.mul_div_cancel' sn
      have js := Nat.mem_smoothNumbers_of_dvd nsm (Nat.div_dvd_of_dvd sn)
      have jh := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd sn) unit
      refine mem_image.mpr ⟨n/s,mem_filter.mpr ⟨interval sp |>.mpr ⟨js,?_,?_⟩,
        (avoidSupport s (n/s) y h Q hp qp sq js).mp ⟨jh,co⟩⟩,nd⟩
      · rw [nd]; exact (mem_Ioc.mp intr).1
      · rw [nd]; exact (mem_Ioc.mp intr).2
    · intro hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      obtain ⟨seg,avoid⟩ := mem_filter.mp hj
      obtain ⟨js,lo,hi⟩ := (interval sp).mp seg
      obtain ⟨jh,jq⟩ := (avoidSupport s j y h Q hp qp sq js).mpr avoid
      have gcd : (s*j).gcd Q=s := (gcdPattern sp sq).mpr ⟨dvd_mul_right _ _,by
        rwa [Nat.mul_div_cancel_left _ sp]⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,
        Nat.coprime_mul_iff_left.mpr ⟨cs,jh⟩⟩,gcd⟩,Nat.mul_mem_smoothNumbers ss js⟩
  rw [sets,card_image_of_injOn]
  exact fun _ _ _ _ eq => Nat.mul_left_cancel sp eq

theorem divided (y x len s d : ℕ) (sp : 0<s) (dp : 0<d) (ds : smooth y d) :
    ((segment y x len s).filter (d∣·)).card=(segment y x len (s*d)).card := by
  have ep := Nat.mul_pos sp dp
  have sets : (segment y x len s).filter (d∣·)=(segment y x len (s*d)).image (d*·) := by
    ext j
    constructor
    · intro hj
      obtain ⟨hi,dj⟩ := mem_filter.mp hj
      obtain ⟨sm,lo,up⟩ := (interval sp).mp hi
      obtain ⟨c,rfl⟩ := dj
      refine mem_image.mpr ⟨c,(interval ep).mpr ⟨Nat.mem_smoothNumbers_of_dvd sm (dvd_mul_left _ _),?_,?_⟩,rfl⟩
      · simpa only [Nat.mul_assoc] using lo
      · simpa only [Nat.mul_assoc] using up
    · intro hj
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
      obtain ⟨sm,lo,up⟩ := (interval ep).mp hc
      exact mem_filter.mpr ⟨(interval sp).mpr ⟨Nat.mul_mem_smoothNumbers ds sm,
        by simpa only [Nat.mul_assoc] using lo,by simpa only [Nat.mul_assoc] using up⟩,dvd_mul_right _ _⟩
  rw [sets,card_image_of_injOn]
  exact fun _ _ _ _ eq => Nat.mul_left_cancel dp eq

theorem productExpansion {ι : Type*} [DecidableEq ι] (E : Finset ι) (b : ι → ℝ) :
    (∏ p∈E,(1+b p))=∑ v∈E.powerset,∏ p∈v,b p := by
  simpa only [add_comm (1:ℝ),prod_const_one,mul_one] using prod_add b (fun _ => (1:ℝ)) E

theorem signedProduct {ι : Type*} [DecidableEq ι] (E : Finset ι) (b : ι → ℝ) :
    (∏ p∈E,(1-b p))=∑ v∈E.powerset,(-1:ℝ)^v.card*(∏ p∈v,b p) := by
  simp_rw [sub_eq_add_neg,productExpansion]
  apply sum_congr rfl; intro v _
  simp_rw [← neg_one_mul (b _),prod_mul_distrib,prod_const]

theorem indicatorSieve (o E : Finset ℕ) (primes : ∀p∈E,p.Prime) :
    (((o.filter (fun j => ∀p∈E,¬p∣j)).card):ℝ) =
      ∑ v∈E.powerset,(-1:ℝ)^v.card*((o.filter ((∏ p∈v,p)∣·)).card:ℝ) := by
  classical
  let hit := fun n p : ℕ => if p∣n then (1:ℝ) else 0
  have excludedIndicator (n) : (if ∀p∈E,¬p∣n then (1:ℝ) else 0)=(∏ p∈E,(1-hit n p)) := by
    rw [← indicators E (fun p => ¬p∣n)]
    exact prod_congr rfl fun p _ => by by_cases d : p∣n <;> simp [hit,d]
  have includes (v) (vs : v∈E.powerset) (n) :
      (∏ p∈v,hit n p)=if (∏ p∈v,p)∣n then 1 else 0 := by
    rw [show (∏ p∈v,hit n p)=(if ∀p∈v,p∣n then 1 else 0) from indicators v (·∣n)]
    have eq := productDvd v (fun p hp => primes p (mem_powerset.mp vs hp)) n
    by_cases dvd : (∏ p∈v,p)∣n
    · rw [if_pos dvd,if_pos (eq.mp dvd)]
    · rw [if_neg dvd,if_neg (fun h => dvd (eq.mpr h))]
  have start := (ContentProjection.sumInd o (fun j => ∀p∈E,¬p∣j) 1).symm
  rw [one_mul] at start
  rw [start]; simp_rw [excludedIndicator,signedProduct]; rw [sum_comm]
  apply sum_congr rfl; intro v hv
  rw [← mul_sum]
  simp_rw [includes v hv]
  rw [ContentProjection.sumInd,one_mul]

theorem exactNumerator (y x len h Q s : ℕ) (hp : 0<h) (qp : 0<Q) (sq : s∣Q)
    (cs : s.Coprime h) (qs : smooth y Q) :
    let E := forbidden y h Q s
    ((numerator y x len h Q s).card:ℝ) =
      ∑ v∈E.powerset,(-1:ℝ)^v.card*((segment y x len (s*(∏ p∈v,p))).card:ℝ) := by
  intro E
  have good (p) (hp : p∈E) : p.Prime ∧ p≤y := by
    rcases mem_union.mp hp with a|b
    · exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp a).1,(mem_filter.mp a).2⟩
    · have pp := Nat.prime_of_mem_primeFactors b
      exact ⟨pp,Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp qs p pp
        ((Nat.dvd_of_mem_primeFactors b).trans (Nat.div_dvd_of_dvd sq)))⟩
  have prime (p) (hp : p∈E) := (good p hp).1
  rw [actual _ _ _ _ _ _ hp qp sq cs (Nat.mem_smoothNumbers_of_dvd qs sq),indicatorSieve _ E prime]
  apply sum_congr rfl
  intro v hv
  have sm := smoothProduct v y (fun p hj => Nat.mem_smoothNumbers_of_lt (prime p (mem_powerset.mp hv hj)).pos
    (Nat.lt_succ_of_le (good p (mem_powerset.mp hv hj)).2))
  rw [divided _ _ _ _ _ (Nat.pos_of_dvd_of_pos sq qp) (prod_pos fun p hj => (prime p (mem_powerset.mp hv hj)).pos) sm]

end SmoothPatternCounts
#print axioms SmoothPatternCounts.actual
#print axioms SmoothPatternCounts.exactNumerator
