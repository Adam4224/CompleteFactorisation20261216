module

public import EllipticReducedKronecker
public import Mathlib.Data.Nat.Totient

@[expose] public section

/-! Astra 6.2. Finite reciprocal totient bound after deleting multiples
of a prime, using only the elementary prime-square majorant. -/
noncomputable section
namespace EllipticOrdinarySecondaryTotients
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 4000000

/-- Positive denominators at most `X` that avoid the prime `r`. -/
def denominators (X r : ℕ) : Finset ℕ := (Icc 1 X).filter (fun a=>¬r∣a)

def primes (X : ℕ) : Finset ℕ := (Icc 1 X).filter Nat.Prime

lemma factors_le {X a : ℕ} (ha : a∈Icc 1 X) : a.primeFactors⊆primes X := by
  intro p hp
  obtain ⟨a1,aX⟩:=mem_Icc.mp ha
  have pp:=Nat.prime_of_mem_primeFactors hp
  have pa:=Nat.le_of_dvd (by omega : 0<a) (Nat.dvd_of_mem_primeFactors hp)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.one_le,pa.trans aX⟩,pp⟩

lemma multiples_card (X : ℕ) {p : ℕ} (p0 : 0<p) :
    ((Icc 1 X).filter (fun a=>p∣a)).card=X/p := by
  rw [←card_range (X/p)]
  apply card_bij (fun a (_ : a∈(Icc 1 X).filter (fun x=>p∣x))=>a/p-1)
  · intro a ha
    obtain ⟨ha,hp⟩:=mem_filter.mp ha
    obtain ⟨a1,aX⟩:=mem_Icc.mp ha
    obtain ⟨k,hk⟩:=hp
    have k0 : 0<k := by
      by_contra h
      have e : k=0 := by omega
      simp only [e,mul_zero] at hk
      omega
    have kLe : k≤X/p := (Nat.le_div_iff_mul_le p0).mpr (by rw [mul_comm,←hk]; exact aX)
    rw [hk,Nat.mul_div_cancel_left _ p0]
    exact mem_range.mpr (by omega)
  · intro a ha b hb eq
    obtain ⟨ha,⟨i,hi⟩⟩:=mem_filter.mp ha
    obtain ⟨hb,⟨j,hj⟩⟩:=mem_filter.mp hb
    have a1 := (mem_Icc.mp ha).1
    have b1 := (mem_Icc.mp hb).1
    have ip : 0 < i := by
      by_contra h
      have e : i=0 := by omega
      simp only [e,mul_zero] at hi
      omega
    have jp : 0 < j := by
      by_contra h
      have e : j=0 := by omega
      simp only [e,mul_zero] at hj
      omega
    rw [hi,hj,Nat.mul_div_cancel_left _ p0,Nat.mul_div_cancel_left _ p0] at eq
    rw [hi,hj,show i=j by omega]
  · intro j hj
    have jr := mem_range.mp hj
    have upper : p*(j+1)≤X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le p0).mp (by omega)
    have lower : 1≤p*(j+1) := Nat.succ_le_of_lt (Nat.mul_pos p0 (by omega))
    refine ⟨p*(j+1),mem_filter.mpr ⟨mem_Icc.mpr ⟨lower,upper⟩,dvd_mul_right _ _⟩,?_⟩
    rw [Nat.mul_div_cancel_left _ p0]
    omega

lemma denominator_card {X r : ℕ} (rp : r.Prime) : (X:ℝ)/2≤(denominators X r).card := by
  have split := card_filter_add_card_filter_not (s := Icc 1 X) (fun a => r∣a)
  rw [multiples_card X rp.pos,Nat.card_Icc] at split
  change X/r+(denominators X r).card=X+1-1 at split
  have twice : 2*(X/r)≤X :=
    (Nat.mul_le_mul_right _ rp.two_le).trans (Nat.mul_div_le _ _)
  have e : X/r+(denominators X r).card=X := by omega
  have er : ((X/r:ℕ):ℝ)+((denominators X r).card:ℝ)=X := by exact_mod_cast e
  have tr : 2*((X/r:ℕ):ℝ)≤X := by exact_mod_cast twice
  linarith only [er,tr]

lemma product_loss (s : Finset ℕ) (f : ℕ→ℝ)
    (h : ∀ p∈s,0≤f p ∧ f p≤1) :
    1-(∏ p∈s,(1-f p))≤∑ p∈s,f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s pn ih =>
    have ph := h p (mem_insert_self p s)
    have sh (x : ℕ) (hx : x∈s) := h x (mem_insert_of_mem hx)
    have small := ih sh
    have factor (x : ℕ) (hx : x∈s) : 0≤1-f x := sub_nonneg.mpr (sh x hx).2
    have upper : (∏ x∈s,(1-f x))≤1 := by
      have b := prod_le_prod₀ factor (fun x hx=>sub_le_self 1 (sh x hx).1)
      simpa only [prod_const,one_pow] using b
    have mul := mul_le_mul_of_nonneg_left upper ph.1
    rw [prod_insert pn,sum_insert pn]
    nlinarith only [small,mul]

lemma totient_loss {a : ℕ} (a0 : 0<a) :
    1-(a.totient:ℝ)/(a:ℝ)≤∑ p∈a.primeFactors,((p:ℝ)⁻¹) := by
  have ap : (0:ℝ)<a := by exact_mod_cast a0
  have e : (a.totient:ℝ)=(a:ℝ)*∏ p∈a.primeFactors,(1-(p:ℝ)⁻¹) := by
    have b:=congrArg (fun x : ℚ=>(x:ℝ)) (Nat.totient_eq_mul_prod_factors a)
    push_cast at b
    exact b
  rw [e,mul_div_cancel_left₀ _ ap.ne']
  apply product_loss
  intro p hp
  have hl : (1:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have p0 : (0:ℝ)<p := ((by norm_num : (0:ℝ)<1).trans_le hl)
  refine ⟨inv_nonneg.mpr p0.le,?_⟩
  rw [inv_eq_one_div]
  exact (div_le_iff₀ p0).mpr (by simpa only [one_mul] using hl)

lemma odd_reciprocal_square (X : ℕ) :
    (∑ j∈range X,1/((2*(j+1)+1:ℕ):ℝ)^2)≤17/72 := by
  cases X with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ']
    have atPoint (j : ℕ) (hj : j∈range n) :
      1/((2*(j+1+1)+1:ℕ):ℝ)^2≤(1/4:ℝ)*(1/((j:ℝ)+2)-1/((j:ℝ)+3)) := by
      push_cast
      have j0 : 0≤(j:ℝ) := Nat.cast_nonneg _
      have h₂ : 0<(j:ℝ)+2 := by positivity
      have h₃ : 0<(j:ℝ)+3 := by positivity
      have hp : (0:ℝ)<(2*((j:ℝ)+1+1)+1)^2 := by positivity
      have b : 1/((j:ℝ)+2)-1/((j:ℝ)+3)=1/(((j:ℝ)+2)*((j:ℝ)+3)) := by
        field_simp [h₂.ne',h₃.ne']
        ring
      rw [b,←mul_div_assoc]
      apply (div_le_div_iff₀ hp (mul_pos h₂ h₃)).mpr
      nlinarith only [j0]
    have comp := sum_le_sum atPoint
    rw [←mul_sum] at comp
    have telescope := sum_range_sub' (fun j : ℕ=>1/((j:ℝ)+2)) n
    simp only [Nat.cast_add,Nat.cast_one,show ∀ x : ℝ,x+1+2=x+3 by intro x; ring] at telescope
    rw [telescope] at comp
    norm_num only [Nat.cast_zero,zero_add,Nat.cast_succ] at comp ⊢
    have h : (0:ℝ)≤1/((n:ℝ)+2) := by positivity
    linarith only [comp,h]

lemma prime_reciprocal_square (X : ℕ) : (∑ p∈primes X,1/(p:ℝ)^2)≤35/72 := by
  let odd := (range X).image (fun j=>2*(j+1)+1)
  have two : 2∉odd := by
    intro h
    obtain ⟨j,_,e⟩:=mem_image.mp h
    omega
  have subset : primes X⊆insert 2 odd := by
    intro p hp
    obtain ⟨h,pp⟩:=mem_filter.mp hp
    have px: p≤X := (mem_Icc.mp h).2
    rcases pp.eq_two_or_odd with rfl|parity
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      have p2 := pp.two_le
      have _ := Nat.div_add_mod p 2
      refine mem_image.mpr ⟨p/2-1,mem_range.mpr (by omega),?_⟩
      omega
  have comp := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ=>(1:ℝ)/(p:ℝ)^2) subset
    (fun _ _ _=>by positivity)
  rw [sum_insert two] at comp
  have eq : (∑ p∈odd,(1:ℝ)/(p:ℝ)^2)=∑ j∈range X,1/((2*(j+1)+1:ℕ):ℝ)^2 := by
    dsimp only [odd]
    exact sum_image (fun j _ k _ same=>by omega)
  rw [eq] at comp
  norm_num only [Nat.cast_ofNat] at comp
  linarith only [comp,odd_reciprocal_square X]

lemma total_loss (X : ℕ) :
    (∑ a∈Icc 1 X,∑ p∈a.primeFactors,(p:ℝ)⁻¹)≤(35/72:ℝ)*X := by
  let P := primes X
  have eq : ∀a∈Icc 1 X,(∑ p∈a.primeFactors,(p:ℝ)⁻¹)=
      ∑ p∈P,if p∣a then (p:ℝ)⁻¹ else 0 := by
    intro a ha
    rw [←sum_filter]
    have a0 : a≠0 := by have h:=(mem_Icc.mp ha).1; omega
    congr 1
    ext p
    constructor
    · intro h
      exact mem_filter.mpr ⟨factors_le ha h,Nat.dvd_of_mem_primeFactors h⟩
    · intro h
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2,a0⟩
  rw [sum_congr rfl eq,sum_comm]
  calc
    _ = ∑ p∈P,((X/p:ℕ):ℝ)*(p:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro p hp
      rw [←sum_filter,sum_const,nsmul_eq_mul,multiples_card X (mem_filter.mp hp).2.pos]
    _ ≤ ∑ p∈P,(X:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have pp := (mem_filter.mp hp).2
      have p0 : (0:ℝ)<p := by exact_mod_cast pp.pos
      have hu : ((X/p:ℕ):ℝ)*(p:ℝ)≤X := by
        exact_mod_cast (show X/p*p≤X by rw [mul_comm]; exact Nat.mul_div_le _ _)
      have uDiv : ((X/p:ℕ):ℝ)≤(X:ℝ)/(p:ℝ) := (le_div_iff₀ p0).mpr hu
      calc
        _ ≤ ((X:ℝ)/(p:ℝ))*(p:ℝ)⁻¹ := mul_le_mul_of_nonneg_right uDiv (inv_nonneg.mpr p0.le)
        _ = _ := by field_simp [p0.ne',pow_two]
    _ ≤ _ := by
      rw [←mul_sum,mul_comm (35/72:ℝ)]
      exact mul_le_mul_of_nonneg_left (prime_reciprocal_square X) (Nat.cast_nonneg _)

/-- The exact average used before the reduced-form injection. -/
theorem selected_totients (X r : ℕ) (rp : r.Prime) :
    (X:ℝ)/72≤∑ a∈denominators X r,(a.totient:ℝ)/(a:ℝ) := by
  have localLoss : (∑ a∈denominators X r, (1-(a.totient:ℝ)/(a:ℝ)))≤
      ∑ a∈denominators X r,∑ p∈a.primeFactors,(p:ℝ)⁻¹ := by
    apply sum_le_sum
    intro a ha
    exact totient_loss (by have h:=(mem_Icc.mp (mem_filter.mp ha).1).1; omega)
  have extend := sum_le_sum_of_subset_of_nonneg (filter_subset (fun a=>¬r∣a) (Icc 1 X))
    (f:=fun a : ℕ=>∑ p∈a.primeFactors,((p:ℝ)⁻¹))
    (fun _ _ _=>sum_nonneg fun _ _=>by positivity)
  have bound := (localLoss.trans extend).trans (total_loss X)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at bound
  linarith only [bound,denominator_card (X:=X) rp]

end EllipticOrdinarySecondaryTotients
set_option linter.hashCommand false in
#print axioms EllipticOrdinarySecondaryTotients.selected_totients
