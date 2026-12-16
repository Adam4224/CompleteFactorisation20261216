module

public import KalaiCompositeHalving

@[expose] public section

/-! Astra 6.2. Comparing verified unit squares across either choice of
public sign preserves the proper-factor event even at repeated primes. -/
namespace PublicCanonicalFactor
open KalaiCompositeHalving

set_option maxHeartbeats 2400000

variable {N : ℕ} [NeZero N]

def diff (x y : ZMod N) : ℕ := (x-y).val.gcd N
def plus (x y : ZMod N) : ℕ := (x+y).val.gcd N

theorem flip (x y : ZMod N) : diff x (-y) = plus x y := by
  simp only [diff,plus,sub_neg_eq_add]

private theorem coprime_parts (odd : Odd N) (x y : ZMod N) (hx : IsUnit x) :
    (diff x y).Coprime (plus x y) := by
  let d := (diff x y).gcd (plus x y)
  have da : d ∣ (x-y).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have db : d ∣ (x+y).val := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have dn : d ∣ N := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  let f : ZMod N →+* ZMod d := ZMod.castHom dn _
  have za : f (x-y)=0 := by
    rw [←ZMod.natCast_zmod_val (x-y),map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr da
  have zb : f (x+y)=0 := by
    rw [←ZMod.natCast_zmod_val (x+y),map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr db
  have twice : (2 : ZMod d)*f x=0*f x := by
    rw [←map_ofNat f 2,←map_mul,show (2 : ZMod N)*x=(x-y)+(x+y) by ring,map_add,za,zb]
    simp only [add_zero,zero_mul]
  have two : d ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp ((hx.map f).mul_right_cancel twice)
  have h := Nat.dvd_gcd dn two
  rw [Nat.coprime_iff_gcd_eq_one.mp odd.coprime_two_right] at h
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp h)

theorem complementary (odd : Odd N) (x y : ZMod N) (hx : IsUnit x) (sq : x^2=y^2) :
    (diff x y).Coprime (plus x y) ∧ diff x y * plus x y = N := by
  refine ⟨coprime_parts odd x y hx, Nat.dvd_antisymm ?_ ?_⟩
  · exact (coprime_parts odd x y hx).mul_dvd_of_dvd_of_dvd
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  · have h : N ∣ (x-y).val * (x+y).val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      linear_combination sq
    simpa only [diff,plus,Nat.gcd_comm N] using (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr h)

theorem proper_pair {a b : ℕ} (prod : a*b=N) :
    proper N a ↔ proper N b := by
  have npos : 0<N := NeZero.pos N
  have ap : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have bp : 0<b := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have da : a ∣ N := ⟨b,prod.symm⟩
  have db : b ∣ N := ⟨a,by rw [Nat.mul_comm,prod]⟩
  constructor
  · intro ha
    have big : 1<b := by
      by_contra h
      have one : b=1 := by omega
      rw [one,Nat.mul_one] at prod
      exact (ne_of_lt ha.2.1) prod
    exact ⟨big,by rw [←prod]; simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right ha.1 bp,db⟩
  · intro hb
    have big : 1<a := by
      by_contra h
      have one : a=1 := by omega
      rw [one,Nat.one_mul] at prod
      exact (ne_of_lt hb.2.1) prod
    exact ⟨big,by rw [←prod]; simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hb.1 ap,da⟩

def check (d : ℕ) : Option {t : ℕ // proper N t} :=
  letI : Decidable (proper N d) := inferInstanceAs (Decidable (1<d ∧ d<N ∧ d∣N))
  if h : proper N d then
    let c := N/d
    have product : d*c=N := Nat.mul_div_cancel' h.2.2
    some ⟨min d c,min_rec' (fun t=>proper N t) h ((proper_pair product).mp h)⟩
  else none

theorem check_some (d : ℕ) : (check (N:=N) d).isSome ↔ proper N d := by
  unfold check
  split <;> simp_all

def compare (x y : ZMod N) : Option {t : ℕ // proper N t} := check (diff x y)

theorem compare_flip (odd : Odd N) (x y : ZMod N) (hx : IsUnit x) (sq : x^2=y^2) :
    compare x (-y)=compare x y := by
  have product := (complementary odd x y hx sq).2
  have same := proper_pair product
  rw [compare,compare,flip]
  by_cases h : proper N (diff x y)
  · have h' := same.mp h
    rw [check,dif_pos h',check,dif_pos h]
    apply congrArg some
    apply Subtype.ext
    change min (plus x y) (N/plus x y)=min (diff x y) (N/diff x y)
    have a : N / diff x y = plus x y := ((congrArg (fun z : ℕ => z/diff x y) product.symm).trans (Nat.mul_div_cancel_left _ (Nat.zero_lt_one.trans h.1)))
    have b : N / plus x y = diff x y := ((congrArg (fun z : ℕ => z/plus x y) product.symm).trans (Nat.mul_div_cancel _ (Nat.zero_lt_one.trans h'.1)))
    rw [a,b,min_comm]
  · have h' : ¬proper N (plus x y) := fun hh => h (same.mpr hh)
    rw [check,dif_neg h',check,dif_neg h]

theorem compare_sign (odd : Odd N) (x y y' : ZMod N) (hx : IsUnit x)
    (sq : x^2=y^2) (sign : sameSign y' y) :
    compare x y'=compare x y := by
  rcases sign with eq|eq
  · rw [eq]
  · rw [eq,compare_flip odd x y hx sq]

end PublicCanonicalFactor
set_option linter.hashCommand false in
#print axioms PublicCanonicalFactor.complementary
set_option linter.hashCommand false in
#print axioms PublicCanonicalFactor.compare_sign
