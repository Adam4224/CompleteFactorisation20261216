module

public import PhysicalOpenedEpoch

@[expose] public section

/-! Astra 6.2. Input-side conditions for the printed epoch on p*q²
with comparable distinct primes. The numerical genus estimate uses
the checked reduced-form bound, without requiring exact genus theory. -/
namespace BalancedPrimeSquare
open FifthWindowCase MainPrivateGenusLimit
structure Input (p q : ℕ) : Prop where
  pp : p.Prime
  qp : q.Prime
  distinct : p≠q
  p5 : 5≤p
  q5 : 5≤q
  upper : p≤2*q
  lower : q≤2*p

theorem cutoff {N : ℕ} (pos : 0<N) : (2^topBits N)^4≤N := by
  have deg : 3≤mainDegree N := (ActualFieldDegree.rounding _).2.1
  have k : 2≤kTop N := by unfold kTop;omega
  have j := Nat.size_pos.mpr pos
  have d : topBits N≤(N.size-5)/(2*kTop N) := Nat.sub_le _ _
  have pay := Nat.mul_le_mul_right (2*kTop N) d
  have cap := Nat.div_mul_le_self (N.size-5) (2*kTop N)
  have lower := Nat.mul_le_mul_left (topBits N) (show 4≤2*kTop N by omega)
  rw [←pow_mul]
  exact Nat.lt_size.mp (by omega)

theorem rough {p q : ℕ} (h : Input p q) : Rough (p*q^2) := by
  let N:=p*q^2
  have pp:=h.pp
  have qp:=h.qp
  let small:=min p q
  have bound : N<small^4 := by
    rcases le_total p q with le|le
    · change p*q^2<(min p q)^4
      rw [min_eq_left le]
      have b := Nat.mul_le_mul_left p (Nat.pow_le_pow_left h.lower 2)
      have c := Nat.mul_lt_mul_of_pos_right (show 4<p from h.p5) (Nat.pow_pos pp.pos (n:=3))
      nlinarith only [b,c]
    · change p*q^2<(min p q)^4
      rw [min_eq_right le]
      have b := Nat.mul_le_mul_right (q^2) h.upper
      have c := Nat.mul_lt_mul_of_pos_right (show 2<q by have := h.q5;omega) (Nat.pow_pos qp.pos (n:=3))
      nlinarith only [b,c]
  have l : 2^topBits N<small := by
    by_contra! bad
    exact (Nat.not_le_of_lt ((cutoff (Nat.mul_pos pp.pos (Nat.pow_pos qp.pos (n:=2)))).trans_lt bound))
      (Nat.pow_le_pow_left bad 4)
  intro a ap hi dv
  have hit:=ap.dvd_mul.mp dv
  rcases hit with h1|h2
  · have eq := (Nat.prime_dvd_prime_iff_eq ap pp).mp h1
    subst a;exact (Nat.not_le_of_lt (l.trans_le (min_le_left p q))) hi
  · have eq := (Nat.prime_dvd_prime_iff_eq ap qp).mp (ap.dvd_of_dvd_pow h2)
    subst a;exact (Nat.not_le_of_lt (l.trans_le (min_le_right p q))) hi

theorem arithmetic {p q : ℕ} (h : Input p q) : Odd (p*q^2) ∧ p.Coprime (3*q^2) ∧
    ¬(p*q^2).Prime ∧ squareMapCard (p*q^2)≤192 := by
  have ppos:=h.pp.pos
  have qpos:=h.qp.pos
  have qp : 1<q^2 := Nat.one_lt_pow (by decide) h.qp.one_lt
  have a : Odd p := h.pp.odd_of_ne_two (by have :=h.p5;omega)
  have b : Odd q := h.qp.odd_of_ne_two (by have :=h.q5;omega)
  have cop := h.pp.coprime_iff_not_dvd.mpr (show ¬p∣3*q^2 by
    intro dv
    rcases h.pp.dvd_mul.mp dv with u|u
    · have l:=Nat.le_of_dvd (by decide : 0<3) u
      have := h.p5
      omega
    · exact h.distinct ((Nat.prime_dvd_prime_iff_eq h.pp h.qp).mp (h.pp.dvd_of_dvd_pow u)))
  have len := (Nat.perm_primeFactorsList_mul ppos.ne' (Nat.pow_pos qpos (n:=2)).ne').length_eq
  rw [List.length_append,Nat.primeFactorsList_prime h.pp,h.qp.primeFactorsList_pow] at len
  have bound:=squareMapCard_bound (Nat.mul_pos ppos (Nat.pow_pos qpos (n:=2)))
  rw [len] at bound
  exact ⟨a.mul b.pow,cop,Nat.not_prime_mul h.pp.ne_one (by omega),by simpa using bound⟩
end BalancedPrimeSquare
#print axioms BalancedPrimeSquare.rough
#print axioms BalancedPrimeSquare.arithmetic
