module

public import LPPWeilOrderChoice
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-! Astra 6.2. The three actual exceptional loci in LPP II, §10.
The second-square locus here has at most one ordinate per trace. -/
noncomputable section
namespace LPPWeilExceptions
open LPPWeilBox

private theorem squareModTwo (a : ℤ) : a^2%2=a%2 := by
  rw [pow_two, Int.mul_emod]
  have h : a%2=0 ∨ a%2=1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

private theorem squareLt {p : ℕ} {a b : ℤ} (large : 8100≤p) (h : InBox p a b) :
    a^2<(p:ℤ) ∧ (a:ℝ)^2≤(14/27)^2*(p:ℝ) := by
  have P : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have HA := (boxReal h).1
  have sq := mul_le_mul HA HA (abs_nonneg (a:ℝ)) ((abs_nonneg (a:ℝ)).trans HA)
  have bd : (a:ℝ)^2≤(14/27)^2*(p:ℝ) := by
    rw [←Real.sq_sqrt P.le,←mul_pow]
    simpa only [←pow_two,sq_abs] using sq
  have strict : (a:ℝ)^2<(p:ℝ) :=
    bd.trans_lt (by nlinarith only [P])
  exact ⟨by exact_mod_cast strict,bd⟩

theorem nonordinary {p : ℕ} {a b : ℤ} (large : 8100≤p) (h : InBox p a b)
    (div : (p:ℤ)∣b) : b=-(p:ℤ) ∨ b= -2*(p:ℤ) := by
  have bp := boxReal h
  have pLarge : (8100:ℝ)≤(p:ℝ) := by exact_mod_cast large
  have ppos : (0:ℤ)<p := by exact_mod_cast (show 0<p by omega)
  have blo : -3*(p:ℤ)<b := by
    exact_mod_cast (show -3*(p:ℝ)<(b:ℝ) by linarith only [pLarge,bp.2.1])
  have bhi : b<0 := by
    exact_mod_cast (show (b:ℝ)<0 by linarith only [pLarge,bp.2.2])
  obtain ⟨k,e⟩ := div
  have klo : -3<k := by
    by_contra! bad
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad ppos.le))
      (by simpa only [←e,mul_comm] using blo)
  have khi : k<0 := by
    by_contra! bad
    exact (not_lt_of_ge (mul_nonneg ppos.le bad)) (by simpa only [←e] using bhi)
  have kcases : k = -1 ∨ k = -2 := by omega
  rcases kcases with rfl|rfl <;> simp [e,mul_comm]

theorem firstSquare {p : ℕ} {a b : ℤ} (large : 8100≤p) (h : InBox p a b)
    (sq : ∃d : ℤ,d^2=deltaOne a b) :
    ∃d : ℤ, Odd d ∧ (23/20:ℝ)*Real.sqrt p≤(d:ℝ) ∧
      (d:ℝ)≤(31/10:ℝ)*Real.sqrt p ∧ b=(a^2-d^2)/4 := by
  obtain ⟨d,hD⟩ := sq
  let D := |d|
  have D0 : 0≤D := abs_nonneg d
  have DD : D^2=a^2-4*b := (sq_abs d).trans hD
  have apar := h.2.2.1
  obtain ⟨k,hk⟩ := apar
  have ap : a%2=1 := by omega
  have dp : D%2=1 := by
    rw [←squareModTwo, DD]
    have ap' : a^2%2=1 := (squareModTwo a).trans ap
    omega
  have Dr0 : (0:ℝ)≤D := by exact_mod_cast D0
  have Dr : (D:ℝ)^2=(a:ℝ)^2-4*(b:ℝ) := by exact_mod_cast DD
  have pLarge : (8100:ℝ)≤(p:ℝ) := by exact_mod_cast large
  have sqS := Real.sq_sqrt ((show (0:ℝ)≤8100 by norm_num).trans pLarge)
  have ⟨_,bl,bh⟩ := boxReal h
  have aHi := (squareLt large h).2
  refine ⟨D,⟨(D-1)/2,by omega⟩,?_,?_,by omega⟩
  · apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) Dr0
    nlinarith only [Dr,sqS,sq_nonneg (a:ℝ),bh,pLarge]
  · apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity)
    nlinarith only [Dr,sqS,aHi,bl,pLarge]

theorem secondSquare {p : ℕ} {a b : ℤ} (prime : p.Prime) (large : 8100≤p)
    (h : InBox p a b) (sq : ∃d : ℤ,d^2=deltaTwo p a b) : 3*b=a^2-3*p := by
  obtain ⟨d,hD⟩ := sq
  let P : ℤ := p
  let S : ℤ := b+4*P
  let C : ℤ := |d|
  let x : ℤ := (S-C)/2
  let y : ℤ := (S+C)/2
  have P0 : 0<P := by omega
  have c0 : 0≤C := abs_nonneg d
  have dEq : C^2=S^2-4*(P*a^2) := by
    calc
      _ = d^2 := sq_abs d
      _ = _ := by rw [hD]; dsimp only [deltaTwo,S,P]; ring
  obtain ⟨k,hk⟩ := h.2.2.1
  have a0 : a≠0 := by omega
  have aPos : 0<a^2 := sq_pos_of_ne_zero a0
  have parity : C%2=S%2 := by
    rw [←squareModTwo C, ←squareModTwo S, dEq]
    omega
  have Blo := (boxReal h).2.1
  have Bhi := (boxReal h).2.2
  have Slo : 5*P≤3*S+3 := by
    change 5*(p:ℤ)≤3*(b+4*(p:ℤ))+3
    exact_mod_cast (show 5*(p:ℝ)≤3*((b:ℝ)+4*(p:ℝ))+3 by linarith only [Blo])
  have Shi : S<4*P := by
    have pp : (8100:ℝ)≤(p:ℝ) := by exact_mod_cast large
    change b+4*(p:ℤ)<4*(p:ℤ)
    exact_mod_cast (show (b:ℝ)+4*(p:ℝ)<4*(p:ℝ) by linarith only [Bhi,pp])
  have s0 : 0<S := by omega
  have cS : C<S := by
    by_contra! hc
    have ge := mul_le_mul hc hc s0.le (s0.le.trans hc)
    have pos := mul_pos P0 aPos
    nlinarith only [ge,pos,dEq]
  have hx : 2*x=S-C := by dsimp only [x]; omega
  have hy : 2*y=S+C := by dsimp only [y]; omega
  have x0 : 0<x := by omega
  have xle : x≤y := by omega
  have y0 : 0<y := x0.trans_le xle
  have xy : x*y=P*a^2 := by
    have mulEq : 4*(x*y)=4*(P*a^2) := by
      calc
        _ = (2*x)*(2*y) := by ring
        _ = (S-C)*(S+C) := by rw [hx,hy]
        _ = S^2-C^2 := by ring
        _ = _ := by rw [dEq]; ring
    omega
  have inte : Prime P := Int.prime_iff_natAbs_prime.mpr (by
    change Nat.Prime ((p:ℤ).natAbs)
    simpa using prime)
  have split := inte.dvd_mul.mp (show P∣x*y from ⟨a^2,xy⟩)
  have aLess : a^2<P := (squareLt large h).1
  have notx : ¬P∣x := by
    rintro ⟨l,hl⟩
    have l0 : 0<l := by
      by_contra! bad
      have no := mul_nonpos_of_nonneg_of_nonpos P0.le bad
      omega
    have pp : P≤x := by
      calc
        P = P*1 := (mul_one _).symm
        _ ≤ P*l := mul_le_mul_of_nonneg_left (by omega : 1≤l) P0.le
        _ = x := hl.symm
    have many := mul_le_mul pp (pp.trans xle) P0.le x0.le
    have few := mul_lt_mul_of_pos_left aLess P0
    rw [xy] at many
    exact (not_lt_of_ge many) few
  obtain ⟨l,hl⟩ := split.resolve_left notx
  have l0 : 0<l := by
    by_contra! bad
    have no := mul_nonpos_of_nonneg_of_nonpos P0.le bad
    omega
  have l4 : l<4 := by
    by_contra! bad
    have many := mul_le_mul_of_nonneg_left bad P0.le
    rw [←hl] at many
    have below : y<4*P := by omega
    exact (not_lt_of_ge (by simpa only [mul_comm] using many)) below
  have xl : l*x=a^2 := by
    apply mul_left_cancel₀ P0.ne'
    calc
      _ = x*y := by rw [hl]; ring
      _ = _ := xy
  have possibilities : l=1 ∨ l=2 ∨ l=3 := by omega
  rcases possibilities with h1|h2|h3
  · rw [h1,one_mul] at xl
    have ar := (squareLt large h).2
    have ar' : (100:ℤ)*a^2 ≤ 27*P := by
      change (100:ℤ)*a^2 ≤ 27*(p:ℤ)
      have p0 : (0:ℝ)≤p := Nat.cast_nonneg _
      exact_mod_cast (show (100:ℝ)*(a:ℝ)^2 ≤ 27*(p:ℝ) by linarith only [ar,p0])
    rw [h1,mul_one] at hl
    omega
  · rw [h2] at xl
    have ap : a%2=1 := by omega
    have oddSq : a^2%2=1 := (squareModTwo a).trans ap
    omega
  · rw [h3] at hl xl
    change 3*b=a^2-3*P
    omega

end LPPWeilExceptions
#print axioms LPPWeilExceptions.nonordinary
#print axioms LPPWeilExceptions.firstSquare
#print axioms LPPWeilExceptions.secondSquare
