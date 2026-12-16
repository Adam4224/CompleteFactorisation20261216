module

public import FastEllipticTargetOnly
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Astra 6.2. At most two central traces share one exceptional negative
fundamental discriminant. The proof uses actual integer traces only. -/
noncomputable section
namespace EllipticTraceExceptions
open Finset Real FastEllipticPublished
open scoped Classical
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000

def trace (p m : ℕ) : ℤ := (p:ℤ)+1-m

def discriminant (p m : ℕ) : ℤ := (trace p m)^2-4*(p:ℤ)

theorem traceInjective (p : ℕ) : Function.Injective (trace p) := by
  intro m n h
  simp only [trace] at h
  omega

theorem traceSquare {p m : ℕ} (hm : centred p m) : (trace p m:ℝ)^2<(p:ℝ) := by
  have castTrace : (trace p m:ℝ)= (p:ℝ)+1-m := by push_cast [trace]; rfl
  have t : |(trace p m:ℝ)|<sqrt (p:ℝ) := by
    rw [castTrace,abs_lt]
    exact ⟨by linarith only [hm.2],by linarith only [hm.1]⟩
  have q : (trace p m:ℝ)^2<(sqrt (p:ℝ))^2 := (sq_lt_sq).mpr
    (by simpa only [abs_of_nonneg (sqrt_nonneg _)] using t)
  rwa [sq_sqrt (Nat.cast_nonneg _)] at q

theorem discrRange {p m : ℕ} (hp : 0<p) (hm : centred p m) :
    -(4*(p:ℤ)+1)<discriminant p m ∧ discriminant p m<0 ∧
      (p:ℝ)≤-(discriminant p m:ℝ) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast hp
  have sq := traceSquare hm
  have l : -(4*(p:ℝ)+1)<(trace p m:ℝ)^2-4*(p:ℝ) := by
    linarith only [sq_nonneg (trace p m:ℝ)]
  have u : (trace p m:ℝ)^2-4*(p:ℝ)<0 := by linarith only [sq,pp]
  refine ⟨?_,?_,?_⟩
  · unfold discriminant
    exact_mod_cast l
  · unfold discriminant
    exact_mod_cast u
  · simp only [discriminant,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    linarith only [sq,pp]

theorem discrModFour (p m : ℕ) :
    discriminant p m % 4=0 ∨ discriminant p m % 4=1 := by
  let t := trace p m
  have n : discriminant p m % 4=t^2%4 := by
    change (t^2-4*(p:ℤ))%4=_
    omega
  rw [n]
  have h : t^2%4=(t%4)^2%4 := by simpa only [pow_two] using Int.mul_emod t t 4
  rw [h]
  have mn : 0≤t%4 := Int.emod_nonneg _ (by decide)
  have mx : t%4<4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases t%4 <;> norm_num

private theorem squareTwo (x : ZMod 2) : x^2=x := by
  fin_cases x <;> rfl

private theorem parityTrace {p : ℕ} {D t f : ℤ} (h : t^2-D*f^2=4*(p:ℤ)) :
    (t:ZMod 2)=(D:ZMod 2)*(f:ZMod 2) := by
  have e := congrArg (Int.castRingHom (ZMod 2)) h
  change (((t^2-D*f^2:ℤ):ZMod 2))=(((4*(p:ℤ):ℤ):ZMod 2)) at e
  push_cast at e
  have four : (4:ZMod 2)=0 := by decide
  rw [four,zero_mul,squareTwo,squareTwo] at e
  exact sub_eq_zero.mp e

private theorem smallDivisible {p : ℕ} (prime : p.Prime) (p3 : 3<p) {z : ℤ}
    (even : (2:ℤ)∣z) (dvd : (p:ℤ)∣z) (short : |(z:ℝ)|<2*(p:ℝ)) : z=0 := by
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two prime).mpr (by omega)
  have even' : 2∣z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr even
  have dvd' : p∣z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dvd
  by_contra z0
  have n := Nat.le_of_dvd (Int.natAbs_pos.mpr z0) (cop.mul_dvd_of_dvd_of_dvd even' dvd')
  have r : (2:ℝ)*p≤(z.natAbs:ℝ) := by exact_mod_cast n
  rw [Nat.cast_natAbs,Int.cast_abs] at r
  exact (not_le_of_gt short) r

theorem exceptionalTracePair {p : ℕ} (prime : p.Prime) (p3 : 3<p)
    {D t u f g : ℤ} (D4 : D < -4)
    (tShort : (t:ℝ)^2<p) (uShort : (u:ℝ)^2<p)
    (ht : t^2-D*f^2=4*(p:ℤ)) (hu : u^2-D*g^2=4*(p:ℤ)) :
    t=u ∨ t= -u := by
  have pp : 0<(p:ℝ) := by exact_mod_cast prime.pos
  have dfive : (D:ℝ)≤ -5 := by exact_mod_cast (show D≤ -5 by omega)
  have fShort (v w : ℤ) (hv : v^2-D*w^2=4*(p:ℤ)) : (w:ℝ)^2<p := by
    have ok : (v:ℝ)^2-(D:ℝ)*(w:ℝ)^2=4*(p:ℝ) := by exact_mod_cast hv
    nlinarith only [ok,pp,sq_nonneg (v:ℝ),
      mul_le_mul_of_nonneg_right dfive (sq_nonneg (w:ℝ))]
  have term {v w : ℤ} (hv : (v:ℝ)^2<p) (hw : (w:ℝ)^2<p) : |(v:ℝ)*(w:ℝ)|<p := by
    have root := sqrt_pos.mpr pp
    have vR : |(v:ℝ)|<sqrt (p:ℝ) := lt_of_pow_lt_pow_left₀ 2 root.le (by
      rw [sq_abs,sq_sqrt pp.le]
      exact hv)
    have wR : |(w:ℝ)|<sqrt (p:ℝ) := lt_of_pow_lt_pow_left₀ 2 root.le (by
      rw [sq_abs,sq_sqrt pp.le]
      exact hw)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right vR.le (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left wR root).trans_eq (mul_self_sqrt pp.le))
  have L := term tShort (fShort u g hu)
  have R := term uShort (fShort t f ht)
  have minus : |((t*g-u*f:ℤ):ℝ)|<2*(p:ℝ) := by
    push_cast
    exact (abs_sub _ _).trans_lt (by linarith only [L,R])
  have plus : |((t*g+u*f:ℤ):ℝ)|<2*(p:ℝ) := by
    push_cast
    exact (abs_add_le _ _).trans_lt (by linarith only [L,R])
  have tPar := parityTrace ht
  have uPar := parityTrace hu
  have minusEven : (2:ℤ)∣t*g-u*f := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by
    push_cast
    rw [tPar,uPar]
    ring)
  have plusEven : (2:ℤ)∣t*g+u*f := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by
    push_cast
    rw [tPar,uPar]
    calc
      _ = (2:ZMod 2)*(D:ZMod 2)*f*g := by ring
      _ = _ := by rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_mul,zero_mul])
  have identity : (t*g-u*f)*(t*g+u*f)=4*(p:ℤ)*(g^2-f^2) := by
    linear_combination g^2*ht - f^2*hu
  have hit : (p:ℤ)∣(t*g-u*f)*(t*g+u*f) :=
    ⟨4*(g^2-f^2),by rw [identity]; ring⟩
  have primeInt : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp prime
  have zero : (t*g-u*f)*(t*g+u*f)=0 := by
    rcases primeInt.dvd_mul.mp hit with hit|hit
    · rw [smallDivisible prime p3 minusEven hit minus,zero_mul]
    · rw [smallDivisible prime p3 plusEven hit plus,mul_zero]
  have ppInt : (p:ℤ)≠0 := Int.natCast_ne_zero.mpr prime.ne_zero
  have eq : g^2=f^2 := by
    have h := identity.symm.trans zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by decide) ppInt))
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [eq] at hu
  linarith only [ht,hu]

def badOrders (p : ℕ) (D : ℤ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun m=>∃f : ℤ,discriminant p m=D*f^2)

theorem badCard {p : ℕ} (prime : p.Prime) (p3 : 3<p) {D : ℤ} (D4 : D < -4)
    (S : Finset ℕ) (central : ∀m∈S,centred p m) : (badOrders p D S).card≤2 := by
  let B := badOrders p D S
  change B.card≤2
  by_cases nonempty : B.Nonempty
  · obtain ⟨a,ha⟩ := nonempty
    obtain ⟨as,fa,ha'⟩ := mem_filter.mp ha
    have inc : B.image (trace p) ⊆ {trace p a,-trace p a} := by
      intro t ht
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      obtain ⟨ms,fm,hm'⟩ := mem_filter.mp hm
      have hex (u : ℕ) (g : ℤ) (h : discriminant p u=D*g^2) :
          (trace p u)^2-D*g^2=4*(p:ℤ) := by
        unfold discriminant at h
        linarith only [h]
      have e := exceptionalTracePair prime p3 D4 (traceSquare (central m ms))
        (traceSquare (central a as)) (hex m fm hm') (hex a fa ha')
      simpa only [mem_insert,mem_singleton] using e
    have cap := card_le_card inc
    rw [card_image_of_injective _ (traceInjective p)] at cap
    exact cap.trans (card_insert_le _ _ |>.trans (by simp))
  · rw [not_nonempty_iff_eq_empty.mp nonempty,card_empty]
    decide

end EllipticTraceExceptions
#print axioms EllipticTraceExceptions.exceptionalTracePair
#print axioms EllipticTraceExceptions.badCard
