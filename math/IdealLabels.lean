module

public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Prime-ideal parity for primitive linear atoms. -/

open Polynomial IsDedekindDomain
open scoped Classical
namespace IdealLabels

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Outside the ideal an integral element has valuation exactly one. -/
theorem localUnit (v : HeightOneSpectrum R) {x : R} (hx : x ∉ v.asIdeal) :
    v.intValuation x = 1 := by
  exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hx

/-- The valuation at a simple residue root is exactly the valuation of the
linear factor, for any ramification index. This avoids factoring the prime
ideal or choosing a uniformizer. -/
theorem simpleRoot (v : HeightOneSpectrum R) (f : R[X]) (t x : R)
    (root : f.eval t=0) (near : x-t ∈ v.asIdeal)
    (simple : (derivative f).eval t ∉ v.asIdeal) :
    v.intValuation (f.eval x) = v.intValuation (x-t) := by
  obtain ⟨k,hk⟩ := f.binomExpansion t (x-t)
  rw [add_sub_cancel, root,zero_add] at hk
  have aux : (derivative f).eval t + k*(x-t) ∉ v.asIdeal := by
    intro h
    have dif := v.asIdeal.sub_mem h (v.asIdeal.mul_mem_left k near)
    exact simple (by simpa only [add_sub_cancel_right] using dif)
  have product : f.eval x = ((derivative f).eval t+k*(x-t))*(x-t) := by
    rw [hk]; ring
  rw [product,map_mul,localUnit v aux,one_mul]

/-- Scaling the variable and differentiating commutes up to the expected
power of the denominator. This identity also holds in finite characteristic. -/
theorem scaledDerivative {T : Type*} [CommRing T] (f : T[X]) (b x : T) :
    b * (derivative (scaleRoots f b)).eval (b*x) = b^f.natDegree * (derivative f).eval x := by
  have eq : (scaleRoots f b).comp (C b * X) = C (b^f.natDegree) * f := by
    have h := scaleRoots_eval₂_mul (p := f) (C : T →+* T[X]) X b
    simpa only [comp,Polynomial.eval₂_C_X,← map_pow] using h
  have h := congrArg (fun q : T[X] => (derivative q).eval x) eq
  simp only [derivative_comp,derivative_mul,derivative_C,derivative_X,zero_mul,mul_one,
    zero_add,eval_mul,eval_comp,eval_C,eval_X] at h
  simpa only [mul_comm] using h


/-- The integer on the right is the cleared homogeneous evaluation. A simple
root label is the only residue class whose valuation can contribute. -/
theorem homogeneousLabel (v : HeightOneSpectrum R) (f : R[X]) (beta x b : R)
    (root : f.eval beta=0) (good : (derivative f).eval beta ∉ v.asIdeal)
    (primitive : x-b*beta ∈ v.asIdeal → b ∉ v.asIdeal) :
    v.intValuation (x-b*beta) =
      if x-b*beta ∈ v.asIdeal then v.intValuation ((scaleRoots f b).eval x) else 1 := by
  classical
  split_ifs with near
  · have simple : (derivative (scaleRoots f b)).eval (b*beta) ∉ v.asIdeal := by
      intro h
      have mem := v.asIdeal.mul_mem_left b h
      rw [scaledDerivative] at mem
      rcases v.isPrime.mem_or_mem mem with lhs | rhs
      · exact (primitive near) (v.isPrime.mem_of_pow_mem _ lhs)
      · exact good rhs
    have z := scaleRoots_eval₂_mul (p := f) (RingHom.id R) beta b
    have scaledRoot : (scaleRoots f b).eval (b*beta) = 0 := by
      change (scaleRoots f b).eval (b*beta)= b^f.natDegree * (f.eval beta) at z
      rw [z,root,mul_zero]
    exact (simpleRoot v _ _ _ scaledRoot near simple).symm
  · exact localUnit _ near


/-- A prime ideal above p sees exactly the rational p-adic exponent, up to
its own fixed ramification factor. The prime-to-p part is a local unit. -/
theorem rationalNat (v : HeightOneSpectrum R) (p n : ℕ) [CharP (R ⧸ v.asIdeal) p]
    (hp : p.Prime) (hn : n≠0) :
    v.intValuation (n:R) = (v.intValuation (p:R))^(n.factorization p) := by
  let t := n/(p^n.factorization p)
  have split : (p:R)^n.factorization p*(t:R) = (n:R) := by
    exact (by simpa only [Nat.cast_mul,Nat.cast_pow,t] using
      congrArg (fun k : ℕ => (k:R)) (Nat.ordProj_mul_ordCompl_eq_self n p))
  have unit : (t:R) ∉ v.asIdeal := by
    intro h
    have hq := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_natCast, CharP.cast_eq_zero_iff _ p] at hq
    exact Nat.not_dvd_ordCompl hp hn hq
  rw [← split,map_mul,map_pow,localUnit v unit,mul_one]

theorem rationalInt (v : HeightOneSpectrum R) (p : ℕ) [CharP (R ⧸ v.asIdeal) p]
    (hp : p.Prime) (n : ℤ) (hn : n≠0) :
    v.intValuation (n:R) = (v.intValuation (p:R))^(n.natAbs.factorization p) := by
  have pos := rationalNat v p n.natAbs hp (Int.natAbs_ne_zero.mpr hn)
  rcases Int.natAbs_eq n with h | h
  · have hh : (n:R)=(n.natAbs:R) := by
      simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k:R)) h
    rw [hh]; exact pos 
  · have hh : (n:R)=-(n.natAbs:R) := by
      simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun k : ℤ => (k:R)) h
    rw [hh,v.intValuation.map_neg]
    exact pos


section RationalLabels
variable {p : ℕ} [Fact p.Prime] (v : HeightOneSpectrum R) [CharP (R ⧸ v.asIdeal) p]

theorem primitiveDenominator (beta : R) (A a b : ℤ) (hA : (A:R) ∉ v.asIdeal)
    (prim : IsCoprime a b) (near : (A:R)*(a:R)-(b:R)*beta ∈ v.asIdeal) :
    (b:R) ∉ v.asIdeal := by
  intro hb
  have mul := v.asIdeal.add_mem near (v.asIdeal.mul_mem_right beta hb)
  rw [sub_add_cancel] at mul
  have ha := (v.isPrime.mem_or_mem mul).resolve_left hA
  obtain ⟨l,k,hl⟩ := prim
  have one := v.asIdeal.add_mem (v.asIdeal.mul_mem_left (l:R) ha) (v.asIdeal.mul_mem_left (k:R) hb)
  have eq := congrArg (fun z : ℤ => (z:R)) hl
  simp only [Int.cast_add,Int.cast_mul,Int.cast_one] at eq
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (eq ▸ one))

def slopeLabel (a b : ℤ) (r : ZMod p) : Prop := (b:ZMod p)≠0 ∧ (a:ZMod p)=(b:ZMod p)*r

/-- A prime ideal with a matching rational point selects exactly one public
slope label. The residue field may be larger than its prime field. -/
theorem matches_iff (beta : R) (A a b : ℤ) (hA : (A:R) ∉ v.asIdeal)
    (prim : IsCoprime a b) (r : ZMod p)
    (root : Ideal.Quotient.mk v.asIdeal beta =
      (A : R ⧸ v.asIdeal) * ZMod.castHom (dvd_refl p) (R ⧸ v.asIdeal) r) :
    (A:R)*(a:R)-(b:R)*beta ∈ v.asIdeal ↔ slopeLabel a b r := by
  let inc := ZMod.castHom (dvd_refl p) (R ⧸ v.asIdeal)
  have inj : Function.Injective inc := ZMod.castHom_injective (R ⧸ v.asIdeal)
  have nz : (A : R ⧸ v.asIdeal) ≠ 0 := by
    intro hz
    apply hA
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_intCast] using hz
  have eq : (A:R)*(a:R)-(b:R)*beta ∈ v.asIdeal ↔ (a:ZMod p)=(b:ZMod p)*r := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,map_mul,map_intCast,map_intCast,map_intCast,
      sub_eq_zero,root,mul_left_comm (b:R ⧸ v.asIdeal),mul_right_inj' nz]
    exact ⟨fun h => inj (by simpa only [map_mul,map_intCast] using h),
      fun h => by simpa only [map_mul,map_intCast] using congrArg inc h⟩
  constructor
  · intro h
    refine ⟨?_,eq.mp h⟩
    intro hz
    apply primitiveDenominator v beta A a b hA prim h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_intCast,map_zero] using congrArg inc hz
  · exact fun h => eq.mpr h.2

theorem slope_exists (beta : R) (A a b : ℤ) (hA : (A:R) ∉ v.asIdeal)
    (prim : IsCoprime a b) (near : (A:R)*(a:R)-(b:R)*beta ∈ v.asIdeal) :
    ∃ r : ZMod p, Ideal.Quotient.mk v.asIdeal beta =
      (A : R ⧸ v.asIdeal) * ZMod.castHom (dvd_refl p) (R ⧸ v.asIdeal) r := by
  let inc := ZMod.castHom (dvd_refl p) (R ⧸ v.asIdeal)
  have nz : (b : R ⧸ v.asIdeal)≠0 := by
    intro h
    apply primitiveDenominator v beta A a b hA prim near
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_intCast] using h
  have hq := Ideal.Quotient.eq_zero_iff_mem.mpr near
  simp only [map_sub,map_mul,map_intCast,sub_eq_zero] at hq
  have bp : (b:ZMod p)≠0 := fun h => nz (by simpa only [map_intCast,map_zero] using congrArg inc h)
  let r := (a:ZMod p)/(b:ZMod p)
  have br : (b:ZMod p)*r=a := by dsimp only [r]; field_simp
  have br' : (b:R ⧸ v.asIdeal)*inc r=a := by simpa only [map_mul,map_intCast] using congrArg inc br
  refine ⟨r,?_⟩
  apply mul_left_cancel₀ nz
  change (b:R ⧸ v.asIdeal)*_=(b:R ⧸ v.asIdeal)*((A:R ⧸ v.asIdeal)*inc r)
  rw [mul_left_comm (b:R ⧸ v.asIdeal),br']
  exact hq.symm

end RationalLabels


/-- Homogenisation commutes with clearing the leading coefficient, so the
valuation proof can use the *stored* primitive form, without factoring A. -/
theorem primitiveNorm (f g : ℤ[X]) (A a b : ℤ) (d : ℕ)
    (hA : A≠0) (hb : b≠0) (degF : f.natDegree=d+1) (degG : g.natDegree=d+1)
    (monicForm : f.scaleRoots A = C A * g) :
    (g.scaleRoots b).eval (A*a)=A^d*(f.scaleRoots b).eval a := by
  let castQ := Int.castRingHom ℚ
  let x := (a:ℚ)/(b:ℚ)
  have bq : (b:ℚ)≠0 := by exact_mod_cast hb
  have aq : (A:ℚ)≠0 := by exact_mod_cast hA
  have bx : (b:ℚ)*x=a := by dsimp only [x]; field_simp
  have gx : (b:ℚ)*((A:ℚ)*x)=(A:ℚ)*(a:ℚ) := by rw [mul_left_comm,bx]
  have norm := scaleRoots_eval₂_mul (p:=f) castQ x A
  rw [monicForm,eval₂_mul,eval₂_C,degF,pow_succ] at norm
  have reduced : eval₂ castQ ((A:ℚ)*x) g=(A:ℚ)^d * eval₂ castQ x f := by
    apply mul_left_cancel₀ aq
    change (A:ℚ)*eval₂ castQ ((A:ℚ)*x) g = (A:ℚ)^d*(A:ℚ)*eval₂ castQ x f at norm
    exact norm.trans (by ac_rfl)
  have fg := scaleRoots_eval₂_mul (p:=g) castQ ((A:ℚ)*x) b
  have ff := scaleRoots_eval₂_mul (p:=f) castQ x b
  change eval₂ castQ ((b:ℚ)*((A:ℚ)*x)) _ = (b:ℚ)^g.natDegree * _ at fg
  change eval₂ castQ ((b:ℚ)*x) _ = (b:ℚ)^f.natDegree * _ at ff
  rw [gx,degG,reduced] at fg
  rw [bx,degF] at ff
  apply (Int.cast_injective (α:=ℚ))
  change castQ _ = castQ _
  simp only [map_mul,map_pow,Polynomial.hom_eval₂,Polynomial.eval]
  change eval₂ castQ ((A:ℚ)*(a:ℚ)) _ = (A:ℚ)^d*eval₂ castQ (a:ℚ) _
  rw [fg,ff]; ring


/-- Coprimality computed in the public prime field implies simplicity in
every residue field of the ring of integers above that rational prime. -/
theorem simpleOfCoprime (v : HeightOneSpectrum R) (p : ℕ) [CharP (R ⧸ v.asIdeal) p]
    (g : ℤ[X]) (beta : R) (root : (g.map (Int.castRingHom R)).eval beta=0)
    (coprime : IsCoprime (g.map (Int.castRingHom (ZMod p)))
      ((derivative g).map (Int.castRingHom (ZMod p)))) :
    (derivative (g.map (Int.castRingHom R))).eval beta ∉ v.asIdeal := by
  let red := Ideal.Quotient.mk v.asIdeal
  let inc := ZMod.castHom (dvd_refl p) (R ⧸ v.asIdeal)
  let ev := eval₂RingHom inc (red beta)
  have eq (f : ℤ[X]) : ev (f.map (Int.castRingHom (ZMod p))) =
      red ((f.map (Int.castRingHom R)).eval beta) := by
    change eval₂ inc (red beta) (f.map _) = _
    rw [eval₂_map,eval_map,hom_eval₂]
    rw [RingHom.ext_int (inc.comp _) (red.comp _)]
  intro h
  rw [derivative_map] at h
  have bad := Ideal.Quotient.eq_zero_iff_mem.mpr h
  obtain ⟨u,w,hu⟩ := coprime.map ev
  rw [eq,eq,root,map_zero,show red _=0 from bad,mul_zero,mul_zero,add_zero] at hu
  exact zero_ne_one hu


/-- The homogeneous norm equality transported into the actual integer ring. -/
theorem normInOrder (f g : ℤ[X]) (A a b : ℤ) (d : ℕ) (hA : A≠0) (hb : b≠0)
    (degF : f.natDegree=d+1) (degG : g.natDegree=d+1) (monic : g.Monic)
    (monicForm : f.scaleRoots A=C A*g) :
    ((g.map (Int.castRingHom R)).scaleRoots (b:R)).eval ((A:R)*(a:R)) =
      (A:R)^d * (((f.scaleRoots b).eval a:ℤ):R) := by
  let castR := Int.castRingHom R
  have lc : castR g.leadingCoeff ≠ 0 := by rw [monic.leadingCoeff,map_one]; exact one_ne_zero
  have h := congrArg castR (primitiveNorm f g A a b d hA hb degF degG monicForm)
  rw [map_mul,map_pow] at h
  change ((g.map castR).scaleRoots (castR b)).eval (castR A*castR a) = _
  rw [← map_scaleRoots g b castR lc,← map_mul,eval_map,eval₂_at_apply]
  exact h

#print axioms normInOrder

#print axioms simpleOfCoprime

#print axioms primitiveNorm

#print axioms matches_iff

#print axioms rationalInt

#print axioms homogeneousLabel

#print axioms localUnit
#print axioms simpleRoot
#print axioms scaledDerivative
end IdealLabels
