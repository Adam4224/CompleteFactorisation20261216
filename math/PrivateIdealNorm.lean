module

public import RamifiedTranslation

@[expose] public section

/-! Astra 6.2. Positive integer norm certificates in the true quadratic
order. Clearing a denominator compares conjugate products of actual integral
ideals; the scalar norm identity survives passage to a residue ring. -/
noncomputable section
namespace PrivateIdealNorm
open QuadraticSwitch QuadraticIdeals PrivateLocalization
open scoped nonZeroDivisors

def conjugate {d : ℤ} (I : Ideal (Zsqrtd d)) := I.map (starRingEnd (Zsqrtd d))
def witness {d : ℤ} (I : Ideal (Zsqrtd d)) (n : ℤ) := I*conjugate I=Ideal.span {(n:Zsqrtd d)}

theorem principalMap {d : ℤ} (a : Zsqrtd d) : conjugate (Ideal.span {a})=Ideal.span {star a} := by
  rw [conjugate,Ideal.map_span,Set.image_singleton];rfl

theorem actualConjugate {d : ℤ} (a : ℕ) (r : ℤ) :
    conjugate (QuadraticIdeals.repr d a r)=QuadraticIdeals.conjugate d a r := by
  unfold QuadraticIdeals.repr
  change Ideal.map _ (_ ⊔ _)=_
  rw [Ideal.map_sup]
  change conjugate (Ideal.span {(a:Zsqrtd d)}) ⊔ conjugate (Ideal.span {shift d r})=_
  rw [principalMap,principalMap,star_natCast];rfl

theorem primitive {d : ℤ} (a : ℕ) (r c i j k : ℤ) (disc : (a:ℤ)*c=r^2-d)
    (cop : i*(a:ℤ)+j*(2*r)+k*c=1) : witness (QuadraticIdeals.repr d a r) a := by
  unfold witness;rw [actualConjugate,product d a r c i j k disc cop];norm_cast

theorem multiply {d : ℤ} {I J : Ideal (Zsqrtd d)} {m n : ℤ} (left : witness I m) (right : witness J n) :
    witness (I*J) (m*n) := by
  unfold witness at *
  change I*J*Ideal.map _ (I*J)=_
  rw [Ideal.map_mul]
  change I*J*(conjugate I*conjugate J)=_
  rw [show I*J*(conjugate I*conjugate J)=(I*conjugate I)*(J*conjugate J) by ac_rfl,
    left,right,Ideal.span_singleton_mul_span_singleton,Int.cast_mul]

theorem scale {d : ℤ} (x : Zsqrtd d) {I : Ideal (Zsqrtd d)} {n : ℤ} (h : witness I n) :
    witness (Ideal.span {x}*I) (x.norm*n) := by
  apply multiply _ h
  unfold witness;rw [principalMap,Ideal.span_singleton_mul_span_singleton,Zsqrtd.norm_eq_mul_conj]

theorem integerDiv {d a b : ℤ} (div : (a:Zsqrtd d)∣(b:Zsqrtd d)) : a∣b := by
  obtain ⟨z,h⟩ := div
  exact ⟨z.re,by simpa only [Zsqrtd.re_intCast,Zsqrtd.re_smul] using congrArg Zsqrtd.re h⟩

theorem unique {d n t : ℤ} {I : Ideal (Zsqrtd d)} (nz : 0≤n) (tz : 0≤t) (a : witness I n) (b : witness I t) : n=t := by
  have eq := a.symm.trans b
  exact Int.dvd_antisymm nz tz (integerDiv (Ideal.span_singleton_le_span_singleton.mp eq.ge))
    (integerDiv (Ideal.span_singleton_le_span_singleton.mp eq.le))

theorem normInteger (d a : ℤ) : ((a:Zsqrtd d)).norm=a^2 := by
  simp [Zsqrtd.norm_def,pow_two]

theorem cleared {d a n n' : ℤ} (hd : d≤0) (I J : Ideal (Zsqrtd d)) (x : Zsqrtd d)
    (nz : 0≤n) (nz' : 0≤n') (left : witness I n) (right : witness J n')
    (eq : Ideal.span {(a:Zsqrtd d)}*J=Ideal.span {x}*I) : a^2*n'=x.norm*n := by
  have start := scale (a:Zsqrtd d) right
  rw [eq,normInteger] at start
  exact unique (mul_nonneg (sq_nonneg a) nz') (mul_nonneg (Zsqrtd.norm_nonneg hd x) nz) start (scale x left)

theorem modulus {u v : ℕ} (x : RamifiedTranslation.R u v) :
    (x.norm:RamifiedTranslation.A u v)=(RamifiedTranslation.eval u v x)^2 := by
  rw [RamifiedTranslation.realPart,Zsqrtd.norm_def]
  have eq : (u:RamifiedTranslation.A u v)*(v:RamifiedTranslation.A u v)=0 := by
    simpa only [Nat.cast_mul] using (ZMod.natCast_self (u*v))
  push_cast
  calc
    _ = (x.re:RamifiedTranslation.A u v)^2+3*((u:RamifiedTranslation.A u v)*v)*x.im^2 := by ring
    _ = _ := by rw [eq];ring

theorem reductionNorm {u v : ℕ} (I J : Ideal (RamifiedTranslation.R u v)) (x : RamifiedTranslation.R u v)
    {a n n' : ℤ} (nz : 0≤n) (nz' : 0≤n') (left : witness I n) (right : witness J n')
    (eq : Ideal.span {(a:RamifiedTranslation.R u v)}*J=Ideal.span {x}*I) :
    (a:RamifiedTranslation.A u v)^2*n'=(RamifiedTranslation.eval u v x)^2*n := by
  have d : -3*(u:ℤ)*(v:ℤ)≤0 := by nlinarith only [mul_nonneg (Int.natCast_nonneg u) (Int.natCast_nonneg v)]
  have h := congrArg (fun i : ℤ => (i:RamifiedTranslation.A u v)) (cleared d I J x nz nz' left right eq)
  push_cast at h
  rwa [modulus] at h

theorem switchWitness {u v : ℕ} (cop : u.Coprime (3*v)) :
    witness (U (u:ℤ) (v:ℤ)) (RamifiedTranslation.size u v) := by
  obtain ⟨s,t,h⟩ := RamifiedTranslation.bezout cop
  rw [switchRepr,RamifiedTranslation.indexEq]
  apply primitive (u+3*v) (u:ℤ) (u:ℤ) (-t) 0 (s+t)
  · push_cast;ring
  · push_cast;linear_combination h

end PrivateIdealNorm
#print axioms PrivateIdealNorm.primitive
#print axioms PrivateIdealNorm.cleared
#print axioms PrivateIdealNorm.reductionNorm
#print axioms PrivateIdealNorm.switchWitness
