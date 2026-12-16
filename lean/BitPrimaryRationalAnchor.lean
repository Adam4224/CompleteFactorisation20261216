module

public import BitPrimaryTorsionTower
public import EllipticPrimeLocalBasis
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! Astra 6.2. A point at one finite primary level supplies a
rational-coordinate homomorphism with that anchor. The image is
primary and the map kills all rationals integral at the prime. -/
noncomputable section
namespace BitPrimaryRationalAnchor
open EllipticPrimeLocalBasis
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

variable (G : Type*) [AddCommGroup G] (ℓ : ℕ)

def primary : AddSubgroup G where
  carrier := {x | ∃ k : ℕ,ℓ^k • x=0}
  zero_mem' := ⟨0,nsmul_zero _⟩
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨j,hj⟩
    refine ⟨k+j,?_⟩
    rw [nsmul_add,pow_add,mul_nsmul,mul_nsmul',hk,hj,nsmul_zero,nsmul_zero,zero_add]
  neg_mem' := by
    rintro x ⟨k,hk⟩
    exact ⟨k,by rw [neg_nsmul,hk,neg_zero]⟩

theorem primary_property (P : primary G ℓ) : ∃ k : ℕ,ℓ^k • P=0 := by
  obtain ⟨k,e⟩ := P.property
  exact ⟨k,Subtype.ext e⟩

variable {G ℓ} [Fact ℓ.Prime]

theorem unit_injective {n : ℕ} (unit : ℓ.Coprime n) :
    Function.Injective (fun P : primary G ℓ=>n • P) := by
  intro P Q e
  change n • P=n • Q at e
  apply sub_eq_zero.mp
  have h : n • (P-Q)=0 := by rw [nsmul_sub,e,sub_self]
  obtain ⟨k,hk⟩ := primary_property G ℓ (P-Q)
  have d := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
  rw [(unit.pow_left k).gcd_eq_one] at d
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp d)

private theorem unit_surjective {n : ℕ} (unit : ℓ.Coprime n) :
    Function.Surjective (fun P : primary G ℓ=>n • P) := by
  intro P
  obtain ⟨k,kill⟩ := primary_property G ℓ P
  let e := Nat.gcdA n (ℓ^k)
  let f := Nat.gcdB n (ℓ^k)
  have h : (n:ℤ)*e+(ℓ^k:ℕ) * f=1 := by
    have b := Nat.gcd_eq_gcd_ab n (ℓ^k)
    rw [(unit.pow_left k).symm.gcd_eq_one] at b
    exact b.symm
  have killTerm : (((ℓ^k:ℕ):ℤ)*f) • P=0 := by
    rw [mul_comm,mul_zsmul,natCast_zsmul,kill,zsmul_zero]
  refine ⟨e • P,?_⟩
  calc
    n • (e • P) = ((n:ℤ)*e) • P := by rw [mul_zsmul,natCast_zsmul]
    _ = ((n:ℤ)*e+(ℓ^k:ℕ)*f) • P := by
      rw [add_zsmul,killTerm,add_zero]
    _ = P := by rw [h,one_zsmul]

variable (count : ∀ k : ℕ,Nat.card (BitPrimaryTorsionTower.torsion G (ℓ^k))=ℓ^(2*k))

include count in
private theorem prime_surjective : Function.Surjective (fun P : primary G ℓ=>ℓ • P) := by
  intro P
  obtain ⟨k,kill⟩ := P.property
  let q : BitPrimaryTorsionTower.torsion G (ℓ^k) := ⟨P.val,kill⟩
  obtain ⟨R,e⟩ := BitPrimaryTorsionTower.step_surjective count k q
  refine ⟨⟨R.val,⟨k+1,R.property⟩⟩,Subtype.ext ?_⟩
  change ℓ • R.val=P.val
  exact congrArg (fun S : BitPrimaryTorsionTower.torsion G (ℓ^k)=>S.val) e

include count in
private theorem power_surjective (k : ℕ) : Function.Surjective (fun P : primary G ℓ=>ℓ^k • P) := by
  induction k with
  | zero =>
    intro P
    exact ⟨P, by simp only [pow_zero, one_nsmul]⟩
  | succ k ih =>
    have o := ih.comp (prime_surjective count)
    simpa only [Function.comp_def,pow_succ,mul_nsmul'] using o

include count in
private theorem nsmul_surjective {n : ℕ} (nonzero : n≠0) :
    Function.Surjective (fun P : primary G ℓ=>n • P) := by
  let u := ordCompl[ℓ] n
  let k := n.factorization ℓ
  have cop : ℓ.Coprime u := Nat.coprime_ordCompl (Fact.out : ℓ.Prime) nonzero
  have split : ℓ^k*u=n := Nat.ordProj_mul_ordCompl_eq_self n ℓ
  rw [←split]
  simpa only [Function.comp_def,mul_nsmul'] using (power_surjective count k).comp (unit_surjective cop)

include count in
private theorem zsmul_surjective {n : ℤ} (nonzero : n≠0) :
    Function.Surjective (fun P : primary G ℓ=>n • P) := by
  cases n with
  | ofNat n =>
    have hn : n≠0 := by intro eq; subst n; exact nonzero rfl
    change Function.Surjective (fun P : primary G ℓ=>(n:ℤ) • P)
    simpa only [natCast_zsmul] using nsmul_surjective count hn
  | negSucc n =>
    have e : Int.negSucc n= -((n+1:ℕ):ℤ) := rfl
    intro P
    obtain ⟨Q,hQ⟩ := nsmul_surjective count (Nat.succ_ne_zero n) (-P)
    change (n+1) • Q= -P at hQ
    refine ⟨Q,?_⟩
    change Int.negSucc n • Q=P
    rw [e,neg_zsmul,natCast_zsmul,hQ,neg_neg]

private def divisible : DivisibleBy (primary G ℓ) ℤ where
  div P n := if e : n=0 then 0 else (zsmul_surjective count e P).choose
  div_zero P := by simp
  div_cancel {q} P h := by
    simp only [dif_neg h]
    exact (zsmul_surjective count h P).choose_spec

private def embedLattice (n : ℕ) : ℤ→+ℚ where
  toFun z := z • ((n:ℚ)⁻¹)
  map_zero' := zero_zsmul _
  map_add' _ _ := add_zsmul _ _ _

private def send (P : primary G ℓ) : ℤ→+primary G ℓ where
  toFun z := z • P
  map_zero' := zero_zsmul _
  map_add' _ _ := add_zsmul _ _ _

include count in
/-- One finite anchor determines a rational map with primary image and
vanishing on the original integers. -/
theorem anchor (n : ℕ) (pos : 0<n) (P : primary G ℓ) (kill : n • P=0) :
    ∃ q : ℚ→+primary G ℓ,q ((n:ℚ)⁻¹)=P ∧ q 1=0 := by
  letI : DivisibleBy (primary G ℓ) ℤ := divisible count
  have nz : (n:ℚ)≠0 := by exact_mod_cast pos.ne'
  have injective : Function.Injective (embedLattice n) := by
    intro x y e
    change x • ((n:ℚ)⁻¹)=y • ((n:ℚ)⁻¹) at e
    rw [zsmul_eq_mul,zsmul_eq_mul] at e
    exact_mod_cast (mul_right_cancel₀ (inv_ne_zero nz) e)
  obtain ⟨u,hu⟩ := (Module.Baer.of_divisible (primary G ℓ)).extension_property_addMonoidHom
    (embedLattice n) injective (send P)
  have atOne := DFunLike.congr_fun hu (1:ℤ)
  change u ((1:ℤ) • ((n:ℚ)⁻¹))=(1:ℤ) • P at atOne
  rw [one_zsmul,one_zsmul] at atOne
  refine ⟨u,atOne,?_⟩
  have c : n • ((n:ℚ)⁻¹)=1 := by rw [nsmul_eq_mul,mul_inv_cancel₀ nz]
  rw [←c,map_nsmul,atOne,kill]

theorem kills_integral (q : ℚ→+primary G ℓ) (unit : q 1=0) {x : ℚ} (hx : integral ℓ x) :
    q x=0 := by
  have cp : ℓ.Coprime x.den :=
    (Nat.coprime_or_dvd_of_prime (Fact.out : ℓ.Prime) _).resolve_right hx
  apply unit_injective cp
  change x.den • q x=x.den • (0:primary G ℓ)
  rw [nsmul_zero,←map_nsmul]
  have h : x.den • x=x.num • (1:ℚ) := by
    rw [nsmul_eq_mul,zsmul_eq_mul,mul_one,mul_comm]
    have nz : (x.den:ℚ)≠0 := by exact_mod_cast x.den_nz
    exact (eq_div_iff nz).mp (Rat.num_div_den x).symm
  rw [h,map_zsmul,unit,zsmul_zero]

end BitPrimaryRationalAnchor

set_option linter.hashCommand false in
#print axioms BitPrimaryRationalAnchor.anchor
set_option linter.hashCommand false in
#print axioms BitPrimaryRationalAnchor.kills_integral
