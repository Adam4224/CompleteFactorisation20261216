module

public import EllipticGeneratedKernel
import all EllipticGeneratedKernel

@[expose] public section

/-! Astra 6.2. Finiteness of the prescribed quotient kernel from
geometric primary torsion lifts that kill integral coordinates. The
argument uses integer residue representatives of bounded denominator. -/
noncomputable section
namespace EllipticFiniteGeneratedKernel
open EllipticFrobeniusForms EllipticGeneratedKernel EllipticPrimeLocalBasis
open EllipticLocalLatticeGlue EllipticFrobeniusGroup
open EllipticQuotientTorsion (Coords)
open EllipticVeluDescent (Points)
open private killedByCoprime from EllipticGeneratedKernel
open scoped Classical Matrix WeierstrassCurve.Affine
set_option maxHeartbeats 9000000
set_option maxRecDepth 15000

/-- Multiplication by the denominator of a local integer can be undone
on the image of a primary lift. Reduce the resulting numerator modulo
`D` after using Bézout, keeping the same image under the lift. -/
theorem primaryResidue {A : Type*} [AddCommGroup A] (f : ℚ →+ A) {ell D : ℕ}
    (prime : ell.Prime) (pos : 0<D) (primary : ∀ x,∃ n : ℕ,(ell^n) • f x=0)
    (ints : ∀ z : ℤ,f (z:ℚ)=0) (x : ℚ) (inside : integral ell ((D:ℚ)*x)) :
    ∃ r : Fin D, f x=f ((r.val:ℚ)/(D:ℚ)) := by
  let a := ((D:ℚ)*x).num
  let b := ((D:ℚ)*x).den
  let v := (a:ℚ)/(D:ℚ)
  have Dq : (D:ℚ)≠0 := by exact_mod_cast pos.ne'
  have bq : (b:ℚ)≠0 := by exact_mod_cast (Rat.den_pos ((D:ℚ)*x)).ne'
  have fraction : (a:ℚ)/(b:ℚ)=(D:ℚ)*x := Rat.num_div_den _
  have bx : (b:ℚ)*x=v := by
    apply (eq_div_iff Dq).mpr
    calc
      _ = ((D:ℚ)*x)*(b:ℚ) := by ring
      _ = (a:ℚ) := ((div_eq_iff bq).mp fraction).symm
  obtain ⟨n,dead⟩ := primary v
  have lfree : ¬ell∣b := inside
  have cop : b.Coprime (ell^n) := ((prime.coprime_iff_not_dvd.mpr lfree).symm).pow_right n
  let u := b.gcdA (ell^n)
  let z : ℤ := u*a
  have bez : (b:ℤ)*u+((ell^n:ℕ):ℤ)*b.gcdB (ell^n)=1 := by
    simpa only [u,cop.gcd_eq_one,Nat.cast_one] using (Nat.gcd_eq_gcd_ab b (ell^n)).symm
  have dropped : (((ell^n:ℕ):ℤ)*b.gcdB (ell^n)) • f v=0 := by
    rw [mul_comm,mul_zsmul,natCast_zsmul,dead,zsmul_zero]
  have inverse : ((b:ℤ)*u) • f v=f v := by
    have k := congrArg (fun w : ℤ=>w • f v) bez
    simpa only [add_zsmul,dropped,add_zero,one_zsmul] using k
  have original : b • f x=f v := by
    rw [←map_nsmul,nsmul_eq_mul,bx]
  have represented : f ((z:ℚ)/(D:ℚ))=u • f v := by
    rw [←map_zsmul,zsmul_eq_mul]
    congr 1
    dsimp [z,v]
    push_cast
    ring
  have multiply : b • (f x-f ((z:ℚ)/(D:ℚ)))=0 := by
    rw [nsmul_sub,original,represented,←natCast_zsmul (u • f v) b,←mul_zsmul,inverse,sub_self]
  obtain ⟨k,hk⟩ := primary (x-(z:ℚ)/(D:ℚ))
  rw [map_sub] at hk
  have same : f x=f ((z:ℚ)/(D:ℚ)) := sub_eq_zero.mp
    (killedByCoprime (((prime.coprime_iff_not_dvd.mpr lfree).symm).pow_right k) multiply hk)
  have Dz : 0<(D:ℤ) := by exact_mod_cast pos
  let r := z%(D:ℤ)
  have r0 : 0≤r := Int.emod_nonneg _ Dz.ne'
  have rt : r<(D:ℤ) := Int.emod_lt_of_pos _ Dz
  have rc : (r.toNat:ℤ)=r := Int.toNat_of_nonneg r0
  let i : Fin D := ⟨r.toNat,by exact_mod_cast (show (r.toNat:ℤ)<(D:ℤ) by rw [rc]; exact rt)⟩
  refine ⟨i,same.trans ?_⟩
  have parts : (r:ℚ)+(D:ℚ)*((z/(D:ℤ):ℤ):ℚ)=(z:ℚ) := by
    exact_mod_cast (Int.emod_add_mul_ediv z (D:ℤ))
  have reduced : (z:ℚ)/(D:ℚ)=(r:ℚ)/(D:ℚ)+((z/(D:ℤ):ℤ):ℚ) := by
    apply (div_eq_iff Dq).mpr
    field_simp [Dq]
    linear_combination -parts
  rw [reduced,map_add,ints,add_zero]
  have ration : (r.toNat:ℚ)=r := by exact_mod_cast rc
  change f ((r:ℚ)/(D:ℚ))=f ((r.toNat:ℚ)/(D:ℚ))
  rw [ration]

private theorem adjugateLeft (C : MatrixTwo) :
    rational (adjugate C)*rational C=(det C:ℚ) • (1:RMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals rw [Matrix.mul_apply,Fin.sum_univ_two]
  · change (C.d:ℚ)*C.a+(-(C.b:ℚ))*C.c=(det C:ℚ)*1
    simp only [det,Int.cast_sub,Int.cast_mul]
    ring
  · change (C.d:ℚ)*C.b+(-(C.b:ℚ))*C.d=(det C:ℚ)*0
    ring
  · change (-(C.c:ℚ))*C.a+(C.a:ℚ)*C.c=(det C:ℚ)*0
    ring
  · change (-(C.c:ℚ))*C.b+(C.a:ℚ)*C.d=(det C:ℚ)*1
    simp only [det,Int.cast_sub,Int.cast_mul]
    ring

theorem denominator (C : MatrixTwo) {ell : ℕ} (prime : ell.Prime) (v : Coords)
    (inLattice : ∀ i,integral ell ((rational C *ᵥ v) i)) (i : Fin 2) :
    integral ell (((det C).natAbs:ℚ)*v i) := by
  let B := rational (adjugate C)
  have br : IntegralAt ell B := rational_entries ell prime (adjugate C)
  have local' : integral ell ((B *ᵥ (rational C *ᵥ v)) i) := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    exact EllipticPrimeLocalBasis.add prime
      (EllipticPrimeLocalBasis.mul prime (br i 0) (inLattice 0))
      (EllipticPrimeLocalBasis.mul prime (br i 1) (inLattice 1))
  have e : B *ᵥ (rational C *ᵥ v)=(det C:ℚ) • v := by
    rw [Matrix.mulVec_mulVec,show B*rational C=_ from adjugateLeft C,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [e] at local'
  change integral ell ((det C:ℚ)*v i) at local'
  by_cases sign : 0≤det C
  · have same : (((det C).natAbs:ℕ):ℤ)=det C := by rw [Int.natCast_natAbs,abs_of_nonneg sign]
    have sameQ : ((det C).natAbs:ℚ)=(det C:ℚ) := by
      simpa only [Int.cast_natCast] using (congrArg (fun d : ℤ=>(d:ℚ)) same)
    rw [sameQ]
    exact local'
  · have same : (((det C).natAbs:ℕ):ℤ)= -det C := by rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge sign)]
    have sameQ : ((det C).natAbs:ℚ)= -(det C:ℚ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using (congrArg (fun d : ℤ=>(d:ℚ)) same)
    rw [sameQ,neg_mul]
    exact EllipticPrimeLocalBasis.neg local'

def axis (i : Fin 2) : ℚ →+ Coords where
  toFun t := fun j=>if j=i then t else 0
  map_zero' := by funext j; by_cases h : j=i <;> simp [h]
  map_add' a b := by funext j; by_cases h : j=i <;> simp [h]

theorem axisSum (v : Coords) : axis 0 (v 0)+axis 1 (v 1)=v := by
  funext i
  fin_cases i <;> simp [axis]

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p} {t : ℤ} {M : MatrixTwo}

/-- A sufficient special case for the two lattice inclusions, for example
when the Frobenius coordinates are an integral local basis. -/
def exactLocal (L : BaseLifts (K:=K) a b t) : Prop :=
  ∀ (ell : AwayPrime p) (v : Coords),L.lift ell v=0 ↔ ∀ i,integral ell.1 (v i)

/-- Only vanishing on the integral lattice is needed below for the finite
support and finite-cardinality proofs. -/
def killsIntegral (L : BaseLifts (K:=K) a b t) : Prop :=
  ∀ (ell : AwayPrime p) (v : Coords),(∀ i,integral ell.1 (v i))→L.lift ell v=0

theorem exact_kills (L : BaseLifts (K:=K) a b t) (H : exactLocal L) : killsIntegral L :=
  fun ell v h=>(H ell v).mpr h

/-- The local kernel lattices may be larger than the standard lattice.
A single characteristic-unit integer bounds their denominators. -/
def boundedIntegral (L : BaseLifts (K:=K) a b t) (d : ℤ) : Prop :=
  ∀ (ell : AwayPrime p) (v : Coords),L.lift ell v=0→∀ i,integral ell.1 ((d:ℚ)*v i)

def dilate (d : ℤ) (C : MatrixTwo) : MatrixTwo := ⟨d*C.a,d*C.b,d*C.c,d*C.d⟩

theorem rational_dilate (d : ℤ) (C : MatrixTwo) : rational (dilate d C)=(d:ℚ) • rational C := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [rational,dilate,EllipticDeligneObjects.entries,Matrix.smul_apply,smul_eq_mul,Int.cast_mul]

def scaled (N : Normalization p t M) (d : ℤ) (unit : ¬(p:ℤ)∣d) : Normalization p t M where
  C := dilate d N.C
  unit := by
    have eq : det (dilate d N.C)=d^2*det N.C := by simp only [det,dilate]; ring
    intro hd
    have a : (d:ZMod p)≠0 := fun z=>unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
    have b : (det N.C:ZMod p)≠0 := fun z=>N.unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
    have bad : (det (dilate d N.C):ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [eq,Int.cast_mul,Int.cast_pow] at bad
    exact (mul_ne_zero (pow_ne_zero _ a) b) bad
  commutes := by rw [rational_dilate,Matrix.mul_smul,Matrix.smul_mul,N.commutes]

theorem scaled_inclusion (L : BaseLifts (K:=K) a b t) (N : Normalization p t M)
    (d : ℤ) (unit : ¬(p:ℤ)∣d) (bound : boundedIntegral L d) (ell : AwayPrime p) :
    (L.lift ell).ker≤localLattice (rational (scaled N d unit).C) ell.1 ell.2.1 := by
  intro v killed i
  have hv := bound ell v killed
  have hC := rational_entries ell.1 ell.2.1 N.C
  change integral ell.1 ((rational (dilate d N.C) *ᵥ v) i)
  rw [rational_dilate,Matrix.smul_mulVec,←Matrix.mulVec_smul,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact EllipticPrimeLocalBasis.add ell.2.1
    (EllipticPrimeLocalBasis.mul ell.2.1 (hC i 0) (hv 0))
    (EllipticPrimeLocalBasis.mul ell.2.1 (hC i 1) (hv 1))

theorem determinant_pos (N : Normalization p t M) : 0<(det N.C).natAbs := by
  apply Int.natAbs_pos.mpr
  intro zero
  apply N.unit
  rw [zero]
  exact dvd_zero _

theorem local_inclusion (L : BaseLifts (K:=K) a b t) (N : Normalization p t M) (H : exactLocal L)
    (ell : AwayPrime p) : (L.lift ell).ker≤localLattice (rational N.C) ell.1 ell.2.1 := by
  intro v killed i
  have hv := (H ell v).mp killed
  have hC := rational_entries ell.1 ell.2.1 N.C
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact EllipticPrimeLocalBasis.add ell.2.1
    (EllipticPrimeLocalBasis.mul ell.2.1 (hC i 0) (hv 0))
    (EllipticPrimeLocalBasis.mul ell.2.1 (hC i 1) (hv 1))

theorem finite_component (L : BaseLifts (K:=K) a b t) (N : Normalization p t M) (H : killsIntegral L)
    (ell : AwayPrime p) : Finite (component L N ell) := by
  let D := (det N.C).natAbs
  let encode (q : Fin 2→Fin D) : Points K a b := L.lift ell (fun i=>((q i).val:ℚ)/(D:ℚ))
  have cover : (↑(component L N ell) : Set (Points K a b)) ⊆ Set.range encode := by
    rintro _ ⟨v,hv,rfl⟩
    have one (i : Fin 2) : ∃ r : Fin D, L.lift ell (axis i (v i))=
        L.lift ell (axis i ((r.val:ℚ)/(D:ℚ))) := by
      apply primaryResidue ((L.lift ell).comp (axis i)) ell.2.1 (determinant_pos N)
      · intro x
        exact L.primary ell (axis i x)
      · intro z
        apply H ell
        intro j
        by_cases e : j=i
        · simpa [axis,e] using int ell.1 ell.2.1 z
        · simpa [axis,e] using int ell.1 ell.2.1 0
      · exact denominator N.C ell.2.1 v hv i
    choose r hr using one
    refine ⟨r,?_⟩
    change L.lift ell (fun i=>((r i).val:ℚ)/(D:ℚ))=L.lift ell v
    rw [←axisSum (fun i=>((r i).val:ℚ)/(D:ℚ)),←axisSum v,map_add,map_add,hr 0,hr 1]
  exact ((Set.finite_range encode).subset cover).to_subtype

theorem component_trivial (L : BaseLifts (K:=K) a b t) (N : Normalization p t M) (H : killsIntegral L)
    (ell : AwayPrime p) (away : ¬ell.1∣(det N.C).natAbs) : component L N ell=⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨v,hv,rfl⟩
  change L.lift ell v=0
  have kill : (det N.C).natAbs • L.lift ell v=0 := by
    rw [←map_nsmul]
    apply H ell
    intro i
    change integral ell.1 ((det N.C).natAbs • v i)
    rw [nsmul_eq_mul]
    exact denominator N.C ell.2.1 v hv i
  obtain ⟨j,hj⟩ := L.primary ell v
  exact killedByCoprime ((ell.2.1.coprime_iff_not_dvd.mpr away).pow_left j) hj kill

/-- No geometric torsion-cardinality bound is needed once the lift kills
integral coordinates. The generated subgroup is supported on the
characteristic-away prime divisors of the normalization determinant. -/
theorem finite_generated (L : BaseLifts (K:=K) a b t) (N : Normalization p t M)
    (H : killsIntegral L) : Finite (generated L N) := by
  classical
  let F := (det N.C).natAbs.primeFactors.filter (fun q=>q≠p)
  let toLabel : ↥F ↪ AwayPrime p := ⟨fun q=>⟨q.1,
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp q.2).1,(Finset.mem_filter.mp q.2).2⟩,
    fun _ _ h=>Subtype.ext (congrArg (fun ell : AwayPrime p=>ell.1) h)⟩
  let S := F.attach.map toLabel
  apply finiteFromSupport L N S (fun ell _=>finite_component L N H ell)
  intro ell absent
  apply component_trivial L N H ell
  intro div
  have inside : ell.1∈F := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨ell.2.1,div,(determinant_pos N).ne'⟩,ell.2.2⟩
  apply absent
  exact Finset.mem_map.mpr ⟨⟨ell.1,inside⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩

end EllipticFiniteGeneratedKernel
set_option linter.hashCommand false in
#print axioms EllipticFiniteGeneratedKernel.primaryResidue
set_option linter.hashCommand false in
#print axioms EllipticFiniteGeneratedKernel.local_inclusion
set_option linter.hashCommand false in
#print axioms EllipticFiniteGeneratedKernel.scaled_inclusion
set_option linter.hashCommand false in
#print axioms EllipticFiniteGeneratedKernel.finite_generated
