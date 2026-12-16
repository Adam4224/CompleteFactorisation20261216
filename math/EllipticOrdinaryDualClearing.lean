module

public import EllipticSeparableOrdinaryMass
public import Mathlib.Algebra.Group.Hom.End

@[expose] public section

/-! Astra 6.2. The ordinary rational scalar is recovered by clearing a
discriminant. The calculation uses elementary dual and integer trace
identities on the actual geometric point group, with no supplied
endomorphism-algebra identification. -/
noncomputable section
namespace EllipticOrdinaryDualClearing
open EllipticTraceExceptions EllipticOrdinaryLocalMass EllipticQuotientTorsion
open EllipticPrimeLocalBasis EllipticPrimeToPComparison EllipticLocalLatticeGlue
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 12000

def first (p t s j : ℤ) : ℤ := s*(t^2-2*p)-t*j
def second (t s j : ℤ) : ℤ := 2*j-s*t

private theorem commutativeClear {R : Type*} [CommRing R]
    (p t s j : ℤ) (F η : R) (frob : F*F-(t:R)*F+(p:R)=0)
    (trace : F*η+((s:R)-η)*((t:R)-F)=(j:R)) :
    ((t^2-4*p:ℤ):R)*η=(first p t s j:R)+(second t s j:R)*F := by
  simp only [first,second,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  linear_combination (2*F-(t:R))*trace-(4*η-2*(s:R))*frob

theorem clear {R : Type*} [Ring R] (p t s j : ℤ) (F V η ξ : R)
    (commute : F*η=η*F) (frobTrace : F+V=(t:R)) (frobNorm : F*V=(p:R))
    (etaTrace : η+ξ=(s:R)) (productTrace : F*η+ξ*V=(j:R)) :
    ((t^2-4*p:ℤ):R)*η=(first p t s j:R)+(second t s j:R)*F := by
  have Vexact : V=(t:R)-F := (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using frobTrace)
  have ξexact : ξ=(s:R)-η := (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using etaTrace)
  have f : F*F-(t:R)*F+(p:R)=0 := by
    have c : F*(t:R)=(t:R)*F := (Int.cast_commute t F).symm.eq
    rw [Vexact,mul_sub,c] at frobNorm
    rw [←frobNorm]
    abel
  rw [Vexact,ξexact] at productTrace
  let T : Subring R := Subring.centralizer ({F,η}:Set R)
  have fT : F∈T := by
    apply Subring.mem_centralizer_iff.mpr
    intro g hg
    rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hg : g=F ∨ g=η) with rfl|rfl
    · rfl
    · exact commute.symm
  have eT : η∈T := by
    apply Subring.mem_centralizer_iff.mpr
    intro g hg
    rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hg : g=F ∨ g=η) with rfl|rfl
    · exact commute
    · rfl
  let F' : T := ⟨F,fT⟩
  let η' : T := ⟨η,eT⟩
  let Z := Subring.center T
  have fZ : F'∈Z := by
    apply Subring.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    exact ((Subring.mem_centralizer_iff.mp g.2) F (by simp)).symm
  have eZ : η'∈Z := by
    apply Subring.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    exact ((Subring.mem_centralizer_iff.mp g.2) η (by simp)).symm
  let Fz : Z := ⟨F',fZ⟩
  let ηz : Z := ⟨η',eZ⟩
  have hF : Fz*Fz-(t:Z)*Fz+(p:Z)=0 := Subtype.ext (Subtype.ext f)
  have hη : Fz*ηz+((s:Z)-ηz)*((t:Z)-Fz)=(j:Z) := Subtype.ext (Subtype.ext productTrace)
  exact congrArg (fun z : Z => ((z:T):R)) (commutativeClear p t s j Fz ηz hF hη)

abbrev End {p m : ℕ} [Fact p.Prime] (c : Curves p m) := AddMonoid.End (Points c)

def baseFrobEnd {p m : ℕ} [Fact p.Prime] (c : Curves p m) : End c :=
  baseFrobenius c

structure FrobeniusDual {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) where
  dual : End Q.base
  trace : baseFrobEnd Q.base+dual=(EllipticTraceExceptions.trace p m:End Q.base)
  norm : baseFrobEnd Q.base*dual=(p:End Q.base)

/-- The actual map eta = dual(psi_a) g psi_b and its dual. The two
traces are integral traces of eta and Frobenius times eta. -/
structure DualNumerator {p m : ℕ} [Fact p.Prime] (Q : Quotients p m)
    (F : FrobeniusDual Q) (a b : Forms p m)
    (g : Points (Q.realised b) →+ Points (Q.realised a)) where
  eta : End Q.base
  dual : End Q.base
  s : ℤ
  j : ℤ
  degree : ℕ
  degreeUnit : ¬p∣degree
  commute : baseFrobEnd Q.base*eta=eta*baseFrobEnd Q.base
  etaTrace : eta+dual=(s:End Q.base)
  productTrace : baseFrobEnd Q.base*eta+dual*F.dual=(j:End Q.base)
  quotient : ∀ P : Points Q.base,Q.quotient a (eta P)=degree • g (Q.quotient b P)

lemma coefficientMatrix {p : ℕ} {t a b : ℤ} {d : ℕ} (d0 : 0<d) :
    (d:ℚ) • scalarMatrix p t ((a:ℚ)/d) ((b:ℚ)/d)=scalarMatrix p t a b := by
  have dn : (d:ℚ)≠0 := Nat.cast_ne_zero.mpr d0.ne'
  ext i j
  fin_cases i <;> fin_cases j
  · change (d:ℚ)*((a:ℚ)/d)=(a:ℚ)
    field_simp
  · change (d:ℚ)*(-(p:ℚ)*((b:ℚ)/d))= -(p:ℚ)*(b:ℚ)
    field_simp
  · change (d:ℚ)*((b:ℚ)/d)=(b:ℚ)
    field_simp
  · change (d:ℚ)*((a:ℚ)/d+(t:ℚ)*((b:ℚ)/d))=(a:ℚ)+(t:ℚ)*(b:ℚ)
    field_simp

def fromDual {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (F : FrobeniusDual Q)
    (neg : discriminant p m<0) (ord : ¬(p:ℤ)∣trace p m) {a b : Forms p m}
    {g : Points (Q.realised b) →+ Points (Q.realised a)}
    (D : DualNumerator Q F a b g) : ClearedMap Q a b g := by
  let t := trace p m
  let Δ := discriminant p m
  let e := (-Δ).toNat
  have ep : (e:ℤ)= -Δ := Int.toNat_of_nonneg (by omega)
  have e0 : 0<e := by omega
  have eu : ¬p∣e := by
    intro h
    have hc := Int.natCast_dvd_natCast.mpr h
    rw [ep, dvd_neg] at hc
    exact discriminantUnit p ord hc
  have d0 : 0<D.degree := by
    have ne : D.degree≠0 := fun h=>D.degreeUnit (h ▸ dvd_zero _)
    omega
  let d := e*D.degree
  have dp : 0<d := Nat.mul_pos e0 d0
  have pp : p.Prime := Fact.out
  have du : ¬p∣d := fun h=>(pp.dvd_mul.mp h).elim eu D.degreeUnit
  let x := - first (p:ℤ) t D.s D.j
  let y := - second t D.s D.j
  have xi : integral p ((x:ℚ)/d) := fraction (a:=x) (b:=(d:ℤ))
    (fun h=>du (Int.natCast_dvd_natCast.mp h))
  have yi : integral p ((y:ℚ)/d) := fraction (a:=y) (b:=(d:ℤ))
    (fun h=>du (Int.natCast_dvd_natCast.mp h))
  let S : QuasiScalar p t :=
    ⟨(x:ℚ)/d,(y:ℚ)/d,
      EllipticPrimeLocalBasis.add pp
        (EllipticPrimeLocalBasis.mul pp (int p pp 2) xi)
        (EllipticPrimeLocalBasis.mul pp (int p pp t) yi),
      EllipticPrimeLocalBasis.add pp
        (EllipticPrimeLocalBasis.add pp
          (by rw [pow_two]; exact EllipticPrimeLocalBasis.mul pp xi xi)
          (EllipticPrimeLocalBasis.mul pp (EllipticPrimeLocalBasis.mul pp (int p pp t) xi) yi))
        (EllipticPrimeLocalBasis.mul pp (int p pp (p:ℤ))
          (by rw [pow_two]; exact EllipticPrimeLocalBasis.mul pp yi yi))⟩
  refine ⟨S,d,dp,x,y,coefficientMatrix dp,?_⟩
  intro P
  have L := clear (p:ℤ) t D.s D.j (baseFrobEnd Q.base) F.dual D.eta D.dual
    D.commute F.trace (by simpa only [Int.cast_natCast] using F.norm) D.etaTrace D.productTrace
  have exactL : (Δ:End Q.base)*D.eta=(first (p:ℤ) t D.s D.j:End Q.base)+
      (second t D.s D.j:End Q.base)*baseFrobEnd Q.base := L
  have hpoint : Δ • D.eta P =
      first (p:ℤ) t D.s D.j • P + second t D.s D.j • baseFrobEnd Q.base P := by
    have evaluated := congrArg (fun W : End Q.base => W P) exactL
    change (Δ:End Q.base) (D.eta P) =
      (first (p:ℤ) t D.s D.j:End Q.base) P +
        (second t D.s D.j:End Q.base) (baseFrobEnd Q.base P) at evaluated
    simpa only [AddMonoid.End.intCast_apply] using evaluated
  have eq : e • D.eta P = x • P+y • baseFrobEnd Q.base P := by
    calc
      e • D.eta P = - (Δ • D.eta P) := by rw [←natCast_zsmul,ep,neg_zsmul]
      _ = _ := by rw [hpoint]; simp only [x,y,neg_zsmul,neg_add]
  change Q.quotient a (x • P+y • baseFrobEnd Q.base P)=d • g (Q.quotient b P)
  rw [←eq,map_nsmul,D.quotient,←mul_nsmul']

end EllipticOrdinaryDualClearing
set_option linter.hashCommand false in
#print axioms EllipticOrdinaryDualClearing.fromDual
