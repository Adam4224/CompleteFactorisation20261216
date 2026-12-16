module

public import BitPrimaryRationalAnchor
public import BitPrimaryRationalDenominator

@[expose] public section

/-! Astra 6.2. A single cyclic finite-level anchor gives the actual
rational-coordinate companion lift. The integral kernel bound follows
by clearing the two denominators at that one level. -/
noncomputable section
namespace BitPrimaryCompanionLift
open BitPrimaryRationalAnchor BitPrimaryRationalDenominator
open EllipticPrimeLocalBasis EllipticLocalLatticeGlue
open scoped Matrix
set_option maxHeartbeats 11000000
set_option maxRecDepth 14500

variable {G : Type*} [AddCommGroup G] {ℓ : ℕ} [Fact ℓ.Prime]

def paired (F : G→+G) (q : ℚ→+G) : (Fin 2→ℚ)→+G where
  toFun v := q (v 0)+F (q (v 1))
  map_zero' := by simp only [Pi.zero_apply,map_zero,add_zero]
  map_add' v w := by simp only [Pi.add_apply,map_add]; abel

private theorem row_zero (p t : ℤ) (v : Fin 2→ℚ) :
    (rational (companion p t) *ᵥ v) 0=((-(p:ℤ)):ℚ)*v 1 := by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,rational,companion,EllipticDeligneObjects.entries]

private theorem row_one (p t : ℤ) (v : Fin 2→ℚ) :
    (rational (companion p t) *ᵥ v) 1=v 0+(t:ℚ)*v 1 := by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,rational,companion,EllipticDeligneObjects.entries]

theorem action (F : G→+G) (p t : ℤ) (characteristic : ∀ P : G,F (F P)=t • F P-p • P)
    (q : ℚ→+G) (v : Fin 2→ℚ) :
    paired F q (rational (companion p t) *ᵥ v)=F (paired F q v) := by
  change q ((rational (companion p t) *ᵥ v) 0)+F (q ((rational (companion p t) *ᵥ v) 1))=
    F (q (v 0)+F (q (v 1)))
  have negmul : (-(p:ℚ))*v 1=(-p:ℤ) • v 1 := by rw [zsmul_eq_mul,Int.cast_neg]
  have tmul : (t:ℚ)*v 1=t • v 1 := (zsmul_eq_mul _ _).symm
  rw [row_zero,row_one,negmul,tmul]
  simp only [map_add,map_zsmul,map_neg,characteristic,neg_zsmul]
  abel

private theorem at_fractions (F : G→+G) {M : ℕ} (q : ℚ→+G) (P : G)
    (anchor : q ((M:ℚ)⁻¹)=P) (m n : ℤ) :
    q ((m:ℚ)/(M:ℚ))+F (q ((n:ℚ)/(M:ℚ)))=m • P+n • F P := by
  simp only [div_eq_mul_inv,←zsmul_eq_mul,map_zsmul,anchor]

private theorem denominator_bound (F : G→+G) {h : ℕ} (positive : 0<h)
    (q : ℚ→+G) (P : G) (anchor : q (((ℓ^h:ℕ):ℚ)⁻¹)=P)
    (primitive : ∀ m n : ℤ,m • P+n • F P=0→(ℓ:ℤ)∣m ∧ (ℓ:ℤ)∣n)
    (v : Fin 2→ℚ) (killed : paired F q v=0) :
    ∀ i, exponent ℓ (v i)<h := by
  have bound : ¬ h≤max (exponent ℓ (v 0)) (exponent ℓ (v 1)) := by
    intro fail
    obtain ⟨d,m,n,hm,hn,prim⟩ := primitive_at_level (v 0) (v 1) positive fail
    have e := congrArg (fun X : G=>d • X) killed
    change d • (q (v 0)+F (q (v 1)))=d • (0:G) at e
    have ev : q ((d:ℚ)*v 0)+F (q ((d:ℚ)*v 1))=0 := by
      simpa only [nsmul_add,nsmul_zero,←map_nsmul,nsmul_eq_mul] using e
    rw [hm,hn,at_fractions F q P anchor] at ev
    exact prim (primitive m n ev)
  intro i
  fin_cases i
  · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge bound)
  · exact lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge bound)

/-- The actual local lift, with additive law, companion action, and
both lattice inclusions required by the finite generated kernel. -/
theorem local_lift (F : G→+G) (p t : ℤ)
    (characteristic : ∀ P : G,F (F P)=t • F P-p • P)
    (count : ∀ k : ℕ,Nat.card (BitPrimaryTorsionTower.torsion G (ℓ^k))=ℓ^(2*k))
    {h : ℕ} (pos : 0<h) (P : G) (kill : ℓ^h • P=0)
    (primitive : ∀ m n : ℤ,m • P+n • F P=0→(ℓ:ℤ)∣m ∧ (ℓ:ℤ)∣n) :
    ∃ L : (Fin 2→ℚ)→+G,
      (∀ v,L (rational (companion p t) *ᵥ v)=F (L v)) ∧
      (∀ v,∃ k : ℕ,ℓ^k • L v=0) ∧
      (∀ v,(∀ i, integral ℓ (v i))→L v=0) ∧
      (∀ v d,L v=0→((ℓ^(h-1):ℕ):ℤ)∣d→∀ i,integral ℓ ((d:ℚ)*v i)) := by
  let P' : primary G ℓ := ⟨P,⟨h,kill⟩⟩
  obtain ⟨q,hq,q1⟩ := anchor count (ℓ^h) (pow_pos (Fact.out : ℓ.Prime).pos _) P' (Subtype.ext kill)
  let a := (primary G ℓ).subtype.comp q
  have aAt : a (((ℓ^h:ℕ):ℚ)⁻¹)=P := congrArg Subtype.val hq
  refine ⟨paired F a,action F p t characteristic a,?_,?_,?_⟩
  · intro v
    obtain ⟨k,hk⟩ := primary_property G ℓ (q (v 0))
    obtain ⟨j,hj⟩ := primary_property G ℓ (q (v 1))
    have k0 : ℓ^k • a (v 0)=0 := congrArg Subtype.val hk
    have j0 : ℓ^j • a (v 1)=0 := congrArg Subtype.val hj
    refine ⟨k+j,?_⟩
    change ℓ^(k+j) • (a (v 0)+F (a (v 1)))=0
    have X : ℓ^(k+j) • a (v 0)=0 := by rw [pow_add,mul_nsmul,k0,nsmul_zero]
    have Y : ℓ^(k+j) • a (v 1)=0 := by rw [pow_add,mul_nsmul',j0,nsmul_zero]
    rw [nsmul_add,X,←map_nsmul F,Y,map_zero,zero_add]
  · intro v good
    have x : a (v 0)=0 := congrArg Subtype.val (kills_integral q q1 (good 0))
    have y : a (v 1)=0 := congrArg Subtype.val (kills_integral q q1 (good 1))
    change a (v 0)+F (a (v 1))=0
    rw [x,y,map_zero,zero_add]
  · intro v d h0 hd i
    have vB := denominator_bound F pos a P aAt primitive v h0 i
    apply integral_of_dvd
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow ℓ (by omega : exponent ℓ (v i)≤h-1))) hd

end BitPrimaryCompanionLift

set_option linter.hashCommand false in
#print axioms BitPrimaryCompanionLift.local_lift
