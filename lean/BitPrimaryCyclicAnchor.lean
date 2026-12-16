module

public import BitPrimaryBasisLevels

@[expose] public section

/-! Astra 6.2. A nonscalar action on one actual rank-two primary
torsion level has a point whose ordered pair with its image has
nonzero determinant. This determinant rules out every primitive
relation with integer coefficients. -/
noncomputable section
namespace BitPrimaryCyclicAnchor
open BitPrimaryTorsionTower
set_option maxHeartbeats 12000000
set_option maxRecDepth 17500

variable {G : Type*} [AddCommGroup G] {ℓ : ℕ} [Fact ℓ.Prime]

def torsionEnd (F : G→+G) (n : ℕ) : torsion G n→+torsion G n where
  toFun P := ⟨F P.val,by change n • F P.val=0; rw [←map_nsmul,show n • P.val=0 from P.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero F)
  map_add' P Q := Subtype.ext (map_add F P.val Q.val)

variable (count : ∀ k : ℕ,Nat.card (torsion G (ℓ^k))=ℓ^(2*k)) (F : G→+G) (k : ℕ)
local notation "N" => ℓ^(k+1)
local notation "R" => ZMod N
local notation "V" => Fin 2→R

private def onChart : V→+V :=
  (BitPrimaryBasisLevels.equivalent count k).symm.toAddMonoidHom.comp
    ((torsionEnd F N).comp (BitPrimaryBasisLevels.equivalent count k).toAddMonoidHom)

private def std (i : Fin 2) : V := fun j=>if j=i then 1 else 0

private def det (v w : V) : R := v 0*w 1-v 1*w 0

private theorem nonzero_det (nonscalar : ∀ c : R,∃ v : V,onChart count F k v≠c • v) :
    ∃ v : V,det k v (onChart count F k v)≠0 := by
  by_contra! all
  let s := onChart count F k
  let a := (s (std k 0)) 0
  let c := (s (std k 0)) 1
  let b := (s (std k 1)) 0
  let d := (s (std k 1)) 1
  have hc : c=0 := by
    simpa [s,c,det,std] using all (std k 0)
  have hb : b=0 := by
    simpa [s,b,det,std] using all (std k 1)
  have hd : d=a := by
    have e := all (std k 0+std k 1)
    change det k (std k 0+std k 1) (s (std k 0+std k 1))=0 at e
    rw [map_add] at e
    have form : det k (std k 0+std k 1) (s (std k 0)+s (std k 1))=c+d-(a+b) := by
      simp [det,std,a,b,c,d]
    rw [form,hb,hc,zero_add,add_zero,sub_eq_zero] at e
    exact e
  obtain ⟨v,ne⟩ := nonscalar a
  apply ne
  have expand : v=v 0 • std k 0+v 1 • std k 1 := by
    funext i
    fin_cases i <;> simp [std]
  have left : s (std k 0)=a • std k 0 := by
    funext i
    fin_cases i
    · simp [std,a]
    · simpa [std,c] using hc
  have right : s (std k 1)=a • std k 1 := by
    funext i
    fin_cases i
    · simpa [std,b] using hb
    · simpa [std,d] using hd
  change s v=a • v
  conv_lhs => rw [expand]
  rw [map_add,ZMod.map_smul s,ZMod.map_smul s,left,right]
  conv_rhs => rw [expand,smul_add]
  exact congrArg₂ (·+·) (smul_comm (v 0) a _) (smul_comm (v 1) a _)

private theorem int_unit (z : ℤ) (cop : ¬(ℓ:ℤ)∣z) : IsUnit (z:R) := by
  have ne : ¬ℓ∣z.natAbs := by
    intro d
    apply cop
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr d)
  have coprime : ℓ.Coprime z.natAbs :=
    (Nat.coprime_or_dvd_of_prime (Fact.out : ℓ.Prime) z.natAbs).resolve_right ne
  have unit : IsUnit ((z.natAbs:ℕ):R) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((coprime.pow_left (k+1)).symm)
  cases Int.natAbs_eq z with
  | inl h =>
    have e : (z:R)=((z.natAbs:ℕ):R) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ=>(z:R)) h
    exact e.symm ▸ unit
  | inr h =>
    have e : (z:R)= -((z.natAbs:ℕ):R) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ=>(z:R)) h
    exact e.symm ▸ unit.neg

private theorem coord_relation {v w : V} {m n : ℤ} (nonzero : det k v w≠0)
    (sum : m • v+n • w=0) : (ℓ:ℤ)∣m ∧ (ℓ:ℤ)∣n := by
  have h₀ := congrArg (fun r : V=>r 0) sum
  have h₁ := congrArg (fun r : V=>r 1) sum
  change m • v 0+n • w 0=0 at h₀
  change m • v 1+n • w 1=0 at h₁
  rw [zsmul_eq_mul,zsmul_eq_mul] at h₀ h₁
  have m0 : (m:R)*det k v w=0 := by
    unfold det
    linear_combination w 1*h₀-w 0*h₁
  have n0 : (n:R)*det k v w=0 := by
    unfold det
    linear_combination v 0*h₁-v 1*h₀
  constructor
  · by_contra prime
    exact nonzero ((int_unit k m prime).mul_left_cancel (m0.trans (mul_zero _).symm))
  · by_contra prime
    exact nonzero ((int_unit k n prime).mul_left_cancel (n0.trans (mul_zero _).symm))

theorem anchor
    (nonscalar : ∀ c : R,∃ P : torsion G N,torsionEnd F N P≠
      BitPrimaryBasisLevels.equivalent count k (c • (BitPrimaryBasisLevels.equivalent count k).symm P)) :
    ∃ P : G, N • P=0 ∧
      ∀ m n : ℤ,m • P+n • F P=0→(ℓ:ℤ)∣m ∧ (ℓ:ℤ)∣n := by
  let E := BitPrimaryBasisLevels.equivalent count k
  obtain ⟨v,hv⟩ := nonzero_det count F k (by
    intro c
    obtain ⟨P,e⟩ := nonscalar c
    refine ⟨E.symm P,fun h=>e ?_⟩
    have H := congrArg E h
    change E (E.symm (torsionEnd F N (E (E.symm P))))=E (c • E.symm P) at H
    simpa only [E.apply_symm_apply] using H)
  refine ⟨(E v).val,(E v).property,fun m n equal=>?_⟩
  have h : m • E v+n • torsionEnd F N (E v)=0 := Subtype.ext equal
  have h' := congrArg E.symm h
  simp only [map_add,map_zsmul,map_zero,E.symm_apply_apply] at h'
  exact coord_relation k hv h'

end BitPrimaryCyclicAnchor

set_option linter.hashCommand false in
#print axioms BitPrimaryCyclicAnchor.anchor
