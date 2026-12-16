module

public import BitPrimaryTorsionTower

@[expose] public section

/-! Astra 6.2. Lifting a basis of the first primary torsion level
along the exact adjacent maps gives a basis at every finite level. -/
noncomputable section
namespace BitPrimaryBasisLevels
open BitPrimaryTorsionTower

variable {G : Type*} [AddCommGroup G] {ℓ : ℕ} [Fact ℓ.Prime]
variable (count : ∀ k : ℕ,Nat.card (torsion G (ℓ^k))=ℓ^(2*k))

abbrev Level (k : ℕ) := torsion G (ℓ^(k+1))

def standard (i : Fin 2) : Fin 2→ZMod ℓ := fun j=>if j=i then 1 else 0

def firstPoint (i : Fin 2) : Level (G:=G) (ℓ:=ℓ) 0 :=
  ⟨(firstBasis count (standard i)).val,by
    change ℓ^(0+1) • (firstBasis count (standard i)).val=0
    rw [show 0+1=1 from rfl,pow_one]
    exact (firstBasis count (standard i)).property⟩

def point (k : ℕ) (i : Fin 2) : Level (G:=G) (ℓ:=ℓ) k :=
  lift count (firstPoint count i) k

theorem coherent (k : ℕ) (i : Fin 2) :
    ℓ • (point count (k+1) i).val=(point count k i).val :=
  lift_step count (firstPoint count i) k

theorem toFirst (k : ℕ) (i : Fin 2) : ℓ^k • (point count k i).val=(point count 0 i).val := by
  induction k with
  | zero => rw [pow_zero,one_nsmul]
  | succ k ih => rw [pow_succ,mul_nsmul',coherent count,ih]

private theorem first_spans {P : G} (kill : ℓ • P=0) :
    ∃ m n : ℕ, m • (point count 0 0).val+n • (point count 0 1).val=P := by
  letI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let B := firstBasis count
  let v := B.symm ⟨P,kill⟩
  have e : (v 0).val • standard 0+(v 1).val • standard 1=v := by
    funext j
    fin_cases j
    · change (v 0).val • (1:ZMod ℓ)+(v 1).val • (0:ZMod ℓ)=v 0
      rw [nsmul_zero,add_zero,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    · change (v 0).val • (0:ZMod ℓ)+(v 1).val • (1:ZMod ℓ)=v 1
      rw [nsmul_zero,zero_add,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  refine ⟨(v 0).val,(v 1).val,?_⟩
  have z : (B ((v 0).val • standard 0+(v 1).val • standard 1)).val=(B v).val :=
    congrArg (fun w=> (B w).val) e
  have vRead : (B v).val=P := by dsimp only [v]; rw [B.apply_symm_apply]
  rw [map_add,map_nsmul,map_nsmul,vRead] at z
  exact z

theorem spans (k : ℕ) {P : G} (kill : ℓ^(k+1) • P=0) :
    ∃ m n : ℕ, m • (point count k 0).val+n • (point count k 1).val=P := by
  induction k generalizing P with
  | zero =>
    rw [show 0+1=1 from rfl,pow_one] at kill
    exact first_spans count kill
  | succ k ih =>
    have killLower : ℓ^(k+1) • (ℓ • P)=0 := by
      rw [←mul_nsmul',←pow_succ]
      exact kill
    obtain ⟨m,n,hmn⟩ := ih killLower
    let mixed := m • (point count (k+1) 0).val+n • (point count (k+1) 1).val
    have v : ℓ • mixed=ℓ • P := by
      dsimp only [mixed]
      have commute (c : ℕ) (i : Fin 2) :
          ℓ • (c • (point count (k+1) i).val)=c • (point count k i).val := by
        rw [←mul_nsmul',mul_comm ℓ c,mul_nsmul',coherent count]
      rw [nsmul_add,commute,commute]
      exact hmn
    have diff : ℓ • (P-mixed)=0 := by rw [nsmul_sub,v,sub_self]
    obtain ⟨r,s,hrs⟩ := first_spans count diff
    refine ⟨m+r*ℓ^(k+1),n+s*ℓ^(k+1),?_⟩
    have addLeft : (ℓ^(k+1)) • (point count (k+1) 0).val=(point count 0 0).val :=
      toFirst count (k+1) 0
    have addRight : (ℓ^(k+1)) • (point count (k+1) 1).val=(point count 0 1).val :=
      toFirst count (k+1) 1
    rw [add_nsmul,add_nsmul,mul_nsmul',mul_nsmul',addLeft,addRight]
    calc
      _ = mixed+(r • (point count 0 0).val+s • (point count 0 1).val) := by dsimp only [mixed]; abel
      _ = P := by rw [hrs]; abel

def levelModule (k : ℕ) : Module (ZMod (ℓ^(k+1))) (Level (G:=G) (ℓ:=ℓ) k) :=
  AddCommGroup.zmodModule (fun P=>Subtype.ext P.property)

def evaluate (k : ℕ) : (Fin 2→ZMod (ℓ^(k+1)))→+Level (G:=G) (ℓ:=ℓ) k := by
  letI := levelModule (G:=G) (ℓ:=ℓ) k
  exact
    { toFun := fun c=>c 0 • point count k 0+c 1 • point count k 1
      map_zero' := by simp only [Pi.zero_apply,zero_smul,add_zero]
      map_add' := fun x y=>by simp only [Pi.add_apply,add_smul]; abel }

theorem evaluate_nat (k m n : ℕ) (v : Fin 2→ZMod (ℓ^(k+1))) (x : v 0=m) (y : v 1=n) :
    (evaluate count k v).val=m • (point count k 0).val+n • (point count k 1).val := by
  letI := levelModule (G:=G) (ℓ:=ℓ) k
  change ((v 0 • point count k 0+v 1 • point count k 1 : Level (G:=G) (ℓ:=ℓ) k)).val=_
  simp only [x, y, Nat.cast_smul_eq_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_nsmul]

theorem bijective (k : ℕ) : Function.Bijective (evaluate count k) := by
  have onto : Function.Surjective (evaluate count k) := by
    intro P
    obtain ⟨m,n,e⟩ := spans count k P.property
    let v : Fin 2→ZMod (ℓ^(k+1)) := fun i=>if i=0 then m else n
    exact ⟨v,Subtype.ext ((evaluate_nat count k m n v (by simp [v]) (by simp [v])).trans e)⟩
  letI : NeZero (ℓ^(k+1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  letI : Finite (Level (G:=G) (ℓ:=ℓ) k) :=
    Nat.finite_of_card_ne_zero (by change Nat.card (torsion G (ℓ^(k+1)))≠0; rw [count]; exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  letI : Fintype (Level (G:=G) (ℓ:=ℓ) k) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨onto,?_⟩
  have card := count (k+1)
  rw [Nat.card_eq_fintype_card] at card
  rw [card,Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul,Nat.mul_comm]

def equivalent (k : ℕ) : (Fin 2→ZMod (ℓ^(k+1)))≃+Level (G:=G) (ℓ:=ℓ) k :=
  AddEquiv.ofBijective (evaluate count k) (bijective count k)

end BitPrimaryBasisLevels

set_option linter.hashCommand false in
#print axioms BitPrimaryBasisLevels.equivalent
