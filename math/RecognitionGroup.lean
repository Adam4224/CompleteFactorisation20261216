module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The two scalar fibres and the loss of generic representatives
in a finite abelian group of order exactly twice an odd number. -/
noncomputable section
namespace RecognitionGroup
open Finset
open scoped Classical
variable {G : Type*} [CommGroup G] [Fintype G]

theorem involution {m : ℕ} (card : Fintype.card G=2*m) (mo : Odd m) :
    ∃c : G,c≠1 ∧ c^2=1 ∧ ∀x : G,x^2=1 → x=1 ∨ x=c := by
  let H : Subgroup G := (powMonoidHom 2:G →* G).ker
  have pgrp : IsPGroup 2 H := by
    intro x
    refine ⟨1,Subtype.ext ?_⟩
    change (x:G)^(2^1)=1
    rw [pow_one];exact x.property
  obtain ⟨n,cn⟩ := IsPGroup.iff_card.mp pgrp
  have dv := H.card_subgroup_dvd_card
  rw [cn,Nat.card_eq_fintype_card,card] at dv
  have nsmall : n≤1 := by
    by_contra bad
    have dd := (pow_dvd_pow (2:ℕ) (show 2≤n by omega)).trans dv
    obtain ⟨a,ha⟩ := dd
    obtain ⟨b,hb⟩ := mo
    norm_num at ha;omega
  obtain ⟨c,oc⟩ := exists_prime_orderOf_dvd_card (G:=G) 2 (card ▸ dvd_mul_right 2 m)
  have cnz : c≠1 := fun e => by simp [e] at oc
  have cp : c^2=1 := oc ▸ pow_orderOf_eq_one c
  let ch : H := ⟨c,cp⟩
  have hh : ch≠1 := fun h => cnz (congrArg Subtype.val h)
  have two : Fintype.card H=2 := by
    have non : 1<Fintype.card H := lt_of_not_ge (fun h => hh ((Fintype.card_le_one_iff.mp h) ch 1))
    interval_cases n <;> simp_all
  have two' : Nat.card H=2 := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨z,_,unique⟩ := (Nat.card_eq_two_iff' (1:H)).mp two'
  refine ⟨c,cnz,cp,fun x hx => ?_⟩
  by_cases same : x=1
  · exact Or.inl same
  · let xx : H := ⟨x,hx⟩
    have xs : xx≠1 := fun h => same (congrArg Subtype.val h)
    exact Or.inr (congrArg Subtype.val ((unique xx xs).trans (unique ch hh).symm))

theorem full {m K : ℕ} (card : Fintype.card G=2*m) (mo : Odd m) (ko : Odd K) (divides : m∣K) :
    ∃c : G,c≠1 ∧ c^2=1 ∧
      (∀x : G,x^K=1 ∨ x^K=c) ∧
      (univ.filter (fun x : G => x^K=1)).card=m ∧ (univ.filter (fun x : G => x^K=c)).card=m := by
  obtain ⟨c,cnz,c2,hall⟩ := involution card mo
  have cK : c^K=c := by
    obtain ⟨j,e⟩ := ko
    rw [e,pow_add,pow_mul,c2,one_pow,pow_one,one_mul]
  have img (x : G) : x^K=1 ∨ x^K=c := by
    apply hall
    obtain ⟨z,hz⟩ := divides
    have all := pow_card_eq_one (x:=x)
    rw [card] at all
    rw [←pow_mul,hz,show m*z*2=(2*m)*z by ring,pow_mul,all,one_pow]
  let A := univ.filter (fun x : G => x^K=1)
  let B := univ.filter (fun x : G => x^K=c)
  have map (x : G) (hx : x∈A) : x*c∈B := by
    obtain ⟨_,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [mul_pow,h,cK,one_mul]⟩
  have inv (x : G) (hx : x∈B) : x*c∈A := by
    obtain ⟨_,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [mul_pow,h,cK,←sq,c2]⟩
  have same := card_bij' (fun x _ => x*c) (fun x _ => x*c) map inv
    (fun x _ => by change (x*c)*c=x;rw [mul_assoc,←sq,c2,mul_one]) (fun x _ => by change (x*c)*c=x;rw [mul_assoc,←sq,c2,mul_one])
  have complement : (univ.filter (fun x : G => ¬x^K=1))=B := by
    ext x
    simp only [B,mem_filter,mem_univ,true_and]
    constructor
    · intro h;exact (img x).resolve_left h
    · intro h h₁;exact cnz (h.symm.trans h₁)
  have sum := card_filter_add_card_filter_not (fun x : G => x^K=1) (s:=univ)
  rw [complement,card_univ,card] at sum
  change A.card+B.card=2*m at sum
  change A.card=B.card at same
  refine ⟨c,cnz,c2,img,?_,?_⟩
  · change A.card=m;omega
  · change B.card=m;omega

theorem retained {m K : ℕ} (card : Fintype.card G=2*m) (mo : Odd m) (ko : Odd K) (divides : m∣K)
    (E : Finset G) (small : 6*E.card≤Fintype.card G) :
    ∃c : G,c≠1 ∧ c^2=1 ∧ ∀v∈({1,c}:Finset G),
      Fintype.card G≤3*((univ \ E).filter (fun x : G => x^K=v)).card := by
  obtain ⟨c,cnz,c2,_,one,other⟩ := full card mo ko divides
  refine ⟨c,cnz,c2,fun v hv => ?_⟩
  have mass : (univ.filter (fun x : G => x^K=v)).card=m := by
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact one
    · exact other
  let A := univ.filter (fun x : G => x^K=v)
  have fit : (A \ E)=(univ \ E).filter (fun x : G => x^K=v) := by ext x;simp [A,and_comm]
  have ne := card_le_card (show A ∩ E ⊆ E from inter_subset_right)
  have sum := card_sdiff_add_card_inter A E
  rw [fit] at sum
  change A.card=m at mass
  rw [card] at small ⊢
  omega

theorem afterDeletion {m K : ℕ} (card : Fintype.card G=2*m) (mo : Odd m) (ko : Odd K) (divides : m∣K)
    (E : Finset G) (small : 6*E.card≤Fintype.card G) :
    ∃c : G,c≠1 ∧ c^2=1 ∧ ∀v∈({1,c}:Finset G),
      (univ \ E).card≤3*((univ \ E).filter (fun x : G => x^K=v)).card := by
  obtain ⟨c,hc,h₂,hw⟩ := retained card mo ko divides E small
  refine ⟨c,hc,h₂,fun v hv => ?_⟩
  exact (card_le_univ _).trans (hw v hv)

end RecognitionGroup
#print axioms RecognitionGroup.full
#print axioms RecognitionGroup.afterDeletion
