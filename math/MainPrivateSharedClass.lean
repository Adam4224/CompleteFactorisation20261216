module

public import MainFivePrivateClasses

@[expose] public section

noncomputable section
namespace MainPrivateSharedClass
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1650000
variable {G : Type*} [CommGroup G] [Fintype G]

def hits (S : Finset G) (I : G) := univ.filter (fun T : G => I*T^2 ∈ S)
def sufficient (S : Finset G) := univ.filter (fun I : G => S.card≤(hits S I).card)
def torsion (G : Type*) [CommGroup G] [Fintype G] := univ.filter (fun T : G => T^2=1)

private theorem indicator (p : G→Prop) [DecidablePred p] : (univ.filter p).card=∑ x : G,if p x then 1 else 0 := by
  classical
  exact_mod_cast (Finset.sum_boole (s:=(univ:Finset G)) p).symm

theorem sumHits (S : Finset G) : (∑ I : G,(hits S I).card)=Fintype.card G*S.card := by
  have entry (I : G) : (hits S I).card=∑ T : G,if I*T^2∈S then 1 else 0 := indicator (fun T : G => I*T^2∈S)
  simp_rw [entry]
  rw [sum_comm]
  have cols (T : G) : (∑ I : G,if I*T^2∈S then 1 else 0)=S.card := by
    calc
      _ = ∑ x : G,if x∈S then 1 else 0 := sum_equiv (Equiv.mulRight (T^2))
        (fun _ => iff_of_true (mem_univ _) (mem_univ _)) (fun _ _ => rfl)
      _ = (univ.filter (fun x : G => x∈S)).card := (indicator (fun x : G => x∈S)).symm
      _ = _ := by simp
  simp only [cols,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]

private theorem orbit (S : Finset G) (I r : G) : (hits S (I*r^2)).card = (hits S I).card := by
  calc
    _ = ∑ x : G,if (I*r^2)*x^2∈S then 1 else 0 := indicator (fun x : G => (I*r^2)*x^2∈S)
    _ = ∑ x : G,if I*x^2∈S then 1 else 0 := sum_equiv (Equiv.mulLeft r)
      (fun _ => iff_of_true (mem_univ _) (mem_univ _)) (fun x _ => by
        change (if I*r^2*x^2∈S then (1:ℕ) else 0) = (if I*(r*x)^2∈S then 1 else 0)
        rw [mul_pow,mul_assoc])
    _ = _ := (indicator (fun x : G => I*x^2∈S)).symm

theorem shared (S : Finset G) : Fintype.card G≤(sufficient S).card*(torsion G).card := by
  have good : ∃ I : G, S.card≤(hits S I).card := by
    by_contra! h
    have strict := sum_lt_sum_of_nonempty (s:=(univ:Finset G)) univ_nonempty (fun I _ => h I)
    rw [sumHits,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at strict
    exact lt_irrefl _ strict
  obtain ⟨I,hI⟩ := good
  let C := univ.image (fun t : G => I*t^2)
  let name (x : G) : ↥C := ⟨I*x^2,mem_image_of_mem _ (mem_univ _)⟩
  have reach (c : ↥C) : ∃ t : G,I*t^2=c.val := by
    obtain ⟨t,_,e⟩ := mem_image.mp c.property
    exact ⟨t,e⟩
  let rep (c : ↥C) := (reach c).choose
  have eq (c : ↥C) : I*(rep c)^2=c.val := (reach c).choose_spec
  have root (x : G) : (x/(rep (name x)))^2=1 := by
    rw [div_pow,div_eq_one]
    exact (mul_left_cancel (eq (name x))).symm
  let map (x : G) : ↥C × ↥(torsion G) := ⟨name x,⟨x/(rep (name x)),mem_filter.mpr ⟨mem_univ _,root x⟩⟩⟩
  have injective : Function.Injective map := by
    intro x y e
    have lhs : name x=name y := congrArg Prod.fst e
    have rhs : x/(rep (name x))=y/(rep (name y)) := congrArg (fun v : ↥C × ↥(torsion G) => v.2.val) e
    rw [lhs] at rhs
    rw [div_eq_mul_inv, div_eq_mul_inv] at rhs
    exact mul_right_cancel rhs
  have bound:=Fintype.card_le_of_injective map injective
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at bound
  have contain : C ⊆ sufficient S := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [orbit] using hI⟩
  exact bound.trans (Nat.mul_le_mul_right _ (card_le_card contain))

end MainPrivateSharedClass
#print axioms MainPrivateSharedClass.shared
