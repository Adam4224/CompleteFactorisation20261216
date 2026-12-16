module

public import CoefficientFibres
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Astra 6.2. Fibres of the eight independent residue draws used in
the genus-two splitting trial, including arbitrary quintic leading coefficient. -/
noncomputable section
namespace CurveTuples
open Polynomial Finset CoefficientFibres
open scoped Polynomial Classical
variable {F : Type*} [Field F]

abbrev Pair (F : Type*) := (Fin 2 → F) × (Fin 2 → F)
abbrev Draw (F : Type*) := Pair F × (Fin 4 → F)

def quad (a : Fin 2 → F) : F[X] := X^2 + pack a
def curve (z : Draw F) : F[X] := quad z.1.1 * pack z.2 + (pack z.1.2)^2
def eligible (f : F[X]) (x : Pair F) : Prop := quad x.1 ∣ f - (pack x.2)^2

theorem degQuad (a : Fin 2 → F) : (quad a).natDegree=2 := by
  have h : (pack a).degree < (X^2 : F[X]).degree := by simpa using packDegree a
  simp [quad,natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt h)]

theorem quadNonzero (a : Fin 2 → F) : quad a ≠ 0 := fun h => by
  have d := degQuad a
  simp [h] at d

theorem encode (f : F[X]) (hf : f.natDegree≤5) (x : Pair F) (hx : eligible f x) :
    ∃! c : Fin 4 → F,curve (x,c)=f := by
  obtain ⟨h,e⟩ := hx
  have vd : (pack x.2).natDegree≤1 := by
    by_cases z : pack x.2=0
    · simp [z]
    · have := (natDegree_lt_iff_degree_lt z).mpr (packDegree x.2)
      omega
  have nd : (f-(pack x.2)^2).natDegree≤5 :=
    (natDegree_sub_le _ _).trans (max_le hf (by rw [natDegree_pow];omega))
  have hd : h.degree < (4:ℕ) := by
    by_cases hz : h=0
    · rw [hz,degree_zero];exact WithBot.bot_lt_coe _
    · rw [e,natDegree_mul (quadNonzero _) hz,degQuad] at nd
      exact (natDegree_lt_iff_degree_lt hz).mp (by omega)
  let c : Fin 4 → F := fun j => h.coeff j
  have pc : pack c=h := packPolynomial _ _ hd
  refine ⟨c,?_,?_⟩
  · change quad x.1*pack c+(pack x.2)^2=f
    rw [pc,←e,sub_add_cancel]
  · intro d ed
    change quad x.1*pack d+(pack x.2)^2=f at ed
    have mul : quad x.1*pack d=quad x.1*h := (eq_sub_of_add_eq ed).trans e
    have pd : pack d=h := mul_left_cancel₀ (quadNonzero _) mul
    funext j
    exact (packCoeff d j).symm.trans (congrArg (fun q : F[X] => q.coeff j) pd)

theorem decode (z : Draw F) : eligible (curve z) z.1 := by
  refine ⟨pack z.2,?_⟩
  simp [curve]

def fibreEquiv (f : F[X]) (hf : f.natDegree≤5) (allow : Pair F→Prop) :
    {z : Draw F // curve z=f ∧ allow z.1} ≃ {x : Pair F // eligible f x ∧ allow x} where
  toFun z := ⟨z.val.1,(congrArg (fun f₀ => eligible f₀ z.val.1) z.property.1).mp (decode z.val),z.property.2⟩
  invFun x := ⟨(x.val,Classical.choose (encode f hf x.val x.property.1)),
      (Classical.choose_spec (encode f hf x.val x.property.1)).1,x.property.2⟩
  left_inv := by
    rintro ⟨⟨x,c⟩,hz,ha⟩
    apply Subtype.ext
    have hx : eligible f x := (congrArg (fun q => eligible q x) hz).mp (decode (x,c))
    change (x,Classical.choose (encode f hf x hx))=(x,c)
    exact congrArg (fun b => (x,b)) ((Classical.choose_spec (encode f hf x hx)).2 c hz).symm
  right_inv := fun _ => rfl

theorem fibre [Fintype F] (f : F[X]) (hf : f.natDegree≤5) (allow : Pair F→Prop) :
    (univ.filter (fun z : Draw F => curve z=f ∧ allow z.1)).card =
      (univ.filter (fun x : Pair F => eligible f x ∧ allow x)).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (fibreEquiv f hf allow)

theorem population (p : ℕ) [NeZero p] : Fintype.card (Draw (ZMod p))=p^8 := by
  simp [Draw,Pair,Fintype.card_prod,Fintype.card_fun,ZMod.card];ring

end CurveTuples
#print axioms CurveTuples.encode
#print axioms CurveTuples.fibre
#print axioms CurveTuples.population
