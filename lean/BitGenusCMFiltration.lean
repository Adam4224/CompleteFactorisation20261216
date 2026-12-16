module

public import BitGenusCMPairedForms

@[expose] public section

/-! Counting independent forms on a locus and modulo successive powers of a local equation. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace Filtered
variable {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}

variable {U S : Set D.Carrier} {a b d e k m n t : ℕ} {J : Type} [Fintype J]
  {A B C F L : (I → K) → K}


def Count (D : Model W) (S : Set D.Carrier) (n m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : J → (I → K) → K), Fintype.card J = m ∧
    (∀ j, Form n (P j)) ∧
      ∀ c : J → K, (∀ x ∈ S, ∑ j, c j * P j (D.vec x) = 0) → ∀ j, c j = 0

def Packet (D : Model W) (U : Set D.Carrier) (A B : (I → K) → K) (a e k n m : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (P : J → (I → K) → K), Fintype.card J = m ∧
    (∀ j, Form n (P j)) ∧
    ∀ (c : J → K) {t Q}, Form t Q → t+e*k = a+n →
      (∀ x ∈ U, A (D.vec x) * (∑ j, c j * P j (D.vec x)) = B (D.vec x)^k * Q (D.vec x)) →
      ∀ j, c j = 0

def Dense (D : Model W) (U S : Set D.Carrier) :=
  ∀ {n} {P : (I → K) → K}, Form n P → (∀ x ∈ U, P (D.vec x) = 0) → ∀ x ∈ S, P (D.vec x) = 0

theorem Dense.eq (h : Dense D U S) (p : Form n A) (u : Form n B)
    (e : ∀ x ∈ U, A (D.vec x) = B (D.vec x)) : ∀ x ∈ S, A (D.vec x) = B (D.vec x) := by
  have r := p.add (u.scalar (-1))
  simpa [← sub_eq_add_neg,sub_eq_zero] using h r (fun x hx => by simp [e x hx])

theorem empty (D : Model W) (U : Set D.Carrier) (n : ℕ) : Count D U n 0 :=
  ⟨Empty,inferInstance,fun _ _ => 0,by simp,fun _ => .zero _,fun _ _ i => nomatch i⟩

theorem Count.lattice (h : Count D U n m) : Model.Rank W n m := by
  obtain ⟨J,inst,P,w,p,l⟩ := h
  refine ⟨J,inst,fun i x => P i (W x),w,fun i => ⟨_,p i,fun _ => rfl⟩,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply l c
  have t := Form.sum Finset.univ (fun i => (p i).scalar (c i))
  exact fun x _ => Model.Form_on_cone t (fun y => by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc y) x

theorem samples {Y : J → D.Carrier} (inj : Function.Injective Y) (h : ∀ i, Y i ∈ S) :
    Count D S (Fintype.card J) (Fintype.card J) := by
  obtain ⟨P,p,u,v⟩ := Model.separators inj
  refine ⟨J,inferInstance,P,rfl,p,fun c g j => ?_⟩
  have e := g _ (h j)
  rw [Finset.sum_eq_single j (fun i _ ne => by rw [v i j ne,mul_zero])
    (by simp),u,mul_one] at e
  exact e
end Filtered

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Filtered.Count.lattice
