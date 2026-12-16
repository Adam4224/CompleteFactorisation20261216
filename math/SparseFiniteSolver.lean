module

public import SparseBinaryKrylov

@[expose] public section

/-! Astra 6.2. Sum the conditional diagonal, start-vector and scalar-row
error budgets on the original product of all four independent tapes. -/
noncomputable section
namespace SparseFiniteSolver
open Finset SparseBinaryKrylov SparseDiagonalModel
open SparseMarkedKrylov SparseProjectionCoins SparseHankel SparseDiagonalGram
open Module (Basis)
open scoped Classical Matrix BigOperators
set_option maxHeartbeats 1200000

def events {X : Type*} [Fintype X] (p : X → Prop) : Finset X :=
  univ.filter p

theorem events_card {X Y : Type*} [Fintype X] [Fintype Y] (p : X→Y→Prop) :
    (events (fun z : X×Y=>p z.1 z.2)).card = ∑ x : X,(events (p x)).card := by
  simp only [events,Finset.card_filter,Fintype.sum_prod_type]

theorem mem_events {X : Type*} [Fintype X] (p : X→Prop) (x : X) :
    x∈events p ↔ p x := by simp [events]

/-- Local prices hold for every fixed history outside a counted outer bad set. -/
theorem successive {X Y : Type*} [Fintype X] [Fintype Y] (p : X→Y→Prop)
    (bad : Finset X) (q B C : ℕ)
    (outer : bad.card*q≤B*Fintype.card X)
    (inner : ∀ x∉bad,(events (p x)).card*q≤C*Fintype.card Y) :
    (events (fun z : X×Y=>p z.1 z.2)).card*q≤(B+C)*Fintype.card (X×Y) := by
  have price (x : X) : (events (p x)).card*q ≤
      (if x∈bad then Fintype.card Y*q else 0)+C*Fintype.card Y := by
    by_cases h : x∈bad
    · rw [if_pos h]
      exact (Nat.mul_le_mul_right q (card_filter_le _ _)).trans (Nat.le_add_right _ _)
    · rw [if_neg h,zero_add]
      exact inner x h
  calc
    _ = ∑ x : X,(events (p x)).card*q := by rw [events_card,sum_mul]
    _ ≤ ∑ x : X,((if x∈bad then Fintype.card Y*q else 0)+C*Fintype.card Y) :=
      sum_le_sum (fun x _=>price x)
    _ = (bad.card*q)*Fintype.card Y+(C*Fintype.card X)*Fintype.card Y := by
      rw [sum_add_distrib,←sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul]
      change bad.card*(Fintype.card Y*q)+Fintype.card X*(C*Fintype.card Y)=_
      ac_rfl
    _ ≤ _ := by
      rw [Fintype.card_prod,add_mul,←Nat.mul_assoc B,←Nat.mul_assoc C]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ outer) le_rfl

universe u
variable {F : Type u} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {R C : Type u} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

abbrev Seeds (R C F : Type*) := Diagonals R C F × ((R→F)×(R→F))

def execute (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F) (i : R) (t : Seeds R C F) :
    Option (R→ZMod 2) :=
  trial A b i t.1.1 t.1.2 t.2.1 t.2.2

def failure (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F) (i : R) :
    Finset (Seeds R C F) :=
  events (fun t=>execute A b i t=none)

theorem price (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F) (i : R)
    (feasible : RetainedPivotMarkCore.Feasible A i) :
    (failure A b i).card*Fintype.card F ≤
      (3*Fintype.card R+1)*Fintype.card (Seeds R C F) := by
  let E := A.map (algebraMap (ZMod 2) F)
  let bad := SparseDiagonalModel.bad E
  let q := Fintype.card F
  let n := Fintype.card R
  have outer : bad.card*q≤(2*n)*Fintype.card (Diagonals R C F) :=
    SparseDiagonalModel.actual E
  have inner (t : Diagonals R C F) (ht : t∉bad) :
      (events (fun w : (R→F)×(R→F)=>execute A b i (t,w)=none)).card*q≤
        (1+n)*Fintype.card ((R→F)×(R→F)) := by
    let T := runMatrix E t.1 t.2
    have available : Nonempty (Model E T) := by
      by_contra missing
      exact ht (mem_filter.mpr ⟨mem_univ _,missing⟩)
    let M := Classical.choice available
    let badV := SparseProjectionCoins.badStart M i
    have baseV : badV.card*q≤1*Fintype.card (R→F) := by
      simpa only [one_mul] using mark_count M i (liftFeasible A i feasible)
    have eachV (v : R→F) (hv : v∉badV) :
        (events (fun z : R→F=>execute A b i (t,(v,z))=none)).card*q≤n*Fintype.card (R→F) := by
      have seen : M.proj v i≠0 := fun gone=>hv (mem_filter.mpr ⟨mem_univ _,gone⟩)
      obtain ⟨p,short,cap⟩ := exists_shortest T v
      have sub : events (fun z : R→F=>execute A b i (t,(v,z))=none) ⊆
          SparseDiagonalLine.bad (hankel T v p.natDegree) := by
        intro z hz
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        by_contra good
        obtain ⟨x,success⟩ := trial_complete A b i t.1 t.2 v z M seen short cap good
        have fail := (mem_events _ _).mp hz
        change trial A b i t.1 t.2 v z=none at fail
        rw [success] at fail
        contradiction
      exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
        ((SparseHankel.count T v short).trans (by
          rw [mul_comm n]
          exact Nat.mul_le_mul_left _ cap))
    exact successive _ badV q 1 n baseV eachV
  have h := successive (fun t w=>execute A b i (t,w)=none) bad q (2*n) (1+n) outer inner
  change (failure A b i).card * q ≤ (3*n+1)*Fintype.card (Seeds R C F)
  have budget : 2*n+(1+n)=3*n+1 := by omega
  simpa only [failure, budget] using h

theorem printed_price (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F) (i : R)
    (feasible : RetainedPivotMarkCore.Feasible A i) (large : 64*(Fintype.card R)^2≤Fintype.card F) :
    ((16*Fintype.card R)*(failure A b i).card)≤Fintype.card (Seeds R C F) := by
  let n := Fintype.card R
  let q := Fintype.card F
  let budget := Fintype.card (Seeds R C F)
  have npos : 0<n := Fintype.card_pos_iff.mpr ⟨i⟩
  have qpos : 0<q := Fintype.card_pos
  have price := SparseFiniteSolver.price A b i feasible
  have enough : (16*n)*(3*n+1)≤q :=
    (show (16*n)*(3*n+1)≤64*n^2 by
      calc
        _ ≤ (16*n)*(4*n) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring).trans large
  apply Nat.le_of_mul_le_mul_right _ qpos
  calc
    _ = (16*n)*((failure A b i).card*q) := by ring
    _ ≤ (16*n)*((3*n+1)*budget) := Nat.mul_le_mul_left _ price
    _ = ((16*n)*(3*n+1))*budget := by ring
    _ ≤ q*budget := Nat.mul_le_mul_right _ enough
    _ = _ := Nat.mul_comm ..

end SparseFiniteSolver
#print axioms SparseFiniteSolver.printed_price
