module

public import BitGenusCMConfiguration
public import BitGenusThetaCounts
public import BitGenusThetaMark

@[expose] public section

/-! Reduction to proper intersection for the actual theta locus, with no point-count assumption. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


open Projective BitGenusTheta
def ProperIntersections := ∀ t : A J, t ≠ 0 → (slice D J t).Finite

variable (ord : ¬ (p:ℤ) ∣ b)
include D ord in
theorem infinite_periodic : Infinite (A J) := by
  by_contra! h
  let : Finite (A J) := h
  let n := 2*Nat.card (A J)+1
  have hn : 0 < n := by unfold n; omega
  have w := count_lower J ord hn D.choice
  have le := Nat.card_le_card_of_injective (Subtype.val : {y : A J // (F J)^[n] y = y} → A J)
    Subtype.val_injective
  have g : n < p^n := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)
  have s : 2*Nat.card (A J) < (4*(p^n+3)+3)/3 := by unfold n at *; omega
  exact (not_lt.mpr ((Nat.mul_le_mul_left 2 le).trans (s.le.trans (Nat.le_self_pow
    (by decide : (2:ℕ) ≠ 0) _)))) w

include ord in
theorem forced_pairs : Halves (support D J) := by
  intro x hx hxx
  obtain ⟨t,rfl⟩ := (branches_image D J ord x).mpr hxx
  have ne : t ≠ 0 := fun e => hx (by rw [e,map_zero])
  let N := sectionData D J
  have c : ((odd D J).filter (fun u => t+u ∈ odd D J)).card = 2 := by
    unfold odd
    rw [odd_count (N.f.gauss_four N.symmetric N.nonzero)]
    simp [ne]
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [c]; decide : 0 <
    ((odd D J).filter (fun u => t+u ∈ odd D J)).card)
  obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hu
  refine ⟨branches D J ord u,(branches_image D J ord _).mp ⟨u,rfl⟩,forced D J ord hu,?_⟩
  rw [add_comm,← map_add]
  exact forced D J ord hv

def theta (ord : ¬(p:ℤ) ∣ b) (h : ProperIntersections D J) : Theta (A J) :=
  let := infinite_periodic D J ord
  makeTheta (support D J) (support_neg D J)
    (fun t ht => covers D J ord (h t ht))
    (fun t ht => at_most D J ord (h t ht)) (forced_pairs D J ord)

def rationalTheta (ord : ¬(p:ℤ) ∣ b) (h : ProperIntersections D J) : BitGenusTheta.Rational J :=
  ⟨(theta D J ord h).translate (-offset D J ord),fun x => by
    change F J x - -offset D J ord ∈ support D J ↔ x - -offset D J ord ∈ support D J
    rw [sub_neg_eq_add,sub_neg_eq_add]
    exact divisor_F D J ord x⟩

open BitGenusGeometricMark
include ord in
theorem marked_counts (h : ProperIntersections D J) :
    let C := (rationalTheta D J ord h).curve R ord
    Nonempty (Mark C) ∧ (Nat.card (Points C 1) : ℤ) = (p:ℤ)+1-a ∧
      (Nat.card (Points C 2) : ℤ) = (p:ℤ)^2+1-(a^2-2*(b+2*(p:ℤ))) :=
  ⟨early_mark R ord _,BitGenusTraceDynamics.counts_without_projection R ord _⟩
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.marked_counts
