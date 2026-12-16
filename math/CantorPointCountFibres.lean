module

public import CantorPointCountInner
public import GuardedCantorRecognition

@[expose] public section

/-! Astra 6.2. The exact two-point-count formula for the concrete
reduced representatives and its interface to the LPP raw quintic fibres. -/
noncomputable section
namespace CantorPointCountFibres
open Polynomial GuardedCantorAffine CantorPointCountBase CantorPointCountSplit
open CantorPointCountField CantorPointCountExtension CantorPointCountMarks CantorPointCountInner
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def projectiveCountOne (f : (Base p)[X]) : ℕ := Nat.card (AffinePoint f)+1

def projectiveCountTwo (f : (Base p)[X]) : ℕ := Nat.card (ExtPoint f)+1

theorem degreeTwo_count (f : (Base p)[X]) (two : (2:Base p) ≠ 0) (sq : Squarefree f) :
    2*Nat.card (Part f 2)+2*p = Nat.card (AffinePoint f)^2+Nat.card (ExtPoint f) := by
  have h₁ := mark_card f two sq
  have h₂ := double_card f two sq
  have h₃ := extension_mark_card f
  have h₄ := mark_partition f
  have h₅ := inner_point_card f two
  have h₆ := ext_point_partition f
  omega

theorem reduced_point_count_twice (f : (Base p)[X]) (two : (2:Base p) ≠ 0) (sq : Squarefree f) :
    2*Nat.card (Reduced f)+2*p = projectiveCountOne f ^ 2+projectiveCountTwo f := by
  have d := degreeTwo_count f two sq
  rw [reduced_card_parts]
  unfold projectiveCountOne projectiveCountTwo
  rw [show (Nat.card (AffinePoint f)+1)^2 =
          Nat.card (AffinePoint f)^2+2*Nat.card (AffinePoint f)+1 by ring]
  omega

theorem reduced_point_count (f : (Base p)[X]) (two : (2:Base p) ≠ 0) (sq : Squarefree f) :
    Nat.card (Reduced f) = (projectiveCountOne f ^ 2+projectiveCountTwo f)/2-p := by
  have e := reduced_point_count_twice f two sq
  omega

private theorem odd_prime_large (large : 8100<p) : (2:Base p) ≠ 0 := by
  intro e
  have div := (ZMod.natCast_eq_zero_iff 2 p).mp e
  have small := Nat.le_of_dvd (by decide : 0<2) div
  omega

/-- The raw-quintic statement of Lenstra--Pila--Pomerance II,
Theorem 1.1, expressed through the two ordinary projective point
counts. Its mathematical identification with the published geometric
Jacobian order uses degree-two effective divisors and Riemann--Roch.
There is one rational point at infinity on a squarefree odd-degree
model. The effective divisors of degree two have cardinal
`(C₁² + C₂) / 2`. Each rational degree-two Picard class contributes
one divisor, except the canonical class, which contributes `p+1`.
See the theorem on page 106 of
https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2002b/art.pdf . -/
def LPPPointCountFibres : Prop :=
  ∀ (p : ℕ) [NeZero p] [Fact p.Prime] [Fact (1<p)], 8100<p →
    ∃ (curves : Finset (Base p)[X]) (exceptions : Finset ℕ), exceptions.card≤p ∧
      (∀ f∈curves,f.natDegree=5 ∧ Squarefree f) ∧
      ∀ t : ℕ,(p:ℝ)^2-(p:ℝ)*Real.sqrt p/2≤(t:ℝ) →
        (t:ℝ)≤(p:ℝ)^2+(p:ℝ)*Real.sqrt p/2 → t∉exceptions →
        GuardedCantorRecognition.multiplicity p ≤
          ((curves.filter (fun f => 2*t+2*p = projectiveCountOne f^2+projectiveCountTwo f)).card:ℝ)

theorem publishedFibres (lpp : LPPPointCountFibres) :
    GuardedCantorRecognition.PublishedFibres := by
  intro p _ _ _ hp
  obtain ⟨curves,exceptions,ex,curve,fibres⟩ := lpp p hp
  refine ⟨curves,exceptions,ex,curve,?_⟩
  intro t low high et
  have eq :
      curves.filter (fun f => 2*t+2*p = projectiveCountOne f^2+projectiveCountTwo f) =
        curves.filter (fun f => GuardedCantorPopulation.orderOf f=t) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf,ct⟩
      have rwCount := reduced_point_count_twice f (odd_prime_large hp) (curve f hf).2
      refine ⟨hf,?_⟩
      unfold GuardedCantorPopulation.orderOf
      omega
    · rintro ⟨hf,ct⟩
      refine ⟨hf,?_⟩
      rw [←ct]
      exact reduced_point_count_twice f (odd_prime_large hp) (curve f hf).2
  rw [←eq]
  exact fibres t low high et


end CantorPointCountFibres
