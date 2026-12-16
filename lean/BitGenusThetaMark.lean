module

public import BitGenusBranchVectors
public import BitGenusThetaFamily

@[expose] public section

/-! A rational ramification point before any curve equation, Riemann–Roch
spaces, Gauss map or point-count comparison. Only theta intersections
and the odd lattice trace are used. -/
noncomputable section
namespace BitGenusTheta
open BitGenusBranchTrace BitGenusPeriodic LPPActualPicard BitGenusGeometricMark
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Theta
variable {G : Type} [AddCommGroup G] (D : Theta G)
variable {f : G ≃+ G} (h : D.Stable f)

theorem diff (x y : D.Branch) : (D.branchSum (x,y)).val = x.val.val - y.val.val := by
  have e : D.c - y.val.val = y.val.val := congrArg Subtype.val y.property
  change x.val.val + y.val.val - D.c = _
  rw [sub_eq_iff_eq_add.mp e]
  abel

def permute : Equiv.Perm D.Branch := (D.perm h).subtypeEquiv (by
  intro x
  change D.flip x = x ↔ D.flip (D.perm h x) = D.perm h x
  rw [← D.comm h,(D.perm h).injective.eq_iff])

theorem affine_difference (x y : D.Branch) :
    f (D.branchSum (x,y)).val = (D.branchSum (D.permute h x,D.permute h y)).val := by
  rw [D.diff,D.diff,map_sub]
  rfl

end Theta

variable {p : ℕ} {a b : ℤ} {I : Pairs p a b}

theorem mod_two (R : Regular p a b) (odd : Odd p) (D : Theta (A I)) (h : D.Stable (F I)) :
    (Nat.card {z // D.permute h z = z} : k) = (a : k) := by
  have card := D.six (two_size I R odd)
  let : Finite D.Branch := (Nat.card_ne_zero.mp (by rw [card]; decide)).2
  let : Fintype D.Branch := Fintype.ofFinite _
  obtain ⟨base⟩ := (Nat.card_ne_zero.mp (show Nat.card D.Branch ≠ 0 by rw [card]; decide)).1
  let δ := fun x y : D.Branch => D.branchSum (x,y)
  let w := fun x => coord R I (δ x base)
  let σ := D.permute h
  have sub (x y : D.Branch) : w x - w y = coord R I (δ x y) := by
    refine coord_sub R I _ _ _ ?_
    unfold δ
    rw [D.diff,D.diff,D.diff]
    abel
  have dif (v : V) : ∃ i j, w i - w j = v := by
    obtain ⟨z,rfl⟩ := coord_onto R I odd v
    by_cases zero : z.val = 0
    · refine ⟨base,base,?_⟩
      rw [sub]
      apply congrArg (coord R I)
      exact Subtype.ext (((D.sum_zero base base).mpr rfl).trans zero.symm)
    · obtain ⟨x,y,_,eq⟩ := D.branch_pair z zero
      exact ⟨x,y,(sub x y).trans (congrArg (coord R I) eq)⟩
  have aff (b : D.Branch) : w (σ b) = T R I (w b) + w (σ base) := by
    rw [← sub_eq_iff_eq_add,sub]
    exact (coord_F R I (δ b base) (δ (σ b) (σ base)) (D.affine_difference h b base)).symm
  rw [Nat.card_eq_fintype_card] at card
  exact (parity card w dif σ (T R I) (w (σ base)) aff).trans (trace_T R I)

theorem branch_odd [Fact p.Prime] (R : Regular p a b) (D : Rational I) :
    Odd (Nat.card {z // D.divisor.permute D.stable z = z}) := by
  have h := mod_two R ((Fact.out : p.Prime).odd_of_ne_two (by have := R.large; omega))
    D.divisor D.stable
  apply Nat.not_even_iff_odd.mp
  intro even
  have e := (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp even)
  rw [h] at e
  have bad := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp e
  obtain ⟨m,hm⟩ := R.box.2.2.1
  norm_num at bad
  omega

theorem early_mark [Fact p.Prime] (R : Regular p a b) (ord : ¬(p:ℤ)∣b) (D : Rational I) :
    Nonempty (Mark (D.curve R ord)) := by
  have nz : Nat.card {z // D.divisor.permute D.stable z = z} ≠ 0 := by
    obtain ⟨m,hm⟩ := branch_odd R D
    omega
  obtain ⟨⟨z,hz⟩⟩ := (Nat.card_ne_zero.mp nz).1
  exact ⟨⟨z.val,congrArg (fun x : D.divisor.Branch => x.val) hz,z.property⟩⟩

end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.mod_two
set_option linter.hashCommand false in
#print axioms BitGenusTheta.early_mark
