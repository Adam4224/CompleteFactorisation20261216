module

public import BitGenusCMSecantLine
public import BitGenusCMQuartetRank
public import BitGenusThetaEvenSpace

@[expose] public section

/-! On the periodic divisor all products of two secants lie in the
same five-dimensional space of even level-four sections. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)


theorem row_flip (z : (thetaSet D J ord reg).S) :
    (surface D J).proj (row D J ord ((thetaSet D J ord reg).flip z).val).val =
      (surface D J).proj (-(row D J ord z.val)).val := by
  let T := thetaSet D J ord reg
  let o := offset D J ord
  have h : (T.flip z).val + o = -(z.val + o) := by
    change (0 + (-o + -o)) - z.val + o = _
    abel
  change _ = (surface D J).proj (-(row D J ord z.val).val)
  rw [row,rep_proj,map_neg,row,rep_proj,← map_neg,h]

theorem sec_flip (z : (thetaSet D J ord reg).S) :
    ∃ r : κ D.place.V, r ≠ 0 ∧ ∀ t, sec D J ord reg t ((thetaSet D J ord reg).flip z) =
      r * sec D J ord reg t z := by
  let N := sectionData D J
  obtain ⟨r,hr,e⟩ := N.pair_congr (prime_two D) (row_flip D J ord reg z)
  refine ⟨r,hr,fun t => ?_⟩
  let u := representative D J t
  change N.pair u (row D J ord _) = r * N.pair u (row D J ord _)
  rw [N.pair_comm,e,N.pair_comm u,pair]
  exact congrArg (r * ·) (N.K_neg _ _)

def flipScale (z : (thetaSet D J ord reg).S) := (sec_flip D J ord reg z).choose

def evenFour := invariantSpace (spaceFour D J ord reg) (thetaSet D J ord reg).flip
  (fun z => flipScale D J ord reg z ^ 2)

theorem sec_product (i j : A J) :
    sec D J ord reg i * sec D J ord reg j ∈ evenFour D J ord reg := by
  let u := representative D J i
  let v := representative D J j
  let N := sectionData D J
  constructor
  · refine ⟨⟨_,four_mem D J ord (-u) u (-v) v (by abel)⟩,?_⟩
    funext x
    let w := row D J ord x.val
    change N.four (-u) u (-v) v w = N.pair u w * N.pair v w
    rw [four,sub_neg_eq_add,sub_neg_eq_add,N.pair_comm u,N.pair_comm v,mul_assoc (_ * _)]
    rfl
  · intro z
    have e := (sec_flip D J ord reg z).choose_spec.2
    rw [Pi.mul_apply,Pi.mul_apply,e i,e j]
    exact (mul_mul_mul_comm _ _ _ _).trans (by rw [← sq];rfl)

theorem off_branch (E : Set (thetaSet D J ord reg).S) (fin : E.Finite) :
    ∃ u ∉ E, u ≠ (thetaSet D J ord reg).flip u := by
  let T := thetaSet D J ord reg
  have six : Nat.card T.Branch = 6 := ramification D J ord reg
  let : Finite T.Branch := (Nat.card_ne_zero.mp (by rw [six];decide)).2
  let : Infinite T.S := T.infinite.to_subtype
  obtain ⟨x,_,h⟩ := Set.infinite_univ.exists_notMem_finite
    (fin.union (Set.finite_range (fun z : T.Branch => z.val)))
  exact ⟨x,fun e => h (.inl e),fun e => h (.inr ⟨⟨x,e.symm⟩,rfl⟩)⟩

theorem split_sheets (x y : (thetaSet D J ord reg).S)
    (hx : x ≠ (thetaSet D J ord reg).flip x) (hy : y ≠ (thetaSet D J ord reg).flip y)
    (dis : ¬(thetaSet D J ord reg).orbit x y) :
    let T := thetaSet D J ord reg
    ∃ f ∈ spaceFour D J ord reg, f x ≠ 0 ∧ f (T.flip x) = 0 ∧ f y = 0 ∧ f (T.flip y) = 0 := by
  obtain ⟨f,hf,a,b,c,d⟩ := (thetaSet D J ord reg).distinguish _ (quartets D J ord reg) x y hx hy dis
  exact ⟨_,⟨⟨f,hf⟩,rfl⟩,a,b,c,d⟩

theorem even_bound : Module.Finite (κ D.place.V) (evenFour D J ord reg) ∧
    finrank (κ D.place.V) (evenFour D J ord reg) ≤ 5 := by
  let T := thetaSet D J ord reg
  obtain ⟨fin,h⟩ := seven D J ord reg
  obtain ⟨x,_,hx⟩ := off_branch D J ord reg ∅ Set.finite_empty
  obtain ⟨y,hy,ny⟩ := off_branch D J ord reg {x,T.flip x} (by simp)
  have dis : ¬ T.orbit x y := fun e => hy e
  exact invariant_dim _ _ _ h x y (split_sheets D J ord reg x y hx ny dis)
    (split_sheets D J ord reg y x ny hx (fun e => dis (T.orbit_symm e)))
    (fun z => pow_ne_zero 2 (sec_flip D J ord reg z).choose_spec.1)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.even_bound
