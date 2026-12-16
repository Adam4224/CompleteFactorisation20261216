module

public import BitGenusLineDescent
public import BitGenusThetaCoordinates

@[expose] public section

/-! Completion of an equivariant separating coordinate, with its
specified embedding back into the original coefficient field. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark BitGenusCurveDescent BitGenusDoubleCover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

variable {D : Curve} {p : ℕ} [Fact p.Prime]

private theorem full {Y : Type} (d : D.Point → Y)
    (fib : ∀ x z, d z = d x ↔ z = x ∨ z = D.invol x)
    {n : ℕ} (hn : 0 < n) {g : Y → Y} (h : Function.Semiconj d (D.F^[n]) g)
    [Finite (Fix g)] (cnt : Nat.card (Points D n) + Nat.card (Anti (D.F^[n]) D.invol) =
      2 * Nat.card (Fix g)) (y : Y) (hy : g y = y) : y ∈ Set.range d := by
  let u := D.F^[n]
  have comm : Function.Commute u D.invol := (show Function.Commute D.F D.invol from D.comm).iterate_left n
  let : Finite (Fix u) := D.finite n hn
  let : Finite (Points D (n+n)) := D.finite _ (by omega)
  let : Finite (Anti u D.invol) := Finite.of_injective
    (fun x => (⟨x.val,by
      rw [Function.iterate_add]
      change u (u x.val) = x.val
      rw [x.property,comm x.val,x.property,D.square]⟩ : Points D (n+n)))
    (fun _ _ e => Subtype.ext (congrArg (fun t : Points D (n+n) => t.val) e))
  let G : Set.range d → Set.range d := fun z => ⟨g z.val,by
    obtain ⟨x,ex⟩ := z.property
    exact ⟨u x,(h x).trans (congrArg g ex)⟩⟩
  let f : Fix G → Fix g := fun z => ⟨z.val.val,congrArg Subtype.val z.property⟩
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun t : Fix g => t.val) e))
  let : Finite (Fix G) := Finite.of_injective f inj
  have eq := double (G := G) D.square comm (Set.rangeFactorization d)
    (fun z => Subtype.ext (h z)) Set.rangeFactorization_surjective
    (fun x z => Subtype.ext_iff.trans (fib x z))
  have card : Nat.card (Fix g) = Nat.card (Fix G) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (cnt.symm.trans eq)
  have all : Set.range f = Set.univ :=
    Set.finite_univ.eq_of_subset_of_card_le (Set.subset_univ _) (by
      rw [Nat.card_congr (Equiv.Set.univ _),Nat.card_congr (Equiv.ofInjective f inj).symm,card])
  have mem : (⟨y,hy⟩ : Fix g) ∈ Set.range f := by rw [all]; trivial
  obtain ⟨z,hz⟩ := mem
  have eqy : z.val.val = y := congrArg (fun t : Fix g => t.val) hz
  rw [← eqy]; exact z.val.property

theorem complete_line {K : Type} [Field K] (j : Closure p →+* K)
    (periodic : ∀ x : D.Point, ∃ n : ℕ, 0 < n ∧ D.F^[n] x = x)
    (count : ∀ n : ℕ, 0 < n → Nat.card (Points D n) + Nat.card (Anti (D.F^[n]) D.invol) =
      2 * (p^n + 1))
    (d : D.Point → Option K)
    (fib : ∀ x z, d z = d x ↔ z = x ∨ z = D.invol x)
    (base : Function.Semiconj d D.F (powerLine p K)) :
    ∃ B : Line p (Closure p) D, ∀ x, (B.q x).map j = d x := by
  have pre (x : D.Point) : ∃ z, Option.map j z = d x := by
    obtain ⟨n,hn,e⟩ := periodic x
    apply field_preimage j hn
    rw [← powerLine_iter,← base.iterate_right n x,e]
  choose q hq using pre
  have inj : Function.Injective (Option.map j) := by
    rintro (_|x) (_|y) <;> simp [j.injective.eq_iff]
  have fibers (x z) : q z = q x ↔ z = x ∨ z = D.invol x := by
    rw [← inj.eq_iff,hq,hq,fib]
  have act : Function.Semiconj q D.F (powerLine p (Closure p)) := by
    intro x
    apply inj
    rw [hq,base x,← hq]
    cases q x <;> simp [powerLine,map_pow]
  refine ⟨⟨q,?_,fibers,act⟩,hq⟩
  intro y
  obtain ⟨n,hn,hy⟩ : ∃ n : ℕ, 0 < n ∧ powerLine (p^n) (Closure p) y = y := by
    cases y with
    | none => exact ⟨1,by decide,rfl⟩
    | some t =>
      obtain ⟨n,hn,e⟩ := periodic_closure t
      exact ⟨n,hn,congrArg some e⟩
  have c := line_field (K := Closure p) hn
  let : Finite (Fix (powerLine (p^n) (Closure p))) :=
    (Nat.card_ne_zero.mp (by rw [c]; omega)).2
  apply full q fibers hn (g := powerLine (p^n) (Closure p)) _ _ y hy
  · rw [← powerLine_iter]; exact act.iterate_right n
  · rw [c,count n hn]

end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.complete_line
