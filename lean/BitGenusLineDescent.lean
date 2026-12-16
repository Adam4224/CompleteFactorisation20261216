module

public import BitGenusThetaSections
public import BitGenusTraceOrbits

@[expose] public section

/-! Descent of a separating equivariant function on periodic points.
The orbit count forces surjectivity over each finite extension. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark BitGenusCurveDescent BitGenusDoubleCover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem periodic_closure (x : Closure p) : ∃ n : ℕ, 0 < n ∧ x ^ (p^n) = x := by
  let E := IntermediateField.adjoin (ZMod p) ({x} : Set (Closure p))
  let : Algebra.IsIntegral (ZMod p) (Closure p) := Algebra.IsAlgebraic.isIntegral
  let : FiniteDimensional (ZMod p) E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let : Finite E := Module.finite_of_finite (ZMod p)
  let : Fintype E := Fintype.ofFinite _
  let y : E := ⟨x,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  obtain ⟨n,_,hn⟩ := FiniteField.card E p
  refine ⟨n,n.property,?_⟩
  rw [← hn]
  exact congrArg (fun t : E => t.val) (FiniteField.pow_card y)

def powerLine (q : ℕ) (K : Type) [Field K] := Option.map (fun x : K => x ^ q)

omit [Fact p.Prime] [CharP K p] in
theorem powerLine_iter (n : ℕ) : (powerLine p K)^[n] = powerLine (p^n) K := by
  induction n with
  | zero => funext x; cases x <;> simp [powerLine]
  | succ n ih =>
    rw [Function.iterate_succ',ih,pow_succ]
    funext x
    cases x <;> simp [powerLine,pow_mul]

theorem line_field [IsAlgClosed K] {n : ℕ} (hn : 0 < n) :
    Nat.card (Fix (powerLine (p^n) K)) = p^n + 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let j : GaloisField p n →+* K := (IsAlgClosed.lift : GaloisField p n →ₐ[ZMod p] K).toRingHom
  have h := BitGenusAffineLang.fixed_iff j (GaloisField.card p n hn.ne')
  let m : Option (GaloisField p n) → Fix (powerLine (p^n) K) := fun x => ⟨x.map j,by
    cases x with
    | none => rfl
    | some y => exact congrArg some ((h _).mpr ⟨y,rfl⟩)⟩
  have b : Function.Bijective m := by
    constructor
    · intro x y e
      have he : x.map j = y.map j := congrArg Subtype.val e
      cases x <;> cases y <;> simp_all only [Option.map_none,Option.map_some,
        Option.some.injEq,reduceCtorEq,j.injective.eq_iff]
    · rintro ⟨(_|x),hx⟩
      · exact ⟨none,rfl⟩
      · obtain ⟨y,rfl⟩ := (h x).mp (Option.some.inj hx)
        exact ⟨some y,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective m b),← GaloisField.card p n hn.ne']
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]

omit [CharP K p] in
theorem field_preimage (j : Closure p →+* K) {n : ℕ} (hn : 0 < n) (x : Option K)
    (h : powerLine (p^n) K x = x) : ∃ z, Option.map j z = x := by
  let : NeZero n := ⟨hn.ne'⟩
  let i : GaloisField p n →+* Closure p :=
    (IsAlgClosed.lift : GaloisField p n →ₐ[ZMod p] Closure p).toRingHom
  cases x with
  | none => exact ⟨none,rfl⟩
  | some x =>
    obtain ⟨u,hu⟩ := (BitGenusAffineLang.fixed_iff (j.comp i) (GaloisField.card p n hn.ne') x).mp
      (Option.some.inj h)
    exact ⟨some (i u),congrArg some hu⟩

end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.line_field
