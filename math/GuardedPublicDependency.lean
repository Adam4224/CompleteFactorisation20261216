module

public import PublicAnchorGuards
public import ProbeClassTest

@[expose] public section

/-! Astra 6.2. Guarding the raw anchor and residues, then reconstructing from
the actual signed exponent ledger and degree-one probes. -/

noncomputable section
namespace GuardedPublicDependency
open Polynomial PublicAnchorGuards PublicComplete PublicDependencyLedger
open scoped NumberField Classical BigOperators

def ProperDivisor (N d : ℕ) : Prop := d ∣ N ∧ 1 < d ∧ d < N

theorem gcd_eq_one_iff {N : ℕ} [NeZero N] (z : ZMod N) : z.val.gcd N = 1 ↔ IsUnit z := by
  change z.val.Coprime N ↔ IsUnit z
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- The two exceptional outcomes of a modular gcd guard. -/
inductive Failure (N : ℕ) where
  | zero
  | factor (d : ℕ) (proper : ProperDivisor N d)

def guardUnit {N : ℕ} [NeZero N] (z : ZMod N) :
    Except (Failure N) {u : (ZMod N)ˣ // (u : ZMod N) = z} :=
  if h : z.val.gcd N = 1 then
    .ok ⟨Units.mkOfMulEqOne z z⁻¹ (ZMod.mul_inv_of_unit z ((gcd_eq_one_iff z).mp h)), rfl⟩
  else if hz : z = 0 then .error .zero
  else .error (.factor (z.val.gcd N) (PublicComplete.guard z hz
    (fun hu => h ((gcd_eq_one_iff z).mpr hu))))

theorem unit_or_factor {N : ℕ} [NeZero N] (z : ZMod N) (nz : z ≠ 0) :
    IsUnit z ∨ ProperDivisor N (z.val.gcd N) := by
  by_cases h : IsUnit z
  · exact Or.inl h
  · exact Or.inr (PublicComplete.guard z nz h)

theorem guardUnit_ok {N : ℕ} [NeZero N] {z : ZMod N} (h : IsUnit z) :
    ∃ u, guardUnit z = .ok u := by
  unfold guardUnit
  rw [dif_pos ((gcd_eq_one_iff z).mpr h)]
  exact ⟨_, rfl⟩

theorem guardUnit_zero_iff {N : ℕ} [NeZero N] [Nontrivial (ZMod N)] (z : ZMod N) :
    guardUnit z = .error .zero ↔ z = 0 := by
  by_cases h : z.val.gcd N = 1
  · rw [guardUnit, dif_pos h]
    simp [((gcd_eq_one_iff z).mp h).ne_zero]
  · rw [guardUnit, dif_neg h]
    split <;> simp_all

theorem guardUnit_factor_value {N : ℕ} [NeZero N] {z : ZMod N} {d : ℕ}
    (p : ProperDivisor N d) (h : guardUnit z = .error (.factor d p)) :
    d = z.val.gcd N := by
  unfold guardUnit at h
  split at h
  · contradiction
  split at h
  · cases h
  · cases h
    rfl

def unitOrOne {N : ℕ} [NeZero N] (z : ZMod N) : (ZMod N)ˣ :=
  if h : z.val.gcd N = 1 then
    Units.mkOfMulEqOne z z⁻¹ (ZMod.mul_inv_of_unit z ((gcd_eq_one_iff z).mp h))
  else 1

theorem unitOrOne_spec {N : ℕ} [NeZero N] {z : ZMod N} (h : IsUnit z) :
    ((unitOrOne z : (ZMod N)ˣ) : ZMod N) = z := by
  unfold unitOrOne
  rw [dif_pos ((gcd_eq_one_iff z).mpr h)]
  rfl

def guardList {N : ℕ} [NeZero N] : List (ZMod N) → Except (Failure N) Unit
  | [] => .ok ()
  | z :: zs => match guardUnit z with
    | .ok _ => guardList zs
    | .error err => .error err

theorem guardList_ok_iff {N : ℕ} [NeZero N] (l : List (ZMod N)) :
    guardList l = .ok () ↔ ∀ z ∈ l, IsUnit z := by
  induction l with
  | nil => simp [guardList]
  | cons z l ih =>
    cases hu : guardUnit z with
    | ok u => simp only [guardList, hu, ih, List.forall_mem_cons,
        ← u.property, Units.isUnit, true_and]
    | error err =>
      simp [guardList, hu, List.forall_mem_cons]
      intro a
      obtain ⟨u, h⟩ := guardUnit_ok a
      rw [hu] at h
      contradiction

theorem guardList_nonzero_factor {N : ℕ} [NeZero N] [Nontrivial (ZMod N)]
    (l : List (ZMod N)) (nz : ∀ z ∈ l, z ≠ 0) {err : Failure N}
    (error : guardList l = .error err) :
    ∃ z ∈ l, ∃ p : ProperDivisor N (z.val.gcd N), err = .factor (z.val.gcd N) p := by
  induction l with
  | nil => simp [guardList] at error
  | cons z l ih =>
    cases hu : guardUnit z with
    | ok u =>
      simp only [guardList, hu] at error
      obtain ⟨w, hw, p, he⟩ := ih (fun w hw => nz w (List.mem_cons_of_mem _ hw)) error
      exact ⟨w, List.mem_cons_of_mem _ hw, p, he⟩
    | error e =>
      simp only [guardList, hu, Except.error.injEq] at error
      subst err
      cases e with
      | zero => exact (nz z (List.mem_cons_self) ((guardUnit_zero_iff z).mp hu)).elim
      | factor d p =>
        obtain rfl := guardUnit_factor_value p hu
        exact ⟨z, List.mem_cons_self, p, rfl⟩

structure RawField (N : ℕ) (K : Type*) [Field K] [NumberField K] (I J : Type*) where
  atoms : Finset I
  beta : 𝓞 K
  f : ℤ[X]
  base : ℤ[X]
  G : ℤ[X]
  c : ℤ[X]
  A : ℤ
  a : I → ℤ
  b : I → ℤ
  r : ℤ
  Q : ℤ
  keep : ℕ → Prop
  probes : J → SignedCertificates.Probe f

namespace RawField
variable {N : ℕ} {K : Type*} [Field K] [NumberField K] {I J : Type*}
variable (T : RawField N K I J)

abbrev g := minpoly ℤ T.beta
abbrev m := PublicAnchorGuards.point N T.r T.Q
abbrev rawDerivative := aeval T.m (derivative T.f)
abbrev atom (i : I) : ZMod N := (T.a i : ZMod N) - (T.b i : ZMod N) * T.m
abbrev norm (i : I) : ℤ := (T.f.scaleRoots (T.b i)).eval (T.a i)

structure Shape : Prop where
  anchor : (T.f.scaleRoots T.Q).eval T.r = (N : ℤ)
  odd : (T.A : ZMod 2) = 1
  gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K T.beta} = ⊤
  degrees : T.f.natDegree = T.g.natDegree
  degree : 2 ≤ T.g.natDegree
  perturbed : T.f = T.base + 2 * T.G * T.c
  leading : T.f.leadingCoeff = T.A
  binary : Irreducible (BinaryFieldTargets.bin T.base)
  scaled : T.f.scaleRoots T.A = C T.A * T.g
  primitive : ∀ i ∈ T.atoms, IsCoprime (T.a i) (T.b i)
  denom : ∀ i ∈ T.atoms, T.b i ≠ 0
  nonzero : ∀ i ∈ T.atoms, T.norm i ≠ 0
  probeA : ∀ j, (T.A : ZMod (T.probes j).p) ≠ 0
  probeNorm : ∀ j i, i ∈ T.atoms → (T.norm i : ZMod (T.probes j).p) ≠ 0

variable [NeZero N]

def problem : Problem N K I J where
  I := T.atoms
  beta := T.beta
  f := T.f
  base := T.base
  G := T.G
  c := T.c
  A := T.A
  a := T.a
  b := T.b
  pos := fun _ => true
  m := fun _ => 0
  r := T.m
  Au := unitOrOne (T.A : ZMod N)
  x := fun i => unitOrOne (T.atom i)
  keep := T.keep
  probes := T.probes

theorem derivative_of_setup (h : T.Shape) (ha : IsUnit (T.A : ZMod N)) :
    aeval T.problem.point (derivative T.problem.g) = 0 ↔ T.rawDerivative = 0 := by
  exact scaled_derivative_zero T.A T.m h.scaled ha

theorem atoms_are_units (h : T.Shape) (hq : IsUnit (T.Q : ZMod N))
    (clean : ∀ i ∈ T.atoms, (T.norm i).natAbs.Coprime N) :
    ∀ i ∈ T.atoms, IsUnit (T.atom i) := by
  intro i hi
  exact atom_unit_of_norm_coprime _ _ _ _ (anchor_root T.f _ _ h.anchor hq) (clean i hi)

theorem prepared (h : T.Shape)
    (hq : IsUnit (T.Q : ZMod N)) (ha : IsUnit (T.A : ZMod N))
    (hd : IsUnit T.rawDerivative) (clean : ∀ i ∈ T.atoms, (T.norm i).natAbs.Coprime N) :
    SelectedFieldColumns.Prepared T.problem := by
  refine ⟨h.odd, unitOrOne_spec ha, fun i hi => unitOrOne_spec (T.atoms_are_units h hq clean i hi),
    h.gen, h.degrees, h.degree, h.perturbed, h.leading, h.binary, h.scaled, h.primitive,
    h.denom, h.nonzero, scaled_anchor_root T.r T.Q T.A h.scaled h.anchor hq ha,
    scaled_derivative_unit T.A T.m h.scaled ha hd, h.probeA, ?_⟩
  intro j i hi hz
  exact h.probeNorm j i hi
    (atom_zero_forces_norm_zero T.f (T.probes j).r (T.a i) (T.b i) (T.probes j).root hz)

def Detects : Prop :=
  ∀ c ∈ @IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _
    (PublicIdealParity.badPlaces K T.g T.A T.keep) 2,
    c ≠ 1 → ∃ j, ProbeClassTest.Hits T.beta T.A (T.probes j) c

theorem usable (h : T.Detects) :
    SignedCertificates.Usable T.problem.beta T.problem.f T.problem.A T.problem.keep T.problem.probes :=
  ProbeClassTest.usable T.beta T.A T.f T.keep T.probes h

end RawField

structure RawLedger (N : ℕ) (F R B : Type*) (K : F → Type*) [∀j, Field (K j)]
    [∀j, NumberField (K j)] (Atom Probe : F → Type*) where
  fields : Finset F
  base : Finset B
  offered : Finset R
  field : (j : F) → RawField N (K j) (Atom j) (Probe j)
  value : R → ZMod N
  rat : B → ZMod N
  er : R → B → ℤ
  ea : R → (j : F) → Atom j → ℤ

namespace RawLedger
open Finset
variable {N : ℕ} {F R B : Type*} {K Atom Probe : F → Type*}
variable [∀j, Field (K j)] [∀j, NumberField (K j)]
variable (D : RawLedger N F R B K Atom Probe)

/-- The numerator and denominator exponents are kept, including negative entries. -/
def ledger [NeZero N] : Ledger N F R B K Atom Probe :=
  ⟨D.fields, D.base, D.offered, fun j => (D.field j).problem, fun k => unitOrOne (D.value k),
    fun v => unitOrOne (D.rat v), D.er, D.ea⟩

def target (S : Finset R) : ZMod N := ∏k ∈ S, D.value k

def guards : Finset (ZMod N) :=
  (D.fields.biUnion fun j =>
    {((D.field j).Q : ZMod N), ((D.field j).A : ZMod N), (D.field j).rawDerivative}) ∪
    (D.base.image D.rat ∪ D.offered.image D.value)

theorem guard_membership (z : ZMod N) :
    z ∈ D.guards ↔
      (∃ j ∈ D.fields, z = ((D.field j).Q : ZMod N) ∨ z = ((D.field j).A : ZMod N) ∨
        z = (D.field j).rawDerivative) ∨
      (∃ v ∈ D.base, D.rat v = z) ∨ (∃ k ∈ D.offered, D.value k = z) := by
  simp only [guards, mem_union, mem_biUnion, mem_insert, mem_singleton, mem_image]

structure Shape : Prop where
  fieldShape : ∀ j ∈ D.fields, (D.field j).Shape
  clean : ∀ j ∈ D.fields, ∀ i ∈ (D.field j).atoms, ((D.field j).norm i).natAbs.Coprime N
  detects : ∀ j ∈ D.fields, (D.field j).Detects

theorem no_zero_guards
    (smallQ : ∀ j ∈ D.fields, (D.field j).Q ≠ 0 ∧ (D.field j).Q.natAbs < N)
    (smallA : ∀ j ∈ D.fields, (D.field j).A ≠ 0 ∧ (D.field j).A.natAbs < N)
    (deriv : ∀ j ∈ D.fields, (D.field j).rawDerivative ≠ 0)
    (rat : ∀ v ∈ D.base, D.rat v ≠ 0)
    (value : ∀ k ∈ D.offered, D.value k ≠ 0) :
    ∀ z ∈ D.guards, z ≠ 0 := by
  intro z hz
  rcases (D.guard_membership z).mp hz with ⟨j, hj, eq | eq | eq⟩ | ⟨v, hv, eq⟩ | ⟨k, hk, eq⟩
  · rw [eq]
    exact residue_ne_zero_of_small _ (smallQ j hj).1 (smallQ j hj).2
  · rw [eq]
    exact residue_ne_zero_of_small _ (smallA j hj).1 (smallA j hj).2
  · exact eq ▸ deriv j hj
  · exact eq ▸ rat v hv
  · exact eq ▸ value k hk

theorem prepared [NeZero N] (h : D.Shape) (units : ∀ z ∈ D.guards, IsUnit z) :
    ∀ j ∈ D.ledger.fields, SelectedFieldColumns.Prepared (D.ledger.field j) := by
  intro j hj
  exact (D.field j).prepared (h.fieldShape j hj)
    (units _ ((D.guard_membership _).mpr (Or.inl ⟨j, hj, Or.inl rfl⟩)))
    (units _ ((D.guard_membership _).mpr (Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩)))
    (units _ ((D.guard_membership _).mpr (Or.inl ⟨j, hj, Or.inr (Or.inr rfl)⟩)))
    (h.clean j hj)

theorem usable [NeZero N] (h : D.Shape) :
    ∀ j ∈ D.ledger.fields, SignedCertificates.Usable (D.ledger.field j).beta
      (D.ledger.field j).f (D.ledger.field j).A (D.ledger.field j).keep
      (D.ledger.field j).probes := by
  intro j hj
  exact (D.field j).usable (h.detects j hj)

variable [NeZero N] [Nontrivial (ZMod N)] [∀j, Fintype (Probe j)]

theorem selected_row_cast (S : Finset R) (check : D.ledger.check S = true)
    (units : ∀ z ∈ D.guards, IsUnit z) (k : R) (hk : k ∈ S) :
    (D.ledger.value k : ZMod N) = D.value k := by
  have retained := (of_decide_eq_true check).1
  have offered : k ∈ D.offered := (mem_filter.mp (retained hk)).1
  exact unitOrOne_spec (units _ ((D.guard_membership _).mpr (Or.inr (Or.inr ⟨k, offered, rfl⟩))))

theorem target_eq (S : Finset R) (check : D.ledger.check S = true)
    (units : ∀ z ∈ D.guards, IsUnit z) : D.ledger.target S = D.target S := by
  unfold Ledger.target target
  change (Units.coeHom (ZMod N)) (∏ k ∈ S, D.ledger.value k) = _
  rw [map_prod]
  apply prod_congr rfl
  exact D.selected_row_cast S check units

theorem certified (S : Finset R) (h : D.Shape) (check : D.ledger.check S = true)
    (units : ∀ z ∈ D.guards, IsUnit z) :
    D.ledger.output S = some (D.ledger.candidate S) ∧
      (D.ledger.candidate S)^2 = D.target S ∧
      ∀ j ∈ D.ledger.fields, (answer (D.ledger.packed S j)).isSome ∧
        (PublicRootSearch.candidates (D.ledger.packed S j).hg (D.ledger.packed S j).tot).length
          ≤ 8^(D.ledger.packed S j).g.natDegree := by
  simpa only [D.target_eq S check units] using
    D.ledger.certified S check (D.prepared h units) (D.usable h)

/-- A returned factor is a specific guarded gcd. The square root is the
candidate computed by the same checked dependency, on the raw row product. -/
theorem certified_or_factor (S : Finset R) (h : D.Shape)
    (noZero : ∀ z ∈ D.guards, z ≠ 0)
    (check : (∀ z ∈ D.guards, IsUnit z) → D.ledger.check S = true) :
    (∃ z ∈ D.guards, ProperDivisor N (z.val.gcd N)) ∨
      (D.ledger.output S = some (D.ledger.candidate S) ∧
        (D.ledger.candidate S)^2 = D.target S) := by
  by_cases units : ∀ z ∈ D.guards, IsUnit z
  · exact Or.inr ⟨(D.certified S h (check units) units).1, (D.certified S h (check units) units).2.1⟩
  · push_neg at units
    obtain ⟨z, hz, hbad⟩ := units
    exact Or.inl ⟨z, hz, PublicComplete.guard z (noZero z hz) hbad⟩

/-- The order of numerical tests can be the order in which the field and row
initializers issue them. On success the original ledger check and recovery run. -/
def execute (orderedGuards : List (ZMod N)) (S : Finset R) :
    Except (Failure N) (Option (ZMod N)) :=
  match guardList orderedGuards with
  | .ok _ => .ok (D.ledger.output S)
  | .error err => .error err

theorem execute_certified (orderedGuards : List (ZMod N))
    (allGuards : ∀ z, z ∈ orderedGuards ↔ z ∈ D.guards)
    (S : Finset R) (h : D.Shape) (noZero : ∀ z ∈ D.guards, z ≠ 0)
    (check : (∀ z ∈ D.guards, IsUnit z) → D.ledger.check S = true) :
    (∃ z ∈ D.guards, ∃ p : ProperDivisor N (z.val.gcd N),
      D.execute orderedGuards S = .error (.factor (z.val.gcd N) p)) ∨
    (D.execute orderedGuards S = .ok (some (D.ledger.candidate S)) ∧
      (D.ledger.candidate S)^2 = D.target S) := by
  cases run : guardList orderedGuards with
  | ok u =>
    cases u
    have units : ∀ z ∈ D.guards, IsUnit z :=
      fun z hz => (guardList_ok_iff _).mp run z ((allGuards z).mpr hz)
    have root := D.certified S h (check units) units
    exact Or.inr ⟨by rw [execute, run, root.1], root.2.1⟩
  | error err =>
    obtain ⟨z, hz, p, he⟩ := guardList_nonzero_factor orderedGuards
      (fun z hz => noZero z ((allGuards z).mp hz)) run
    exact Or.inl ⟨z, (allGuards z).mp hz, p, by rw [execute, run, he]⟩

end RawLedger
end GuardedPublicDependency

#print axioms GuardedPublicDependency.guardUnit_zero_iff
#print axioms GuardedPublicDependency.guardList_nonzero_factor
#print axioms GuardedPublicDependency.RawField.prepared
#print axioms GuardedPublicDependency.RawField.usable
#print axioms GuardedPublicDependency.RawLedger.no_zero_guards
#print axioms GuardedPublicDependency.RawLedger.certified_or_factor
#print axioms GuardedPublicDependency.RawLedger.execute_certified
