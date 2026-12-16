module

public import PublicRootSearch
public import RowComposition
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. From the numerical parity columns to the bounded public
square search and its checked modular answer, across arbitrary fields. -/
open Polynomial NumberField
open scoped NumberField Classical BigOperators
namespace PublicComplete

/-- The public field, its signed occurrences, and their actual evaluations.
The modular units here describe a continuing row after its gcd guards. -/
structure Problem (N : ℕ) (K : Type*) [Field K] [NumberField K] (ι J : Type*) where
  I : Finset ι
  beta : 𝓞 K
  f : ℤ[X]
  base : ℤ[X]
  G : ℤ[X]
  c : ℤ[X]
  A : ℤ
  a : ι → ℤ
  b : ι → ℤ
  pos : ι → Bool
  m : ι → ℕ
  r : ZMod N
  Au : (ZMod N)ˣ
  x : ι → (ZMod N)ˣ
  keep : ℕ → Prop
  probes : J → SignedCertificates.Probe f

variable {N : ℕ} {K : Type*} [Field K] [NumberField K] {ι J : Type*}
variable (P : Problem N K ι J)

noncomputable abbrev Problem.g := minpoly ℤ P.beta
noncomputable def Problem.hg : P.g.Monic := minpoly.monic P.beta.isIntegral
noncomputable abbrev Problem.point := (P.A : ZMod N)*P.r
noncomputable abbrev Problem.U := SignedCertificates.side P.I P.A P.a P.b P.pos P.m
noncomputable abbrev Problem.V := SignedCertificates.side P.I P.A P.a P.b (fun i => !P.pos i) P.m
noncomputable abbrev Problem.tot := SignedCertificates.total P.I P.A P.a P.b P.m

/-- Conditions on the setup and public columns, with an event on the probe
tuple that separates supported classes. No field-square witness is an input. -/
structure Valid : Prop where
  odd : (P.A : ZMod 2) = 1
  au : (P.Au : ZMod N) = P.A
  atomUnits : ∀ i ∈ P.I, (P.x i : ZMod N) = (P.a i : ZMod N) - (P.b i : ZMod N)*P.r
  gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K P.beta} = ⊤
  degF : P.f.natDegree = P.g.natDegree
  degree : 2 ≤ P.g.natDegree
  perturbed : P.f = P.base + 2*P.G*P.c
  leading : P.f.leadingCoeff = P.A
  binary : Irreducible (BinaryFieldTargets.bin P.base)
  scaled : P.f.scaleRoots P.A = C P.A * P.g
  primitive : ∀ i ∈ P.I, IsCoprime (P.a i) (P.b i)
  denom : ∀ i ∈ P.I, P.b i ≠ 0
  norm : ∀ i ∈ P.I, (P.f.scaleRoots (P.b i)).eval (P.a i) ≠ 0
  root : aeval P.point P.g = 0
  derivativeUnit : IsUnit (aeval P.point (derivative P.g))
  ideals : ∀ (p : ℕ) [Fact p.Prime], PublicIdealParity.goodPrime P.g P.A p → P.keep p →
    ∀ r : ZMod p, Even (∑ i ∈ P.I, if IdealLabels.slopeLabel (P.a i) (P.b i) r then
      (((P.f.scaleRoots (P.b i)).eval (P.a i)).natAbs.factorization p) * P.m i else 0)
  usable : SignedCertificates.Usable P.beta P.f P.A P.keep P.probes
  probeA : ∀ j, (P.A : ZMod (P.probes j).p) ≠ 0
  probeUnits : ∀ j i, i ∈ P.I → (P.a i : ZMod (P.probes j).p) -
    (P.b i : ZMod (P.probes j).p)*(P.probes j).r ≠ 0
  probeParity : ∀ j, Even (∑ i ∈ P.I, if (P.probes j).symbol
    ((P.a i : ZMod (P.probes j).p)-(P.b i : ZMod (P.probes j).p)*(P.probes j).r) = -1
    then P.m i else 0)

noncomputable def answer : Option (ZMod N) :=
  (PublicRootSearch.recover P.hg P.tot).map fun s =>
    (aeval P.point (PublicRootSearch.reduced P.hg s)) *
      (aeval P.point (derivative P.g))⁻¹ * (aeval P.point P.V)⁻¹

def fieldValue : (ZMod N)ˣ :=
  ∏ i ∈ P.I, P.x i ^ (if P.pos i then (P.m i : ℤ) else -(P.m i : ℤ))

theorem oneField [Nontrivial (ZMod N)] (h : Valid P) :
    (∃ z, answer P = some z ∧ z^2 = (fieldValue P : ZMod N)) ∧
    (PublicRootSearch.candidates P.hg P.tot).length ≤ 8^P.g.natDegree := by
  classical
  refine ⟨?_,PublicRootSearch.candidateCount _ _⟩
  have odd : (P.A : ZMod 2) ≠ 0 := h.odd.trans_ne one_ne_zero
  have hA : P.A ≠ 0 := fun h0 => by apply odd; rw [h0]; norm_num
  have ir : Irreducible (BinaryFieldTargets.bin P.g) := by
    rw [BinaryFieldTargets.fieldReduction P.base P.G P.c P.f P.g P.A h.perturbed h.leading h.odd h.scaled]
    exact h.binary
  letI : Fact (Irreducible (BinaryFieldTargets.bin P.g)) := ⟨ir⟩
  have deg : P.g.natDegree = (P.g.natDegree-1)+1 := by have := h.degree; omega
  have sideUnit (pos : ι → Bool) : IsUnit (aeval P.point (SignedCertificates.side P.I P.A P.a P.b pos P.m)) := by
    rw [RowComposition.sideAtInput _ _ _ _ pos _ _ P.Au P.x h.au h.atomUnits]
    exact Units.isUnit _
  have uv : P.U * P.V = P.tot := SignedCertificates.sides _ _ _ _ _ _
  obtain ⟨p,hp,_⟩ := SignedCertificates.selected P.I P.beta P.f P.A P.a P.b P.pos P.m
    (P.g.natDegree-1) hA h.gen (h.degF.trans deg) deg h.scaled h.primitive h.denom h.norm
    P.keep h.ideals P.probes h.usable h.probeA h.probeUnits h.probeParity N P.point h.root
    h.derivativeUnit (sideUnit _) (sideUnit _)
  change P.g ∣ p^2 - (derivative P.g)^2 * P.U * P.V at hp
  rw [mul_assoc, uv] at hp
  have sq : (AdjoinRoot.mk P.g p)^2 = PublicRootSearch.target P.hg P.tot := by
    rw [← map_pow]
    exact AdjoinRoot.mk_eq_mk.mpr hp
  have binaryUnit := BinaryFieldTargets.unitTarget P.I P.hg ir h.degree P.A P.a P.b P.m odd h.primitive
  obtain ⟨s,found,hs⟩ := PublicRootSearch.succeeds P.hg h.degree P.tot ⟨_,sq⟩ binaryUnit
  let q := PublicRootSearch.reduced P.hg s
  have mkq : AdjoinRoot.mk P.g q=s := AdjoinRoot.mk_leftInverse _ _
  have cert : P.g ∣ q^2 - (derivative P.g)^2*P.tot := by
    apply AdjoinRoot.mk_eq_mk.mp
    rw [map_pow,mkq]; exact hs
  have eval := aeval_eq_zero_of_dvd_aeval_eq_zero cert h.root
  simp only [map_sub, map_pow, map_mul, sub_eq_zero] at eval
  rw [← uv, map_mul] at eval
  let w := aeval P.point q
  let d := aeval P.point (derivative P.g)
  let v := aeval P.point P.V
  let u := aeval P.point P.U
  change w^2 = d^2 * (u*v) at eval
  have du : d*d⁻¹=1 := ZMod.mul_inv_of_unit _ h.derivativeUnit
  have vu : v*v⁻¹=1 := ZMod.mul_inv_of_unit _ (sideUnit _)
  refine ⟨w*d⁻¹*v⁻¹,?_,?_⟩
  · simp only [answer, found, Option.map_some]; rfl
  · calc
      _ = w^2*(d⁻¹)^2*(v⁻¹)^2 := by ring
      _ = (d*d⁻¹)^2*(v*v⁻¹)*(u*v⁻¹) := by rw [eval]; ring
      _ = u*v⁻¹ := by rw [du,vu]; ring
      _ = (fieldValue P : ZMod N) := RowComposition.evaluatedRatio _ _ _ _ _ _ _ P.Au P.x h.au h.atomUnits

/-- A nonzero residue failing a modular unit guard gives an explicit proper gcd. -/
theorem guard {N : ℕ} [NeZero N] (z : ZMod N) (nz : z ≠ 0) (nonunit : ¬ IsUnit z) :
    let d := z.val.gcd N
    d ∣ N ∧ 1 < d ∧ d < N := by
  intro d
  have nc : ¬z.val.Coprime N := by
    intro h; apply nonunit; rw [← ZMod.natCast_zmod_val z]; exact (ZMod.isUnit_iff_coprime _ _).mpr h
  have hpos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne N))
  have dne : d ≠ 1 := nc
  have zv : 0 < z.val := by
    by_contra! e; have zz : z.val=0 := Nat.eq_zero_of_le_zero e
    apply nz; rw [← ZMod.natCast_zmod_val z,zz]; simp
  exact ⟨Nat.gcd_dvd_right _ _,by omega,(Nat.le_of_dvd zv (Nat.gcd_dvd_left _ _)).trans_lt (ZMod.val_lt _)⟩


theorem recordExponent (k : ℤ) :
    (if decide (0≤k) then (k.natAbs:ℤ) else -(k.natAbs:ℤ))=k := by
  by_cases h : 0≤k
  · simp [h,abs_of_nonneg h]
  · simp [h,abs_of_neg (lt_of_not_ge h)]

/-- Fields may have different degrees, rings of integers, occurrence indices
and probe sets. The result multiplies the candidate actually returned by each
bounded search. Marking and parity determine which rows enter `selected`. -/
theorem reconstruct [Nontrivial (ZMod N)] {F R B : Type*}
    (fields : Finset F) (selected : Finset R) (base : Finset B)
    (Kf : F → Type*) [∀ j, Field (Kf j)] [∀ j, NumberField (Kf j)]
    (Atom Probe : F → Type*) (p : (j : F) → Problem N (Kf j) (Atom j) (Probe j))
    (value : R → (ZMod N)ˣ) (rat : B → (ZMod N)ˣ) (er : R → B → ℤ)
    (ea : (k : R) → (j : F) → Atom j → ℤ)
    (rows : ∀ k ∈ selected, value k = (∏ v ∈ base, rat v ^ er k v) *
      ∏ j ∈ fields, ∏ i ∈ (p j).I, (p j).x i ^ ea k j i)
    (parity : ∀ v ∈ base, Even (∑ k ∈ selected, er k v))
    (record : ∀ j ∈ fields, ∀ i ∈ (p j).I, (∑ k ∈ selected, ea k j i) =
      if (p j).pos i then ((p j).m i : ℤ) else -((p j).m i : ℤ))
    (valid : ∀ j ∈ fields, Valid (p j)) :
    let rational := (∏ v ∈ base, rat v^((∑ k ∈ selected, er k v)/2))
    let z := (rational : ZMod N) * ∏ j ∈ fields, (answer (p j)).getD 0
    z^2 = ((∏ k ∈ selected, value k : (ZMod N)ˣ) : ZMod N) ∧
    ∀ j ∈ fields, (answer (p j)).isSome ∧
      (PublicRootSearch.candidates (p j).hg (p j).tot).length ≤ 8^(p j).g.natDegree := by
  intro rational z
  have hv (j) (hj : j ∈ fields) := oneField (p j) (valid j hj)
  have hx (j) (hj : j ∈ fields) : ((answer (p j)).getD 0)^2 = (fieldValue (p j) : ZMod N) := by
    obtain ⟨w,hw,sw⟩ := (hv j hj).1
    simpa [hw] using sw
  have hr : rational^2 = ∏ v ∈ base, rat v^(∑ k ∈ selected, er k v) :=
    RowComposition.rationalRoot base rat _ parity
  have composition := RowComposition.rowProduct selected base fields (fun j => (p j).I) value rat
    (fun j => (p j).x) er ea rows
  have powers (j) (hj : j ∈ fields) :
      (∏ i ∈ (p j).I, (p j).x i^(∑ k ∈ selected, ea k j i)) = fieldValue (p j) :=
    Finset.prod_congr rfl fun i hi => by rw [record j hj i hi]
  rw [Finset.prod_congr rfl powers] at composition
  constructor
  · change ((rational : ZMod N)*(∏ j ∈ fields,(answer (p j)).getD 0))^2 = _
    rw [mul_pow, ← Finset.prod_pow, Finset.prod_congr rfl hx, ← Units.val_pow_eq_pow_val, hr,
      composition, Units.val_mul]
    simp only [Units.coe_prod]
  · intro j hj
    obtain ⟨w,hw,_⟩ := (hv j hj).1
    exact ⟨by simp [hw], (hv j hj).2⟩

end PublicComplete
#print axioms PublicComplete.oneField
#print axioms PublicComplete.guard
#print axioms PublicComplete.reconstruct
