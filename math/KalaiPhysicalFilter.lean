module

public import KalaiProposalNormalization
public import KalaiExactCoin

@[expose] public section

/-! Astra 6.2. The actual post-CRT arithmetic filter and its canonical
class output law under the indexed Kalai proposal. -/

namespace KalaiPhysicalFilter
open KalaiAcceptedIdeal KalaiRootCRT KalaiClassLaw
open scoped BigOperators

/-- Check the printed centred pair, computing its third coefficient by
integer division. Keep proof-carrying data only when all guards succeed. -/
def executePair (D : ℤ) (a : ℕ) (r : ℤ) : Option (Accepted D) :=
  if ha : 0 < a then
    let c := (r ^ 2 - D) / (a : ℤ)
    if h : -(a : ℤ) < 2 * r ∧ 2 * r ≤ (a : ℤ) ∧
        (a : ℤ) * c = r ^ 2 - D ∧ (a : ℤ) ≤ c ∧
        ((a : ℤ) = c → 0 ≤ r) ∧
        Nat.gcd (Nat.gcd a (2 * r).natAbs) c.natAbs = 1 then
      some ⟨a, r, c, ha, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2⟩
    else none
  else none

/-- The physical root is the modular CRT result; centring uses the half-open
representative with positive tie. -/
def execute (D : ℤ) (a : ℕ) (w : ZMod a) : Option (Accepted D) :=
  executePair D a w.valMinAbs

theorem third (D : ℤ) (x : Accepted D) :
    (x.r ^ 2 - D) / (x.a : ℤ) = x.c := by
  rw [← x.equation, mul_comm, Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr x.positive.ne')]

theorem executePair_self (D : ℤ) (x : Accepted D) :
    executePair D x.a x.r = some x := by
  have h := third D x
  have hg : -(x.a : ℤ) < 2 * x.r ∧ 2 * x.r ≤ (x.a : ℤ) ∧
      (x.a : ℤ) * x.c = x.r ^ 2 - D ∧ (x.a : ℤ) ≤ x.c ∧
      ((x.a : ℤ) = x.c → 0 ≤ x.r) ∧
      Nat.gcd (Nat.gcd x.a (2 * x.r).natAbs) x.c.natAbs = 1 :=
    ⟨x.lower, x.upper, x.equation, x.reduced, x.boundary, x.primitive⟩
  unfold executePair
  rw [dif_pos x.positive]
  dsimp only
  split_ifs with hs
  · congr 1
    exact Accepted.ext rfl rfl h
  · exact (hs (by rwa [h])).elim

theorem executePair_fields {D : ℤ} {a : ℕ} {r : ℤ} {x : Accepted D}
    (h : executePair D a r = some x) : a = x.a ∧ r = x.r := by
  by_cases ha : 0 < a
  · rw [executePair, dif_pos ha] at h
    dsimp only at h
    split_ifs at h
    · have he := Option.some.inj h
      exact ⟨congrArg Accepted.a he, congrArg Accepted.r he⟩
  · simp [executePair, ha] at h

theorem executePair_exact {D : ℤ} {a : ℕ} {r : ℤ} {x : Accepted D} :
    executePair D a r = some x ↔ a = x.a ∧ r = x.r := by
  refine ⟨executePair_fields, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact executePair_self D x

theorem execute_exact {D : ℤ} {a : ℕ} {w : ZMod a} {x : Accepted D} :
    execute D a w = some x ↔ a = x.a ∧ w.valMinAbs = x.r :=
  executePair_exact

/-- Join two actual local roots. The CRT inverse computes its integer
representative using the extended gcd in 'Nat.chineseRemainder'. -/
def joinLocal {D : ℤ} {a b : ℕ} (cop : a.Coprime b)
    (x : ModularRoot D a) (y : ModularRoot D b) : ModularRoot D (a * b) :=
  (combine D cop).symm (x, y)

theorem joinLocal_split {D : ℤ} {a b : ℕ} (cop : a.Coprime b)
    (x : ModularRoot D a) (y : ModularRoot D b) :
    combine D cop (joinLocal cop x y) = (x, y) :=
  Equiv.apply_symm_apply _ _

def LocalRoots (D : ℤ) : List ℕ → Type
  | [] => Unit
  | a :: rest => ModularRoot D a × LocalRoots D rest

/-- Right-nested product, matching the actual CRT merge order. -/
def modulus : List ℕ → ℕ
  | [] => 1
  | a :: rest => a * modulus rest

@[simp] theorem modulus_eq_prod (ms : List ℕ) : modulus ms = ms.prod := by
  induction ms with
  | nil => rfl
  | cons a ms ih => simp [modulus, ih]

def CoprimeChain : List ℕ → Prop
  | [] => True
  | a :: rest => a.Coprime (modulus rest) ∧ CoprimeChain rest

/-- Merge all the local choices, successively applying the existing
extended-gcd CRT. The empty product is the unique residue modulo one. -/
def joinAll (D : ℤ) :
    (ms : List ℕ) → CoprimeChain ms → LocalRoots D ms → ModularRoot D (modulus ms)
  | [], _, _ => ⟨0, by change (0 : ZMod 1) ^ 2 = (D : ZMod 1); exact Subsingleton.elim _ _⟩
  | _ :: rest, cop, xs => joinLocal cop.1 xs.1 (joinAll D rest cop.2 xs.2)

theorem joinAll_bijective (D : ℤ) (ms : List ℕ) (cop : CoprimeChain ms) :
    Function.Bijective (joinAll D ms cop) := by
  induction ms with
  | nil =>
    refine ⟨fun x y _ => by cases x; cases y; rfl, fun y => ⟨(), ?_⟩⟩
    apply Subtype.ext
    change (_ : ZMod 1) = _
    exact Subsingleton.elim _ _
  | cons a ms ih =>
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h := congrArg (combine D cop.1) hxy
      change combine D cop.1 (joinLocal cop.1 x.1 (joinAll D ms cop.2 x.2)) =
        combine D cop.1 (joinLocal cop.1 y.1 (joinAll D ms cop.2 y.2)) at h
      simp only [joinLocal_split, Prod.mk.injEq] at h
      exact Prod.ext h.1 ((ih cop.2).1 h.2)
    · intro w
      let xy := combine D cop.1 w
      obtain ⟨ys, hys⟩ := (ih cop.2).2 xy.2
      refine ⟨(xy.1, ys), ?_⟩
      change joinLocal cop.1 xy.1 (joinAll D ms cop.2 ys) = w
      rw [hys]
      exact Equiv.symm_apply_apply _ _

/-- The post-CRT branch of one physical proposal, using the fixed-block
coin code. A false or absent coin result never enters the pair filter.
The counts are the arithmetic values supplied by the proposal stage. -/
def runThinned {D : ℤ} {a : ℕ} (s t fuel : ℕ) (bits : List Bool)
    (w : ModularRoot D a) : Option (Accepted D) :=
  match (KalaiExactCoin.execute s t fuel bits).value with
  | some true => execute D a w.val
  | _ => none

theorem runThinned_history {D : ℤ} {a : ℕ} (s t : ℕ)
    (rejected : List (KalaiExactCoin.Word (Nat.clog 2 t)))
    (h : ∀ w ∈ rejected, t ≤ KalaiExactCoin.value (Nat.clog 2 t) w)
    (z : KalaiExactCoin.Word (Nat.clog 2 t))
    (hz : KalaiExactCoin.value (Nat.clog 2 t) z < t)
    (tail : List Bool) (fuel : ℕ) (w : ModularRoot D a) :
    runThinned s t (rejected.length + 1 + fuel)
      (KalaiExactCoin.encodeBlocks (Nat.clog 2 t) rejected ++
        KalaiExactCoin.encode (Nat.clog 2 t) z ++ tail) w =
      if KalaiExactCoin.value (Nat.clog 2 t) z < s then execute D a w.val else none := by
  unfold runThinned
  rw [KalaiExactCoin.execute_history s t rejected h z hz tail fuel]
  by_cases hz' : KalaiExactCoin.value (Nat.clog 2 t) z < s <;> simp [hz']


abbrev Leading (N : ℕ) := ↥(Finset.Icc 1 (cap N))

theorem leading_pos {N : ℕ} (a : Leading N) : 0 < a.val :=
  (Finset.mem_Icc.mp a.property).1

theorem leading_le {N : ℕ} (a : Leading N) : a.val ≤ cap N :=
  (Finset.mem_Icc.mp a.property).2

instance leadingNeZero {N : ℕ} (a : Leading N) : NeZero a.val :=
  ⟨(leading_pos a).ne'⟩

/-- A physical leading coefficient and the CRT residue computed on it. -/
abbrev Residues (N : ℕ) := Σ a : Leading N, ModularRoot (disc N) a.val

noncomputable def residue_a {N : ℕ} (x : Reduced N) : Leading N :=
  ⟨x.a, Finset.mem_Icc.mpr ⟨x.positive, Nat.le_sqrt'.mpr x.leading_square_bound⟩⟩

noncomputable def residueCode {N : ℕ} (x : Reduced N) : Residues N := by
  letI : NeZero x.a := ⟨x.positive.ne'⟩
  exact ⟨residue_a x, (centered_equiv (disc N) x.a).symm
    ⟨x.r, x.lower, x.upper, x.divides⟩⟩

def runResidue {N : ℕ} (s : Residues N) : Option (Reduced N) :=
  execute (disc N) s.1.val s.2.val

theorem code_centered {N : ℕ} (x : Reduced N) :
    (residueCode x).2.val.valMinAbs = x.r := by
  letI : NeZero x.a := ⟨x.positive.ne'⟩
  let e := centered_equiv (disc N) x.a
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x.r, x.lower, x.upper, x.divides⟩)

theorem runResidue_exact {N : ℕ} (s : Residues N) (x : Reduced N) :
    runResidue s = some x ↔ s = residueCode x := by
  constructor
  · rintro h
    obtain ⟨a, w⟩ := s
    obtain ⟨ha, hr⟩ := execute_exact.mp h
    have hl : a = residue_a x := Subtype.ext ha
    subst a
    have hw : w = (residueCode x).2 := by
      letI : NeZero x.a := ⟨x.positive.ne'⟩
      apply (centered_equiv (disc N) x.a).injective
      apply Subtype.ext
      change w.val.valMinAbs = (residueCode x).2.val.valMinAbs
      rwa [code_centered]
    subst w
    rfl
  · rintro rfl
    exact execute_exact.mpr ⟨rfl, code_centered x⟩

/-- An accepted physical pair stays private only when its leading
coefficient is coprime to the input. The other output is its actual gcd. -/
def checkNorm {N : ℕ} (x : Reduced N) : Sum ℕ (Reduced N) :=
  if x.a.Coprime N then .inr x else .inl (x.a.gcd N)

theorem checkNorm_kept {N : ℕ} (x : Reduced N) :
    checkNorm x = .inr x ↔ x.a.Coprime N := by
  by_cases h : x.a.Coprime N
  · exact ⟨fun _ => h, fun _ => by simp [checkNorm, h]⟩
  · simp [checkNorm, h]

theorem checkNorm_proper {N : ℕ} (hN : 4 < N) (x : Reduced N) {d : ℕ}
    (h : checkNorm x = .inl d) :
    d = x.a.gcd N ∧ 1 < d ∧ d < N ∧ d ∣ N := by
  unfold checkNorm at h
  split_ifs at h with hu
  have hd : x.a.gcd N = d := Sum.inl.inj h
  rw [← hd]
  exact ⟨rfl, (KalaiClassSurjectivity.norm_unit_or_proper_divisor hN x).resolve_left hu⟩


noncomputable section
open scoped Classical
open KalaiDyadicProposal

noncomputable def localFintype (D : ℤ) :
    (ms : List ℕ) → (∀ a ∈ ms, 0 < a) → Fintype (LocalRoots D ms)
  | [], _ => inferInstanceAs (Fintype Unit)
  | a :: ms, pos =>
    letI : NeZero a := ⟨(pos a (List.mem_cons_self)).ne'⟩
    letI := localFintype D ms (fun b hb => pos b (List.mem_cons_of_mem _ hb))
    inferInstanceAs (Fintype (ModularRoot D a × LocalRoots D ms))

/-- Each local choice is uniform and independent. Thus the probability of
any tuple is the product of the inverse exact root counts. -/
def localChoiceWeight (D : ℤ) : List ℕ → ℝ
  | [] => 1
  | a :: ms => (count D a : ℝ)⁻¹ * localChoiceWeight D ms

theorem local_choice_weight (D : ℤ) (ms : List ℕ) (cop : CoprimeChain ms) :
    localChoiceWeight D ms = (count D (modulus ms) : ℝ)⁻¹ := by
  induction ms with
  | nil =>
    change 1 = (count D 1 : ℝ)⁻¹
    rw [count_one]
    simp
  | cons a ms ih =>
    change (count D a : ℝ)⁻¹ * localChoiceWeight D ms =
      (count D (a * modulus ms) : ℝ)⁻¹
    rw [ih cop.2, count_coprime D cop.1, Nat.cast_mul, mul_inv_rev, mul_comm]

def joinedMass {D : ℤ} (ms : List ℕ) (cop : CoprimeChain ms)
    (pos : ∀ a ∈ ms, 0 < a) (w : ModularRoot D (modulus ms)) : ℝ := by
  letI := localFintype D ms pos
  exact ∑ s : LocalRoots D ms, if joinAll D ms cop s = w then localChoiceWeight D ms else 0

/-- The executable extended-gcd CRT maps the independent local law to the
uniform law on the actual roots fed to the centred filter. -/
theorem joined_mass {D : ℤ} (ms : List ℕ) (cop : CoprimeChain ms)
    (pos : ∀ a ∈ ms, 0 < a) (w : ModularRoot D (modulus ms)) :
    joinedMass ms cop pos w = 1 / (count D (modulus ms) : ℝ) := by
  obtain ⟨s, rfl⟩ := (joinAll_bijective D ms cop).2 w
  simp only [joinedMass, (joinAll_bijective D ms cop).1.eq_iff,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, local_choice_weight D ms cop, one_div]


/-- The mass of a physical CRT result in one proposal. The coefficient
weight is summed over the real indexed rectangles by 'coefficientMass';
the two remaining factors are the root-count coin and the uniform CRT
root from the printed sampler. -/
def residueMass {N K : ℕ} (hK : cap N ≤ 2 ^ K) (s : Residues N) : ℝ :=
  rootMass K s.1.val (count (disc N) s.1.val) ((leading_le s.1).trans hK)

/-- Pack the actual CRT residue of a factored coefficient respecting the
printed leading-coefficient cap. -/
def residueOfLocal {N : ℕ} {ms : List ℕ} (lo : 0 < modulus ms)
    (hi : modulus ms ≤ cap N) (w : ModularRoot (disc N) (modulus ms)) : Residues N :=
  ⟨⟨modulus ms, Finset.mem_Icc.mpr ⟨lo, hi⟩⟩, w⟩

/-- The term for each possible number of invalid thinning blocks in the
real bit coin, followed by the independent local choices and executable
CRT, sums to the physical residue probability. The two computed coin
parameters here are the exact global root count and the printed envelope. -/
theorem proposal_root_after_coin {N K : ℕ} (hK : cap N ≤ 2 ^ K)
    (ms : List ℕ) (cop : CoprimeChain ms) (pos : ∀ a ∈ ms, 0 < a)
    (lo : 0 < modulus ms) (hi : modulus ms ≤ cap N)
    (w : ModularRoot (disc N) (modulus ms)) :
    let s := count (disc N) (modulus ms)
    let t := 4 * KalaiDyadicProposal.multiplicity (modulus ms)
    HasSum (fun n : ℕ =>
        coefficientMass K (modulus ms) (hi.trans hK) *
          (KalaiExactCoin.reject t ^ n * ((s : ℝ) / (KalaiExactCoin.block t : ℝ))) *
          joinedMass ms cop pos w)
      (residueMass hK (residueOfLocal lo hi w)) := by
  dsimp only
  have hcoin := KalaiExactCoin.exact_thinning (disc N) (modulus ms) lo
  dsimp only at hcoin
  have h := (hcoin.mul_left (coefficientMass K (modulus ms) (hi.trans hK))).mul_right
    (joinedMass ms cop pos w)
  simpa only [joined_mass, residueMass, residueOfLocal, rootMass, Nat.cast_mul, Nat.cast_ofNat] using h


def physicalPairMass {N K : ℕ} (hK : cap N ≤ 2 ^ K) (x : Reduced N) : ℝ :=
  ∑ s : Residues N, if runResidue s = some x then residueMass hK s else 0

theorem physical_pair_mass {N K : ℕ} (hK : cap N ≤ 2 ^ K) (x : Reduced N) :
    physicalPairMass hK x = pairMass K hK x := by
  simp only [physicalPairMass, runResidue_exact, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

def physicalClassMass {N K : ℕ} [IsDomain (Zsqrtd (disc N))]
    (hK : cap N ≤ 2 ^ K) (C : ClassGroup (Zsqrtd (disc N))) : ℝ :=
  ∑ x : Reduced N, if x.classOf = C then physicalPairMass hK x else 0

theorem physical_class_mass {N K : ℕ} [IsDomain (Zsqrtd (disc N))]
    (hK : cap N ≤ 2 ^ K) (C : ClassGroup (Zsqrtd (disc N))) :
    physicalClassMass hK C = classMass K hK C := by
  simp only [physicalClassMass, classMass, physical_pair_mass]

def physicalAcceptMass {N K : ℕ} (hK : cap N ≤ 2 ^ K) : ℝ :=
  ∑ x : Reduced N, physicalPairMass hK x

theorem physical_accept_mass {N K : ℕ} (hK : cap N ≤ 2 ^ K) :
    physicalAcceptMass hK = proposalSuccess K hK := by
  simp only [physicalAcceptMass, proposalSuccess, physical_pair_mass]

/-- First accepted CRT result and executable reduction filter, normalized over
the geometrically many previous rejections. -/
theorem completed_physical_pair {N K : ℕ} (hN : 0 < N) (hK : cap N ≤ 2 ^ K)
    (x : Reduced N) :
    HasSum (fun t : ℕ => (1 - physicalAcceptMass hK) ^ t * physicalPairMass hK x)
      (1 / (Fintype.card (Reduced N) : ℝ)) := by
  rw [physical_accept_mass, physical_pair_mass]
  exact KalaiProposalNormalization.eventual_pair_mass hN hK x

/-- The same law on the ideal class represented by the returned pair. -/
theorem completed_physical_class {N K : ℕ} [IsDomain (Zsqrtd (disc N))]
    (hN : 0 < N) (hK : cap N ≤ 2 ^ K) (C : ClassGroup (Zsqrtd (disc N))) :
    HasSum (fun t : ℕ => (1 - physicalAcceptMass hK) ^ t * physicalClassMass hK C)
      (1 / (Fintype.card (Reduced N) : ℝ)) := by
  rw [physical_accept_mass, physical_class_mass]
  obtain ⟨hp, hP⟩ := KalaiProposalNormalization.proposal_probability N K hN hK
  have h := KalaiSamplerCost.outer_repeat_cost _ (classMass K hK C) hp hP
  rwa [completed_class_mass hN hK (KalaiRootBound.class_root_bound N) C] at h

end

theorem class_card {N : ℕ} [IsDomain (Zsqrtd (disc N))] (hN : 0 < N) :
    Nat.card (ClassGroup (Zsqrtd (disc N))) = Fintype.card (Reduced N) := by
  have hD : disc N < 0 := neg_lt_zero.mpr (mul_pos (by decide) (Int.natCast_pos.mpr hN))
  rw [Nat.card_congr (KalaiClassSurjectivity.reduced_classes hD).symm,
    Nat.card_eq_fintype_card]

theorem uniform_completed_class {N K : ℕ} [IsDomain (Zsqrtd (disc N))]
    (hN : 0 < N) (hK : cap N ≤ 2 ^ K) (C : ClassGroup (Zsqrtd (disc N))) :
    HasSum (fun t : ℕ => (1 - physicalAcceptMass hK) ^ t * physicalClassMass hK C)
      (1 / (Nat.card (ClassGroup (Zsqrtd (disc N))) : ℝ)) := by
  rw [class_card hN]
  exact completed_physical_class hN hK C


private def exampleSummary {D : ℤ} (x : Accepted D) : ℕ × ℤ × ℤ := (x.a, x.r, x.c)

private def exampleRoot : ModularRoot (-105) 6 :=
  joinAll (-105) [2, 3] ⟨by decide, ⟨by decide, True.intro⟩⟩
    (⟨1, by decide⟩, (⟨0, by decide⟩, ()))

-- N=35: use the positive half-open tie at a=6 and the positive sign
-- on the a=c boundary at a=11. N=245: reject a ramified imprimitive pair.
example : (runThinned 1 16 1 [false, false, false, false] exampleRoot).map exampleSummary =
    some (6, 3, 19) := by decide +kernel
example : (runThinned 1 16 1 [true, false, false, false] exampleRoot).map exampleSummary =
    none := by decide
example : (execute (-105) 11 (4 : ZMod 11)).map exampleSummary = some (11, 4, 11) := by decide
example : (execute (-105) 11 (7 : ZMod 11)).map exampleSummary = none := by decide
example : (execute (-735) 7 (0 : ZMod 7)).map exampleSummary = none := by decide


end KalaiPhysicalFilter

#print axioms KalaiPhysicalFilter.executePair_exact
#print axioms KalaiPhysicalFilter.joinAll_bijective
#print axioms KalaiPhysicalFilter.runThinned_history
#print axioms KalaiPhysicalFilter.runResidue_exact
#print axioms KalaiPhysicalFilter.joined_mass
#print axioms KalaiPhysicalFilter.proposal_root_after_coin
#print axioms KalaiPhysicalFilter.checkNorm_proper
#print axioms KalaiPhysicalFilter.completed_physical_pair
#print axioms KalaiPhysicalFilter.uniform_completed_class
