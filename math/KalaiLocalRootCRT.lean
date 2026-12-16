module

public import KalaiLocalRootProgram

@[expose] public section

/-! Astra 6.2. Execute the root phase of the class sampler from carried
prime powers through counts, exact thinning, local indices, CRT and
the canonical pair filter. -/

namespace KalaiLocalRootCRT
open KalaiLocalRootProgram KalaiPhysicalFilter KalaiRootCRT KalaiFactoredBits
open KalaiDyadicProposal

structure PrimePower where
  p : ℕ
  e : ℕ
  prime : p.Prime

def moduli : List PrimePower → List ℕ
  | [] => []
  | f :: fs => f.p ^ f.e :: moduli fs

theorem moduli_positive (fs : List PrimePower) : ∀ q ∈ moduli fs, 0 < q := by
  induction fs with
  | nil => simp [moduli]
  | cons f fs ih =>
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact pow_pos f.prime.pos _
    · exact ih _ h

theorem modulus_positive (fs : List PrimePower) : 0 < modulus (moduli fs) := by
  induction fs with
  | nil => decide
  | cons f fs ih => exact Nat.mul_pos (pow_pos f.prime.pos _) ih

def carriedWeight : List PrimePower → ℕ
  | [] => 1
  | f :: fs => KalaiPrimePowerRoots.weight f.p f.e * carriedWeight fs

/-- The coin envelope is computed from the carried factorization
without enumerating square divisors. -/
theorem carried_weight (fs : List PrimePower) (cop : CoprimeChain (moduli fs)) :
    carriedWeight fs = KalaiDyadicProposal.multiplicity (modulus (moduli fs)) := by
  induction fs with
  | nil =>
    change 1 = KalaiDyadicProposal.multiplicity 1
    simpa only [pow_zero, KalaiPrimePowerRoots.weight] using
      (KalaiRootBound.prime_power_weight_exact Nat.prime_two 0).symm
  | cons f fs ih =>
    change KalaiPrimePowerRoots.weight f.p f.e * carriedWeight fs =
      KalaiDyadicProposal.multiplicity (f.p ^ f.e * modulus (moduli fs))
    rw [ih cop.2, KalaiRootBound.coprime_weight_exact (pow_pos f.prime.pos _)
      (modulus_positive fs) cop.1, KalaiRootBound.prime_power_weight_exact f.prime]

def Tables (D : ℤ) : List ℕ → Type
  | [] => Unit
  | q :: ms => Code D q × Tables D ms

/-- Build the local descriptions first, consuming exactly the relevant
nonresidue searches. The local root indices remain unread. -/
def prepareAll (D : ℤ) (blocks trials : ℕ) :
    (fs : List PrimePower) → List Bool → Option (Tables D (moduli fs)) × List Bool
  | [], bits => (some (), bits)
  | f :: fs, bits =>
    letI : Fact f.p.Prime := ⟨f.prime⟩
    let r := prepare f.p D f.e blocks trials bits
    match r.1 with
    | none => (none, r.2)
    | some c =>
      let tail := prepareAll D blocks trials fs r.2
      (tail.1.map fun cs => (c, cs), tail.2)

def sizeProduct (D : ℤ) : (ms : List ℕ) → Tables D ms → ℕ
  | [], _ => 1
  | _ :: ms, cs => cs.1.size * sizeProduct D ms cs.2

theorem size_product (D : ℤ) (ms : List ℕ) (cop : CoprimeChain ms) (tables : Tables D ms) :
    sizeProduct D ms tables = count D (modulus ms) := by
  induction ms with
  | nil => exact (count_one D).symm
  | cons q ms ih =>
    change tables.1.size * sizeProduct D ms tables.2 = count D (q * modulus ms)
    rw [count_coprime D cop.1, ih cop.2 tables.2, tables.1.size_eq_count]

/-- Choose independently from each prepared table by a fresh binary
rejection draw. A count zero cannot supply an index. -/
def chooseAll {D : ℤ} (blocks : ℕ) :
    (ms : List ℕ) → Tables D ms → List Bool → Option (LocalRoots D ms) × List Bool
  | [], _, bits => (some (), bits)
  | _ :: ms, cs, bits =>
    let r := readIndex cs.1.size blocks bits
    match r.value with
    | none => (none, r.remaining)
    | some i =>
      if hi : i < cs.1.size then
        let tail := chooseAll blocks ms cs.2 r.remaining
        (tail.1.map fun rs => (cs.1.pick ⟨i, hi⟩, rs), tail.2)
      else (none, r.remaining)

inductive ChoiceTrace {D : ℤ} (blocks : ℕ) :
    {ms : List ℕ} → Tables D ms → LocalRoots D ms → List Bool → List Bool → Prop
  | nil (bits : List Bool) : ChoiceTrace blocks (ms := []) () () bits bits
  | cons {q : ℕ} {ms : List ℕ} {c : Code D q} {cs : Tables D ms}
      {i : Fin c.size} {rs : LocalRoots D ms} {bits cursor tail : List Bool} {charge : ℕ} :
    readIndex c.size blocks bits = ⟨some i.val, cursor, charge⟩ →
    ChoiceTrace blocks cs rs cursor tail →
    ChoiceTrace blocks (ms := q :: ms) (c, cs) (c.pick i, rs) bits tail

theorem choose_trace {D : ℤ} {ms : List ℕ} {blocks : ℕ} {tables : Tables D ms}
    {rs : LocalRoots D ms} {bits tail : List Bool} (trace : ChoiceTrace blocks tables rs bits tail) :
    chooseAll blocks ms tables bits = (some rs, tail) := by
  induction trace with
  | nil => rfl
  | @cons q ms c cs i rs bits cursor tail charge hr _ ih =>
    simp [chooseAll, hr, i.isLt, ih] <;> rfl

/-- One actual table has a unique code for each root, and the executable
uniform index reader gives that root exactly reciprocal count. -/
theorem table_index_mass {D : ℤ} {q : ℕ} (c : Code D q) (w : ModularRoot D q) :
    (∃! i, c.pick i = w) ∧
    HasSum (fun k : ℕ => KalaiExactCoin.reject c.size ^ k *
      (1 / (KalaiExactCoin.block c.size : ℝ))) (1 / (count D q : ℝ)) := by
  obtain ⟨i, hi⟩ := c.exactPick.2 w
  refine ⟨⟨i, hi, fun j hj => c.exactPick.1 (hj.trans hi.symm)⟩, ?_⟩
  rw [← c.size_eq_count]
  exact (index_atom c.size (Nat.zero_le i.val |>.trans_lt i.isLt) i.val i.isLt).2

/-- The printed phase after a factored coefficient proposal: check its
cap, prepare counts, thin, choose the local indices, run CRT and apply
the arithmetic canonical-pair tests. -/
def run (N : ℕ) (fs : List PrimePower) (cop : CoprimeChain (moduli fs))
    (blocks trials : ℕ) (bits : List Bool) : Option (KalaiClassLaw.Reduced N) × List Bool :=
  let D := KalaiClassLaw.disc N
  let a := modulus (moduli fs)
  if a ≤ KalaiClassLaw.cap N then
    let prepared := prepareAll D blocks trials fs bits
    match prepared.1 with
    | none => (none, prepared.2)
    | some tables =>
      let coin := KalaiExactCoin.execute (sizeProduct D (moduli fs) tables)
        (4 * carriedWeight fs) blocks prepared.2
      match coin.value with
      | some true =>
        let choice := chooseAll blocks (moduli fs) tables coin.remaining
        (choice.1.bind fun rs => execute D a (joinAll D (moduli fs) cop rs).val, choice.2)
      | _ => (none, coin.remaining)
  else (none, bits)

/-- Exact bit traces for the count, coin and local choice stages enter
the same physical residue filter as the verified proposal law. -/
theorem run_trace (N : ℕ) (fs : List PrimePower) (cop : CoprimeChain (moduli fs))
    (blocks trials : ℕ) (bits afterSearch afterCoin tail : List Bool)
    (hcap : modulus (moduli fs) ≤ KalaiClassLaw.cap N)
    {tables : Tables (KalaiClassLaw.disc N) (moduli fs)}
    (prep : prepareAll (KalaiClassLaw.disc N) blocks trials fs bits = (some tables, afterSearch))
    {charge : ℕ}
    (coin : KalaiExactCoin.execute (count (KalaiClassLaw.disc N) (modulus (moduli fs)))
      (4 * KalaiDyadicProposal.multiplicity (modulus (moduli fs))) blocks afterSearch =
        ⟨some true, afterCoin, charge⟩)
    {rs : LocalRoots (KalaiClassLaw.disc N) (moduli fs)}
    (choices : ChoiceTrace blocks tables rs afterCoin tail) :
    run N fs cop blocks trials bits =
      (runResidue (residueOfLocal (modulus_positive fs) hcap
        (joinAll (KalaiClassLaw.disc N) (moduli fs) cop rs)), tail) := by
  unfold run
  simp only [if_pos hcap, prep]
  rw [size_product _ _ cop, carried_weight fs cop, coin]
  rw [choose_trace choices]
  rfl

/-- Every physical tuple can be selected by the actual index reader
on a finite prefix, with arbitrary bits afterwards. -/
theorem choice_trace_exists {D : ℤ} (ms : List ℕ) (tables : Tables D ms) (rs : LocalRoots D ms)
    (blocks : ℕ) (hb : 0 < blocks) (tail : List Bool) :
    ∃ bits, ChoiceTrace blocks tables rs bits tail := by
  induction ms with
  | nil =>
    cases tables
    cases rs
    exact ⟨tail, ChoiceTrace.nil tail⟩
  | cons q ms ih =>
    obtain ⟨c, cs⟩ := tables
    obtain ⟨r, rs⟩ := rs
    obtain ⟨i, hi⟩ := c.exactPick.2 r
    have hpos : 0 < c.size := i.val.zero_le.trans_lt i.isLt
    obtain ⟨w, hw, _⟩ := (index_atom c.size hpos i.val i.isLt).1
    obtain ⟨cursor, ht⟩ := ih cs rs
    let bits := KalaiExactCoin.encode (Nat.clog 2 c.size) w ++ cursor
    have hread : readIndex c.size blocks bits =
        ⟨some i.val, cursor, Nat.clog 2 c.size⟩ := by
      have hc : 1 + (blocks-1) = blocks := by omega
      have he := readIndex_history c.size [] (by simp) w (by rw [hw]; exact i.isLt)
        cursor (blocks-1)
      simpa only [List.length_nil, zero_add, hc, KalaiExactCoin.encodeBlocks, List.nil_append,
        hw, one_mul] using he
    exact ⟨bits, hi ▸ ChoiceTrace.cons hread ht⟩

/-- The implemented table sizes and carried envelope give the
already verified physical proposal probability. -/
theorem computed_phase_mass {N K : ℕ} (hK : KalaiClassLaw.cap N ≤ 2 ^ K)
    (fs : List PrimePower) (cop : CoprimeChain (moduli fs))
    (hi : modulus (moduli fs) ≤ KalaiClassLaw.cap N)
    (tables : Tables (KalaiClassLaw.disc N) (moduli fs))
    (w : ModularRoot (KalaiClassLaw.disc N) (modulus (moduli fs))) :
    let s := sizeProduct (KalaiClassLaw.disc N) (moduli fs) tables
    let t := 4 * carriedWeight fs
    HasSum (fun n : ℕ =>
        coefficientMass K (modulus (moduli fs)) (hi.trans hK) *
          (KalaiExactCoin.reject t ^ n * ((s : ℝ) / (KalaiExactCoin.block t : ℝ))) *
          joinedMass (moduli fs) cop (moduli_positive fs) w)
      (residueMass hK (residueOfLocal (modulus_positive fs) hi w)) := by
  dsimp only
  rw [size_product _ _ cop, carried_weight fs cop]
  exact proposal_root_after_coin hK (moduli fs) cop (moduli_positive fs) (modulus_positive fs) hi w

section Example
private def fac6 : List PrimePower := [⟨2, 1, by decide⟩, ⟨3, 1, by decide⟩]
private def input : List Bool := [false,false,false,false,true,false]

-- Binary and ramified zero branches, exact thinning, CRT and acceptance.
example : let r := run 35 fac6 ⟨by decide, ⟨by decide, True.intro⟩⟩ 1 1 input
    (r.1.map (fun x => (x.a, x.r, x.c)), r.2) = (some (6,3,19), [true,false]) := by decide +kernel
end Example


end KalaiLocalRootCRT

#print axioms KalaiLocalRootCRT.carried_weight
#print axioms KalaiLocalRootCRT.size_product
#print axioms KalaiLocalRootCRT.choose_trace
#print axioms KalaiLocalRootCRT.table_index_mass
#print axioms KalaiLocalRootCRT.run_trace

#print axioms KalaiLocalRootCRT.choice_trace_exists
#print axioms KalaiLocalRootCRT.computed_phase_mass
