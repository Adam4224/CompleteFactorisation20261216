module

public import KalaiPhysicalFilter
public import KalaiAdaptiveTranscript

@[expose] public section

/-! Astra 6.2. Bind the executable centred-filter law to the actual
adaptive private row IDs and verified comparison. -/

noncomputable section
namespace KalaiPhysicalPrivateRow
open Finset KalaiClassLaw KalaiPhysicalFilter KalaiCompositeHalving
open KalaiCompositeRow KalaiCompositeAmbient KalaiAdaptiveTranscript
open scoped BigOperators Classical

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

/-- Product of the completed physical CRT/filter laws on the original
array of private slots. Canonical pairs and classes are identified by the
existing proved equivalence for this actual order. -/
def arrayMass {ι : Type*} [Fintype ι] {k : ℕ} (hK : cap (u * v) ≤ 2 ^ k)
    (t : ι → Classes u v) : ℝ :=
  ∏ i, (∑' j : ℕ, (1 - physicalAcceptMass hK) ^ j *
    physicalPairMass hK (classEquiv.symm (t i)))

theorem array_mass_eq {ι : Type*} [Fintype ι] {k : ℕ} (hK : cap (u * v) ≤ 2 ^ k)
    (t : ι → Classes u v) : arrayMass hK t = exactArrayMass hK t := by
  simp only [arrayMass, exactArrayMass, physical_accept_mass, physical_pair_mass]

theorem physical_array_uniform {ι : Type*} [Fintype ι] {k : ℕ}
    (hK : cap (u * v) ≤ 2 ^ k) (t : ι → Classes u v) :
    arrayMass hK t = 1 / (Fintype.card (ι → Classes u v) : ℝ) :=
  (array_mass_eq hK t).trans (exact_array_mass hK t)

def physicalEventMass {ι : Type*} [Fintype ι] {k : ℕ}
    (hK : cap (u * v) ≤ 2 ^ k) (event : (ι → Classes u v) → Prop) : ℝ :=
  ∑ t : ι → Classes u v, if event t then arrayMass hK t else 0

theorem physical_event_mass_eq {ι : Type*} [Fintype ι] {k : ℕ}
    (hK : cap (u * v) ≤ 2 ^ k) (event : (ι → Classes u v) → Prop) :
    physicalEventMass hK event = eventMass hK event := by
  simp only [physicalEventMass, eventMass, array_mass_eq]

variable {FieldIndex Aux B Payload Result : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

/-- For an original independent physical class array, conditional
eligibility determined by the adaptive public trace preserves the
one-half verified-factor comparison. The ledger is already checked.
The clock and the probability of producing an eligible ledger are
separate from this assertion. -/
theorem adaptive_physical_success {n k : ℕ}
    (hK : cap (u * v) ≤ 2 ^ k) (cop : u.Coprime (3 * v)) (start : Classes u v)
    (driver : Driver (NormRep u v) Payload Result n)
    (detect : ∀ ends : Fin n → Classes u v,
      Option (LedgerOutput (FieldIndex := FieldIndex) (Aux := Aux) (B := B) (K := K)
        (Atom := Atom) (Probe := Probe) ends (run driver (canonical ∘ ends))))
    (keep : (Fin n → Classes u v) → Prop) :
    let select := selectorFromDriver driver detect
    let eligible := fun t => (select (endpointClasses start t)).isSome ∧ keep (endpointClasses start t)
    let winners := fun t => eligible t ∧ (actual start select t).isSome
    (∀ t d, actual start select t = some d → proper (u * v) d.val) ∧
      physicalEventMass hK eligible / 2 ≤ physicalEventMass hK winners := by
  simpa only [physical_event_mass_eq] using
    adaptive_guarded_ambient_success hK cop start driver detect keep

end KalaiPhysicalPrivateRow

#print axioms KalaiPhysicalPrivateRow.physical_array_uniform
#print axioms KalaiPhysicalPrivateRow.adaptive_physical_success
