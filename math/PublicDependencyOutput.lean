module

public import PublicDependencyLedger

@[expose] public section

/-! Astra 6.2. The public answer computed from the checked sparse
dependency, with fresh signs and multiplicities derived from its rows. -/
noncomputable section
namespace PublicDependencyLedger.Ledger
open PublicComplete SelectedFieldColumns SelectedColumnParity Finset
open scoped Classical BigOperators
variable {N : ℕ} {F R B : Type*} {K Atom Probe : F→Type*} [∀j,Field (K j)] [∀j,NumberField (K j)]
variable [Nontrivial (ZMod N)] (D : Ledger N F R B K Atom Probe)

def packed (S : Finset R) (j : F) := pack (D.field j) (exponent S (fun k => D.ea k j))

def target (S : Finset R) : ZMod N := ((∏k∈S,D.value k : (ZMod N)ˣ):ZMod N)

def candidate (S : Finset R) : ZMod N :=
  ((∏v∈D.base,D.rat v^((∑k∈S,D.er k v)/2) : (ZMod N)ˣ):ZMod N)*
    ∏j∈D.fields,(answer (D.packed S j)).getD 0

variable [∀j,Fintype (Probe j)]

def output (S : Finset R) : Option (ZMod N) :=
  if D.check S then
    let z:=D.candidate S
    if z^2=D.target S then some z else none
  else none

theorem certified (S : Finset R) (check : D.check S=true)
    (setup : ∀j∈D.fields,Prepared (D.field j))
    (usable : ∀j∈D.fields,SignedCertificates.Usable (D.field j).beta (D.field j).f (D.field j).A
      (D.field j).keep (D.field j).probes) :
    D.output S=some (D.candidate S) ∧ (D.candidate S)^2=D.target S ∧
    ∀j∈D.fields,(answer (D.packed S j)).isSome ∧
      (PublicRootSearch.candidates (D.packed S j).hg (D.packed S j).tot).length≤8^(D.packed S j).g.natDegree := by
  obtain ⟨rows,cols⟩ := D.selected S check
  have parity (v) (hv : v∈D.base) : Even (∑k∈S,D.er k v) := rational S _ (cols _ (D.rationalKey hv))
  have records : ∀ j ∈ D.fields, ∀ i ∈ (D.packed S j).I,
      (∑k∈S,D.ea k j i)=(if (D.packed S j).pos i then ((D.packed S j).m i:ℤ) else -((D.packed S j).m i:ℤ)) := by
    intro j _ i _
    simpa only [packed,pack,exponent] using (recordExponent (∑k∈S,D.ea k j i)).symm
  have valid (j) (hj : j∈D.fields) : Valid (D.packed S j) :=
    SelectedFieldColumns.valid (D.field j) (setup j hj) (usable j hj) S (fun k => D.ea k j)
      (fun z hz => cols _ (D.idealKey hj hz)) (fun p => cols _ (D.probeKey hj p))
  have solve := reconstruct D.fields S D.base K Atom Probe (D.packed S) D.value D.rat D.er D.ea rows parity records valid
  change (D.candidate S)^2=D.target S ∧ _ at solve
  refine ⟨?_,solve⟩
  simp only [output,check,if_true,solve.1]

end PublicDependencyLedger.Ledger
#print axioms PublicDependencyLedger.Ledger.certified
