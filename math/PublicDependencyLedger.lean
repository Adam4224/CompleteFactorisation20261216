module

public import SelectedFieldColumns

@[expose] public section

/-! Astra 6.2. The retained modular row identities and the sparse public
binary matrix used to select a cross-field dependency. -/
noncomputable section
namespace PublicDependencyLedger
open PublicComplete SelectedFieldColumns SelectedColumnParity Finset
open scoped Classical BigOperators

inductive Key (F B : Type*) (Probe : F→Type*)
  | rational (v : B)
  | ideal (j : F) (z : Label)
  | probe (j : F) (l : Probe j)

structure Ledger (N : ℕ) (F R B : Type*) (K : F→Type*) [∀j,Field (K j)] [∀j,NumberField (K j)]
    (Atom Probe : F→Type*) where
  fields : Finset F
  base : Finset B
  offered : Finset R
  field : (j : F)→Problem N (K j) (Atom j) (Probe j)
  value : R→(ZMod N)ˣ
  rat : B→(ZMod N)ˣ
  er : R→B→ℤ
  ea : R→(j : F)→Atom j→ℤ

namespace Ledger
variable {N : ℕ} {F R B : Type*} {K Atom Probe : F→Type*} [∀j,Field (K j)] [∀j,NumberField (K j)]
variable (D : Ledger N F R B K Atom Probe)

def identity (k : R) : Prop :=
  D.value k=(∏v∈D.base,D.rat v^D.er k v)*∏j∈D.fields,∏i∈(D.field j).I,(D.field j).x i^D.ea k j i

def retained := D.offered.filter D.identity

def bit (k : R) : Key F B Probe→ZMod 2
  | .rational v => D.er k v
  | .ideal j z => row (D.field j).I (idealWeight (D.field j) z) (D.ea k j)
  | .probe j l => row (D.field j).I (probeWeight (D.field j) l) (D.ea k j)

variable [∀j,Fintype (Probe j)]

def keys : Finset (Key F B Probe) :=
  D.base.image Key.rational ∪ D.fields.biUnion (fun j =>
    (labels (D.field j)).image (Key.ideal j) ∪ univ.image (Key.probe j))

def live := D.keys.filter (fun c => ∃k∈D.retained,D.bit k c≠0)

def check (S : Finset R) : Bool :=
  decide (S⊆D.retained ∧ ∀c∈D.live,∑k∈S,D.bit k c=0)

theorem selected (S : Finset R) (valid : D.check S=true) :
    (∀k∈S,D.identity k) ∧ ∀c∈D.keys,∑k∈S,D.bit k c=0 := by
  have facts := of_decide_eq_true valid
  refine ⟨fun k hk => (mem_filter.mp (facts.1 hk)).2,?_⟩
  intro c hc
  by_cases appears : c∈D.live
  · exact facts.2 c appears
  · apply sum_eq_zero;intro k hk
    by_contra bad
    exact appears (mem_filter.mpr ⟨hc,k,facts.1 hk,bad⟩)

theorem rationalKey {v : B} (hv : v∈D.base) : Key.rational v∈D.keys :=
  mem_union_left _ (mem_image_of_mem _ hv)
theorem idealKey {j : F} (hj : j∈D.fields) {z : Label} (hz : z∈labels (D.field j)) : Key.ideal j z∈D.keys :=
  mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_union_left _ (mem_image_of_mem _ hz)⟩)
theorem probeKey {j : F} (hj : j∈D.fields) (l : Probe j) : Key.probe j l∈D.keys :=
  mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩)

end Ledger
end PublicDependencyLedger
#print axioms PublicDependencyLedger.Ledger.selected
