module

public import PhysicalLowColumns
public import RetainedPivotQueue

@[expose] public section

/-! Astra 6.2. Count the actual nonzero columns after the returned
pivots have been removed. Zero high ideal and shared norm entries
consume no dimension, even if an individual atom used their prime. -/
noncomputable section
namespace PhysicalColumnBudget
open Finset PhysicalLowColumns PublicDependencyLedger PrintedPublicMatrixLayout
open SelectedFieldColumns RetainedMatrixCompact FifthSignedSourceWord KalaiAdaptiveTranscript
open PrivateWordProduct RetainedPivotQueue
open scoped Classical BigOperators
set_option maxRecDepth 17000
set_option maxHeartbeats 3400000

variable {N n : ℕ} {F Obs Result : Type*} {K Atom Probe : F→Type*}
  [∀f,Field (K f)] [∀f,NumberField (K f)] [∀f,Fintype (Probe f)]
variable {L : Log Obs Records Result n}
variable (I : Input (N:=N) (F:=F) (B:=RationalKey) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=ℕ) L)
variable (id : F→ℕ) (Y : ℕ) (bad : F→ℤ)

def pages := 1+2*Y+2+∑f∈I.ledger.fields,((I.ledger.field f).f.natDegree*Y+2+
  Fintype.card (Probe f)+(bad f).natAbs.size)

structure SupportFor (requests : List ℕ) : Prop where
  setup : ∀f∈I.ledger.fields,Prepared (I.ledger.field f)
  guarded : ∀f∈I.ledger.fields,bad f≠0
  prime : ∀r∈I.ledger.retained,∀p,(I.ledger.er r (.prime p):ZMod 2)≠0 →
    1≤p ∧ (p≤Y ∨ p∈requests)
  denominator : ∀r∈I.ledger.retained,∀k,(I.ledger.er r (.denominator k):ZMod 2)≠0 →
    ∃f∈I.ledger.fields,id f=k
  ideal : ∀r∈I.ledger.retained,∀f∈I.ledger.fields,∀z∈labels (I.ledger.field f),Y<z.1 →
    I.ledger.bit r (.ideal f z)=0
  norm : ∀r∈I.ledger.retained,∀p,(I.extra.norm r p:ZMod 2)≠0 →
    1≤p ∧ (p≤Y ∨ ∃f∈I.ledger.fields,p∈(bad f).natAbs.primeFactors)

abbrev Support := SupportFor I id Y bad (demanded N L)

def requestKeys (requests : List ℕ) : Finset (PhysicalLowColumns.Column F Probe) :=
  requests.toFinset.image (fun p=>.certificate (.rational (.prime p)))

abbrev highKeys (L : Log Obs Records Result n) (N : ℕ) : Finset (PhysicalLowColumns.Column F Probe) :=
  requestKeys (demanded N L)

theorem supportFor {requests : List ℕ} (s : SupportFor I id Y bad requests) :
    I.live.toFinset ⊆ allowance I.ledger.fields (fun f=>(I.ledger.field f).f) id Y bad ∪ requestKeys requests := by
  intro col hc
  obtain ⟨all, r, hr, nz⟩ := I.mem_live.mp (List.mem_toFinset.mp hc)
  let lows := allowance I.ledger.fields (fun f=>(I.ledger.field f).f) id Y bad (Probe:=Probe)
  have rat {x} (hx : x∈rationalKeys (F:=F) (Probe:=Probe) Y) : x∈lows :=
    mem_union_left _ hx
  have atField (j : F) (hj : j∈I.ledger.fields) {x} (hx : x∈fieldKeys (Probe:=Probe) j
      (I.ledger.field j).f (id j) Y (bad j)) : x∈lows :=
    mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hx⟩)
  cases col with
  | privateParity => exact mem_union_left _ (rat (mem_union_right _ (by simp)))
  | normSign => exact mem_union_left _ (rat (mem_union_right _ (by simp)))
  | normPrime p =>
    have hp := s.norm r hr p nz
    rcases hp.2 with small|⟨f,hf,div⟩
    · exact mem_union_left _ (rat (mem_union_left _ (mem_union_right _ (mem_image_of_mem _
        (mem_Icc.mpr ⟨hp.1,small⟩)))))
    · exact mem_union_left _ (atField f hf (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ div))))
  | occurrence f =>
    simp [PrintedPublicMatrixLayout.keys] at all
    have fi : f∈I.ledger.fields := by simpa using all
    exact mem_union_left _ (atField f fi (mem_union_right _ (by simp)))
  | certificate z =>
    have cand : z∈I.ledger.keys := by simpa [PrintedPublicMatrixLayout.keys] using all
    cases z with
    | rational key =>
      cases key with
      | sign => exact mem_union_left _ (rat (mem_union_right _ (by simp)))
      | denominator k =>
        obtain ⟨f,hf,rfl⟩ := s.denominator r hr k nz
        exact mem_union_left _ (atField f hf (mem_union_right _ (by simp)))
      | prime p =>
        obtain ⟨pos,sm|req⟩ := s.prime r hr p nz
        · exact mem_union_left _ (rat (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_Icc.mpr ⟨pos,sm⟩)))))
        · exact mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.mpr req))
    | probe j l =>
      have inside : j∈I.ledger.fields := by
        simpa [Ledger.keys] using cand
      exact mem_union_left _ (atField j inside (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_image_of_mem _ (mem_univ l))))))
    | ideal j z =>
      have inside : j∈I.ledger.fields ∧ z∈labels (I.ledger.field j) := by simpa [Ledger.keys] using cand
      have sm : z.1≤Y := le_of_not_gt (fun big=>nz (s.ideal r hr j inside.1 z inside.2 big))
      have roots := live_small (I.ledger.field j) (I.ledger.ea r j) z inside.2 (s.setup j inside.1)
        nz sm (Probe:=Probe) j
      exact mem_union_left _ (atField j inside.1 (mem_union_left _ (mem_union_left _ (mem_union_left _ roots))))

theorem support (s : Support I id Y bad) :
    I.live.toFinset ⊆ allowance I.ledger.fields (fun f=>(I.ledger.field f).f) id Y bad ∪ highKeys L N :=
  supportFor I id Y bad s

theorem actualFor {requests : List ℕ} (s : SupportFor I id Y bad requests) (high : Finset I.Columns)
    (tags : high.card=requests.length) :
    Fintype.card I.Columns-high.card ≤ pages I Y bad := by
  have bound := (card_le_card (supportFor I id Y bad s)).trans (card_union_le _ _)
  have highs : (requestKeys (F:=F) (Probe:=Probe) requests).card≤requests.length :=
    card_image_le.trans (List.toFinset_card_le _)
  have lows := PhysicalLowColumns.printed (Probe:=Probe) I.ledger.fields
    (fun f=>(I.ledger.field f).f) id Y bad s.guarded
  have cl : Fintype.card I.Columns=I.live.toFinset.card := by
    rw [List.toFinset_card_of_nodup I.liveNodup];exact Fintype.card_fin _
  change (allowance (Probe:=Probe) I.ledger.fields (fun f=>(I.ledger.field f).f) id Y bad).card ≤ pages I Y bad at lows
  rw [← cl] at bound
  omega
theorem actual (s : Support I id Y bad) (high : Finset I.Columns)
    (tags : high.card=(demanded N L).length) :
    Fintype.card I.Columns-high.card ≤ pages I Y bad := actualFor I id Y bad s high tags

end PhysicalColumnBudget
