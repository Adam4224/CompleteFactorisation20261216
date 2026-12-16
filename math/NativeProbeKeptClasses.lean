module

public import NativeProbeClassFinite

@[expose] public section

noncomputable section
namespace NativeProbeKeptClasses
open NativeInitializedField NativeProbeParameters PublicFieldSquares Finset
open scoped NumberField Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000
variable {N n : ℕ} (P : Proposal N n)
local instance keepFinite : Finite (Kept P) := NativeProbeClassFinite.finite_kept P
local instance supFinite : Finite (Supported P) := NativeProbeClassFinite.finite_supported (Dpos P).ne'
local instance keepFintype : Fintype (Kept P) := Fintype.ofFinite _
local instance supportFintype : Fintype (Supported P) := Fintype.ofFinite _

def keptClasses : Finset (SquareClass P.K) :=
  ((univ : Finset (Kept P)).map ⟨Subtype.val, Subtype.val_injective⟩).filter (·≠1)

theorem mem_keptClasses {c : SquareClass P.K} :
    c∈keptClasses P ↔ c∈Kept P ∧ c≠1 := by
  unfold keptClasses
  rw [mem_filter]
  constructor
  · rintro ⟨m,nz⟩
    obtain ⟨y,_,e⟩ := mem_map.mp m
    exact ⟨e ▸ y.property,nz⟩
  · rintro ⟨m,nz⟩
    exact ⟨mem_map.mpr ⟨⟨c,m⟩,mem_univ _,rfl⟩,nz⟩

theorem kept_card : (keptClasses P).card < H P := by
  have mono : Nat.card (Kept P) ≤ Nat.card (Supported P) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun c : Kept P => (⟨c.val,supports P c.property⟩ : Supported P))
      (fun _ _ e => Subtype.ext (congrArg (fun z : Supported P => z.val) e))
  apply lt_of_le_of_lt _ (mono.trans_lt (class_count P))
  unfold keptClasses
  rw [Nat.card_eq_fintype_card]
  exact card_filter_le _ _ |>.trans (by rw [card_map,card_univ])

end NativeProbeKeptClasses
