module

public import BitYPrivateColumnsRule
public import BitYSetupTables

@[expose] public section

/-! Reuse the initialized probe-table receipts at the columns caller. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open RoughFieldProbeComposition (Records)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem installed_column_reads {N n m L K : ℕ} {p : Records n m} {r : T} {size : p.2.length=N.size}
    (h : BitYSetup.Installed p size r L K) :
    ColumnReads (BitPrivateInitializedSlot.cache N (BitIntegerProbeCursor.recordForm p size) (LateUniformProbeFamily.width N))
      (.pair BitYSetup.metadata (BitYSetup.σ N n m r)) L := by
  intro i
  obtain ⟨_,_,w,_,_,_,read,repr,_⟩ := h i
  have slot : columnSlot i = BitYFamily.slot i := by cases i <;> rfl
  rw [slot]
  exact ⟨w,read,repr.1,repr.2.2.2.2.1⟩

theorem columns_apply {k N n m : ℕ} {a : FieldSlot N.size → ProbeNumbers} {t ρ K Q U V Tm : T}
    {i j l v z B : ℕ} (hk : Within K ρ (num k) i) (hN : Within Q ρ (num N) j)
    (hn : Within U ρ (num n) l) (hm : Within V ρ (num m) v) (ht : Within Tm ρ t z)
    (body : Within columnsBody (columnsEnv k N n m t ρ) (num (BitPrivateInitializedSlot.columns k N n m a)) B) :
    Within (.app (.app (.app (.app (.app columnsCode K) Q) U) V) Tm) ρ
      (num (BitPrivateInitializedSlot.columns k N n m a)) (i+j+l+v+z+B+15) :=
  (Within.app (Within.app (Within.app (Within.app (Within.app Within.lam hk Within.lam)
    hN Within.lam) hn Within.lam) hm Within.lam) ht body).mono (by omega)

end BitYPrivate
