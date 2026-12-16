module

public import BitYPrivateColumnsRate
public import BitYPrivateColumnsLink
public import BitYSparseFields

@[expose] public section

/-! Specialize the private initialization estimates to the probe table
and coefficient bounds supplied by initialized field setup. -/
noncomputable section
namespace BitYPrivate

open Filter BitXCode BitYCost BitYBackend
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers numbers_exact)
open LateUniformProbeFamily (width)
open LateOpenedProbePayoff (Data)
open LateOpenedFamilyBudget (levels)
open RoughFieldProbeComposition (Records)
open FifthWindowCase (mainDegree)
open LateAuxiliarySchedule (fieldDegree)

set_option maxRecDepth 24000
set_option maxHeartbeats 2900000

structure InitGeometry (k N : ℕ) where
  [nz : NeZero N]
  n : ℕ
  m : ℕ
  dn : n+2 = mainDegree N
  dm : m+2 = fieldDegree k N
  data : Data k N n m

def InitGeometry.table {k N : ℕ} (x : InitGeometry k N) : FieldSlot N.size → ProbeNumbers :=
  let _ := x.nz
  fun i => numbers (x.data.P i) (width N)

def metadataWidth (N : ℕ) : ℕ := N.size^3+N.size^8+1

def InitGeometry.metadataFee {k N : ℕ} (x : InitGeometry k N) : ℕ :=
  BitYSetup.cost N x.n x.m N.size (250*(N.size+1)^2)

def InitGeometry.columns {k N : ℕ} (x : InitGeometry k N) : ℕ :=
  BitPrivateInitializedSlot.columns k N x.n x.m x.table

def InitGeometry.columnFee {k N : ℕ} (x : InitGeometry k N) : ℕ :=
  columnsBodyFee k N x.n x.m (metadataWidth N) x.metadataFee x.table

theorem initialized_degree_widths {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ x : InitGeometry k N, x.n≤N.size ∧ x.m≤N.size := by
  filter_upwards [BitYSparse.geometry_data late] with N large
  intro x
  letI := x.nz
  have own := (large x.n x.m x.dn x.dm x.data none).1
  have positive : 0<N.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have aux := (large x.n x.m x.dn x.dm x.data (some ⟨0,positive⟩)).1
  change 2*(x.n+2)≤N.size at own
  change 2*(x.m+2)≤N.size at aux
  omega

theorem initialized_metadata_width {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ x : InitGeometry k N,∀ i : FieldSlot N.size,
      (x.table i).bad.natAbs.size≤metadataWidth N ∧ (x.table i).count.size≤metadataWidth N := by
  filter_upwards [BitYSparse.geometry_data late] with N large
  intro x i
  let _ := x.nz
  obtain ⟨degree,coeff⟩ := large x.n x.m x.dn x.dm x.data i
  have degree' : levels x.n x.m i+2≤N.size := by omega
  have bad : (x.table i).bad.natAbs.size≤N.size^3+1 := by
    change (numbers (x.data.P i) (width N)).bad.natAbs.size≤_
    rw [(numbers_exact (x.data.P i) _).1]
    have h := Nat.size_le_size (NativeProbeDeterminantHeight.native_D_size (x.data.P i) x.data.large degree' coeff)
    rw [Nat.size_pow] at h
    exact h
  have count : (x.table i).count≤N.size^8 := by
    change (numbers (x.data.P i) (width N)).count≤_
    rw [(numbers_exact (x.data.P i) _).2.2.2.2.1]
    exact PhysicalProbeSourceLaw.singleCap (x.data.P i) x.data.large degree coeff
  have countWidth := (BitYPre.size_self _).trans count
  unfold metadataWidth
  omega

variable {X : ℕ→Type}

theorem initialized_metadata_rate {k : ℕ} (late : 15≤k) (g : ∀ N,X N → InitGeometry k N) :
    Rate 0 (fun N x => (g N x).metadataFee) := by
  obtain ⟨D,j,h⟩ := BitYSetup.cost_poly 250 2
  refine ((Rate.c D).left ((Rate.bits.add (Rate.c 1)).pow j)).mono ?_
  filter_upwards [initialized_degree_widths late] with N degree
  intro x
  obtain ⟨dn,dm⟩ := degree (g N x)
  exact h N _ _ dn dm

private theorem geom_n_rate {k : ℕ} (late : 15≤k) (g : ∀ N,X N → InitGeometry k N) :
    Rate 0 (fun N x => (g N x).n.size) := by
  refine Rate.bits.mono ?_
  filter_upwards [initialized_degree_widths late] with N fit x
  exact (BitYPre.size_self _).trans (fit (g N x)).1

private theorem geom_m_rate {k : ℕ} (late : 15≤k) (g : ∀ N,X N → InitGeometry k N) :
    Rate 0 (fun N x => (g N x).m.size) := by
  refine Rate.bits.mono ?_
  filter_upwards [initialized_degree_widths late] with N fit x
  exact (BitYPre.size_self _).trans (fit (g N x)).2

theorem metadata_width_rate : Rate (X := X) 0 (fun N _ => metadataWidth N) :=
  ((Rate.bits.pow 3).add (Rate.bits.pow 8)).add (Rate.c 1)

theorem initialized_columns_size_rate {k : ℕ} (late : 15≤k) (g : ∀ N,X N → InitGeometry k N) :
    Rate 0 (fun N x => (g N x).columns.size) := by
  apply columns_size_rate k (fun N x => (g N x).table) (geom_n_rate late g) (geom_m_rate late g) metadata_width_rate
  filter_upwards [initialized_metadata_width late] with N fit x
  exact fit (g N x)

theorem initialized_columns_rate {k : ℕ} (late : 15≤k) (g : ∀ N,X N → InitGeometry k N) :
    Rate 0 (fun N x => (g N x).columnFee) := by
  apply columns_body_rate k (fun N x => (g N x).table) (geom_n_rate late g) (geom_m_rate late g)
    metadata_width_rate (initialized_metadata_rate late g)
  filter_upwards [initialized_metadata_width late] with N fit x
  exact fit (g N x)

theorem initialized_caps_rate {k : ℕ} (late : 15≤k) (g : ∀ N,X N → InitGeometry k N) :
    Rate 0 (fun N x => capsPrice k N (g N x).columns) := caps_apply_rate k (initialized_columns_size_rate late g)

theorem initialized_columns_counted {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ x : InitGeometry k N,
    let _ := x.nz
    ∀ (p : Records x.n x.m) (size : p.2.length=N.size) (r ρ : T),
      (∀ i,BitIntegerProbeCursor.recordForm p size i=(x.data.P i).form) →
      BitYSetup.Installed p size r x.metadataFee (250*(N.size+1)^2) →
        Within columnsBody (columnsEnv k N x.n x.m (.pair BitYSetup.metadata (BitYSetup.σ N x.n x.m r)) ρ)
          (num x.columns) x.columnFee := by
  filter_upwards [initialized_metadata_width late] with N widthFit
  intro x p size r ρ same installed
  let _ := x.nz
  have reads := installed_column_reads installed
  have eq : BitPrivateInitializedSlot.cache N (BitIntegerProbeCursor.recordForm p size) (width N)=x.table :=
    funext (BitPrivateInitializedSlot.cache_eq x.data.P (BitIntegerProbeCursor.recordForm p size) same (width N))
  rw [eq] at reads
  have small : metadataWidth N ≤ columnWordWidth x.n x.m (columnBase k N) (metadataWidth N) := by
    unfold columnWordWidth
    omega
  unfold InitGeometry.columns InitGeometry.columnFee columnsBodyFee
  exact columns_counted_width k N x.n x.m x.table _ ρ x.metadataFee _ reads
    ((column_fixed_size x.m (columnBase k N)).trans (by unfold columnWordWidth; omega))
    (fun i => ⟨((widthFit x i).1).trans small,((widthFit x i).2).trans small⟩)

end BitYPrivate
