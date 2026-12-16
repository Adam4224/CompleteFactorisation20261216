module

public import BitYPrivateInstalledRate

@[expose] public section

/-! The columns-and-caps expression uses the same table as setup and
is evaluated once. Count both uses of the modulus and index arguments. -/
noncomputable section
namespace BitYPrivate

open Filter BitXCode BitYCost BitYBackend
open RoughFieldProbeComposition (Records)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

def InitGeometry.capsFee {k N : ℕ} (x : InitGeometry k N) : ℕ :=
  x.columnFee+capsPrice k N x.columns+15

def initializedCaps (K N A B Tm : T) : T :=
  let col := T.app (.app (.app (.app (.app columnsCode K) N) A) B) Tm
  .app (.app (.app capsCode K) N) col

theorem initialized_caps_counted {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ x : InitGeometry k N,
    let _ := x.nz
    ∀ (p : Records x.n x.m) (size : p.2.length=N.size) (r ρ K Q A B Tm : T) i j l v z,
      (∀ b,BitIntegerProbeCursor.recordForm p size b=(x.data.P b).form) →
      BitYSetup.Installed p size r x.metadataFee (250*(N.size+1)^2) →
      Within K ρ (num k) i → Within Q ρ (num N) j → Within A ρ (num x.n) l →
      Within B ρ (num x.m) v → Within Tm ρ (.pair BitYSetup.metadata (BitYSetup.σ N x.n x.m r)) z →
      Within (initializedCaps K Q A B Tm) ρ (capTree k N x.columns) (2*i+2*j+l+v+z+x.capsFee) := by
  filter_upwards [initialized_columns_counted late] with N paid
  intro x p size r ρ K Q A B Tm i j l v z same installed hk hN hA hB ht
  have col := columns_apply hk hN hA hB ht (paid x p size r ρ same installed)
  exact (caps_apply hk hN col).mono (by unfold InitGeometry.capsFee InitGeometry.columns; omega)

theorem initialized_caps_composed_rate {X : ℕ→Type} {k : ℕ} (late : 15≤k) (g : ∀ N,X N→InitGeometry k N) :
    Rate 0 (fun N x => (g N x).capsFee) :=
  ((initialized_columns_rate late g).add (initialized_caps_rate late g)).add (Rate.c 15)

theorem private_initialization_rate {X : ℕ→Type} {k : ℕ} (late : 15≤k) (g : ∀ N,X N→InitGeometry k N) :
    Rate 0 (fun N x => (g N x).capsFee+drawLimitsPrice N (BitPrivateInitializedSlot.raw k N)) :=
  (initialized_caps_composed_rate late g).add (raw_draw_limits_rate k)

end BitYPrivate
