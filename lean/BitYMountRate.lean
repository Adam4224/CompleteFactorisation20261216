module

public import BitYMountPay

@[expose] public section

/-! The ordinary slot charge is uniform in the actual initialized data.
The entire initial reserve receives one debit per private epoch. -/
noncomputable section
namespace BitYMount
open BitXCode BitYCost BitYPrivate BitYScreen
open BitXCode (index)
open BitYPre (indexed)
open BitReachedDescentCharge (perLaunchBudget)
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
variable {k N n Q r d L : ℕ} {ρ η x y z t u v g l h f b core : T}
open BitYField (budget bad prime offset form xs selectQ selectR selectXs fixedCode)
open BitYNumber (openFee)
open RoughFieldProbeComposition (Records)
open BitYBackend (Rate Cost)
open Filter
variable {a : InitGeometry k N}


variable {X : ℕ → Type}

theorem bill_rate (late : 15 ≤ k) (d : ℕ) (v : ∀ N, X N → InitGeometry k N) :
    Rate 0 (fun N q => bill (v N q) d) := by
  have c := Rate.c (X:=X)
  have q := initialized_caps_composed_rate late v
  have b := BitYField.budget_rate late v
  have m := initialized_metadata_rate late v
  have enter := (BitYNumber.small_fee (X:=X) k).2
  have ready := ((((q.add b).add m).add enter).add (c 1600)).add (c 250)
  have slot := overhead_rate k d (fun N s => (v N s).columns) (fun N _ => perLaunchBudget N)
    (initialized_columns_size_rate late v)
  exact (ready.add slot).add (c 2)

theorem init_rate (late : 15 ≤ k) (d : ℕ) (v : ∀ N, X N → InitGeometry k N) :
    Rate (PrintedScheduleCoefficient.pivot k) (fun N q => (volume (v N q) d).init) :=
  initial_rate late d (fun N q => (v N q).columns)

def LaunchCost (core : T) (k : ℕ) :=
  ∀ᶠ N : ℕ in atTop, ∀ a : InitGeometry k N, Sources a core

theorem gives_start (late : 15 ≤ k) (gate : Gates d) (src : LaunchCost core k) :
    ∀ᶠ N : ℕ in atTop, ∀ (a : InitGeometry k N) (s : Entry a) (ρ : T),
    ((fun z : T => z.right.right)^[12] ρ).left=num k →
    ((fun z : T => z.right.right)^[11] ρ).left=num N →
    ((fun z : T => z.right.right)^[10] ρ).left=num a.n →
    ((fun z : T => z.right.right)^[9] ρ).left=num a.m →
    ((fun z : T => z.right.right)^[7] ρ).left=s.x →
    ((fun z : T => z.right.right)^[6] ρ).left=s.meta →
    BitYSlotControl.Start (.pair (screen core) ρ) N (volume a d).caps.rows (bill a d) (volume a d).init := by
  filter_upwards [src,fetch late,BitYField.bounds late] with N priced col fit
  exact fun a => start_cost gate (priced a) (fit a) (col a)
end BitYMount
#print axioms BitYMount.init_rate
#print axioms BitYMount.bill_rate
#print axioms BitYMount.gives_start
