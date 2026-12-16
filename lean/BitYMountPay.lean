module

public import BitYMountInput
public import BitYMountReady

@[expose] public section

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


noncomputable def Fetch (a : InitGeometry k N) :=
  ∀ (s : Entry a) ρ, Within columnsBody (columnsEnv k N a.n a.m s.meta ρ)
    (num a.columns) a.columnFee

theorem fetch (late : 15 ≤ k) : ∀ᶠ N : ℕ in atTop, ∀ a : InitGeometry k N, Fetch a := by
  filter_upwards [initialized_columns_counted late] with N paid
  intro a s ρ
  exact paid a s.p s.len s.r ρ s.same s.installed

noncomputable def fee (a : InitGeometry k N) := a.capsFee+budget a+a.metadataFee+openFee k N+1600

theorem mounted (gate : Gates d) (src : Sources a core) (bound : BitYField.Bounds a)
    (col : Fetch a) (s : Entry a) (ρ : T) :
    Open (volume a d) (mountBody core) (s.context core ρ) (fee a) := by
  let e := s.context core ρ
  let j := s.first core ρ
  have c := columns_apply (a:=a.table) (indexed 9 (ρ:=e) (x:=num k) rfl) (indexed 8 (x:=num N) rfl)
    (indexed 7 (x:=num a.n) rfl) (indexed 6 (x:=num a.m) rfl) (indexed 3 (x:=s.meta) rfl) (col s e)
  have p := caps_apply (indexed 10 (ρ:=j) (x:=num k) rfl) (indexed 9 (x:=num N) rfl)
    (indexed 0 (x:=num a.columns) rfl)
  obtain ⟨g,l,η,h,q,r⟩ := loaded gate src bound s ρ
  exact ⟨g,l,η,h,q,(Within.app .lam c (.app .lam p r)).mono (by unfold fee InitGeometry.capsFee; omega)⟩

noncomputable def screen (core : T) :=
  ((((((((((program core).app (index 13)).app (index 12)).app (index 11)).app (index 10)).app
    T.nil.literal).app (index 8)).app (index 7)).app T.nil.literal).app T.nil.literal).app T.nil.literal

noncomputable def bill (a : InitGeometry k N) (d : ℕ) := fee a+250+(volume a d).overhead+2

theorem start_cost (gate : Gates d) (src : Sources a core) (bound : BitYField.Bounds a)
    (col : Fetch a) (s : Entry a) (ρ : T)
    (kn : ((fun z : T => z.right.right)^[12] ρ).left=num k)
    (nn : ((fun z : T => z.right.right)^[11] ρ).left=num N)
    (dn : ((fun z : T => z.right.right)^[10] ρ).left=num a.n)
    (dm : ((fun z : T => z.right.right)^[9] ρ).left=num a.m)
    (data : ((fun z : T => z.right.right)^[7] ρ).left=s.x)
    (table : ((fun z : T => z.right.right)^[6] ρ).left=s.meta) :
    BitYSlotControl.Start (.pair (screen core) ρ) N (volume a d).caps.rows (bill a d) (volume a d).init := by
  apply start (p:=volume a d) (A:=fee a+250)
  intro b
  let e := link (num b) (screen core) ρ
  obtain ⟨g,l,η,h,q,r⟩ := mounted gate src bound col s e
  have x := indexed 13 (ρ:=e) kn
  have y := indexed 12 (ρ:=e) nn
  have n := indexed 11 (ρ:=e) dn
  have m := indexed 10 (ρ:=e) dm
  have f := indexed 8 (ρ:=e) data
  have t := indexed 7 (ρ:=e) table
  exact ⟨g,l,η,h,q,Call.body ((Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .lam x .lam)
    y .lam) n .lam) m .lam) .literal .lam) f .lam) t .lam) .literal .lam) .literal .lam)
    .literal r).mono (by omega))⟩
end BitYMount
#print axioms BitYMount.start_cost
