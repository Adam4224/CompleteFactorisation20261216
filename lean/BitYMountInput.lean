module

public import BitYMountCode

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


structure Entry (a : InitGeometry k N) where
  p : Records a.n a.m
  len : p.2.length=N.size
  r : T
  same : let _ := a.nz; ∀ i,BitIntegerProbeCursor.recordForm p len i=(a.data.P i).form
  installed : BitYSetup.Installed p len r a.metadataFee (250*(N.size+1)^2)
  x : T
  data : BitYField.Data a x
  main : BitYBaseCalls.Coefficients N a.n x.left

noncomputable def Entry.meta (s : Entry a) := T.pair BitYSetup.metadata (BitYSetup.σ N a.n a.m s.r)
noncomputable def Entry.context (s : Entry a) (core ρ : T) :=
  frameN (mountBody core) [num k,num N,num a.n,num a.m,.nil,s.x,s.meta,.nil,.nil,.nil] ρ
noncomputable def Entry.first (s : Entry a) (core ρ : T) :=
  link (num a.columns) (withCap core) (s.context core ρ)
noncomputable def Entry.next (s : Entry a) (core ρ : T) :=
  link (capTree k N a.columns) (withPrime core) (s.first core ρ)

theorem loaded (ready : Gates d) (src : Sources a core) (bound : BitYField.Bounds a)
    (s : Entry a) (ρ : T) :
    Open (volume a d) (withPrime core) (s.next core ρ)
      (budget a+a.metadataFee+openFee k N+1300) := by
  let e := s.next core ρ
  let j := link (num (prime a)) (withOffset core) e
  let u := link (num (offset a)) (withForm core) j
  have point := BitYField.read_prime a s.data (indexed 6 (ρ:=e) rfl)
  have off := BitYField.read_offset a s.data (indexed 7 (ρ:=j) rfl)
  obtain ⟨f,read,field⟩ := BitYField.read_form a s.data s.main bound
    (indexed 11 (ρ:=u) rfl) (indexed 1 rfl) (indexed 0 rfl) (indexed 8 rfl)
  let v := link f (withList core) u
  let w := link (BitYField.tail s.x).right.left (withBad core) v
  let q := link (integer (bad a)) (prepare core) w
  have ys := BitYField.read_list (indexed 9 (ρ:=v) (x:=s.x) rfl)
  have coeff := BitYField.bad_read a s.p s.len s.r s.same s.installed (indexed 9 (ρ:=w) rfl)
  obtain ⟨g,l,η,gate,source,link₀⟩ := opening (ρ:=q) ready src field rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨g,l,η,gate,source,(Within.app .lam point (.app .lam off (.app .lam read
    (.app .lam ys (.app .lam coeff link₀))))).mono (by omega)⟩
end BitYMount
#print axioms BitYMount.loaded
