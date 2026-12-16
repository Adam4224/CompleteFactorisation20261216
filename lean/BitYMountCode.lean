module

public import BitYMountStart
public import BitYFieldRead

@[expose] public section

/-! Partial application of the same single-prime closure at every
entered slot. All the compiled data arguments are paid on entry. -/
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


noncomputable def selectBad := T.arg.fst.lam.app ((index 9).app T.nil.literal)
noncomputable def prepare (core : T) := activated.lam.app (term core)
noncomputable def withBad (core : T) := (prepare core).lam.app selectBad
noncomputable def withList (core : T) := (withBad core).lam.app selectXs
noncomputable def withForm (core : T) := (withList core).lam.app fixedCode
noncomputable def withOffset (core : T) := (withForm core).lam.app selectR
noncomputable def withPrime (core : T) := (withOffset core).lam.app selectQ
noncomputable def withCap (core : T) := (withPrime core).lam.app
  (((capsCode.app (index 10)).app (index 9)).app (index 0))
noncomputable def mountBody (core : T) := (withCap core).lam.app
  (((((columnsCode.app (index 9)).app (index 8)).app (index 7)).app (index 6)).app (index 3))
noncomputable def program (core : T) := lamN 10 (mountBody core)

noncomputable def volume (a : InitGeometry k N) (d : ℕ) := plan k N a.columns d
noncomputable def Gates (d : ℕ) := ∀ k N cols L ρ, Gate ⟨k,N,cols,d,L⟩ (gateFn k N ρ)
noncomputable def Sources (a : InitGeometry k N) (core : T) :=
  ∀ f t, BitYSource.Field N (prime a) (offset a) (form a) (xs a) (bad a) f t (budget a) →
    ∀ ρ η, BitYSource.Source N (BitYSource.closure N (prime a) (offset a) .nil
      (descend core k N (prime a) (offset a) a.n f t (integer (bad a)) ρ) η) (perLaunchBudget N)

noncomputable def Open (p : Plan) (code e : T) (K : ℕ) :=
  ∃ g l ρ, Gate p g ∧ BitYSource.Source p.N l p.launch ∧ Within code e (slot p g l ρ) K

theorem opening (ready : Gates d) (src : Sources a core)
    (field : BitYSource.Field N (prime a) (offset a) (form a) (xs a) (bad a) f t (budget a))
    (kn : ((fun z : T => z.right.right)^[16] ρ).left=num k)
    (nn : ((fun z : T => z.right.right)^[15] ρ).left=num N)
    (dn : ((fun z : T => z.right.right)^[14] ρ).left=num a.n)
    (cap : ((fun z : T => z.right.right)^[5] ρ).left=(volume a d).cap)
    (point : ((fun z : T => z.right.right)^[4] ρ).left=num (prime a))
    (off : ((fun z : T => z.right.right)^[3] ρ).left=num (offset a))
    (ff : ((fun z : T => z.right.right)^[2] ρ).left=f)
    (ts : ((fun z : T => z.right.right)^[1] ρ).left=t)
    (bv : ρ.left=integer (bad a)) :
    Open (volume a d) (prepare core) ρ (openFee k N+750) := by
  let x := descend core k N (prime a) (offset a) a.n f t (integer (bad a)) ρ
  let e := link x activated ρ
  have r := descending core (indexed 16 kn) (indexed 15 nn) (indexed 14 dn) (indexed 4 point)
    (indexed 3 off) (indexed 2 ff) (indexed 1 ts) (indexed 0 bv)
  have h := activate (volume a d) (Q:=prime a) (r:=offset a) (indexed 17 (ρ:=e) kn)
    (indexed 16 nn) (indexed 6 cap) (indexed 5 point) (indexed 4 off) (indexed 0 (x:=x) rfl)
  exact ⟨_,_,e,ready k N a.columns _ e,src f t field ρ e,(Within.app .lam r h).mono (by omega)⟩

end BitYMount
#print axioms BitYMount.opening
