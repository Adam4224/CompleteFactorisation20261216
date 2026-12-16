module

public import LateMainSourceFloorRecursion
public import LatePrivateFloorBasis

@[expose] public section

/-! Astra 6.2. Coupling on the actual private prime-power list. The
same finite product law is used even if a source factors or fails and
the rest of the list is never reached. -/
noncomputable section
namespace LatePrivateFloorSearch

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open NativeLateMainSchedule (sourceWidth)
open PrivateFactorSearchLoop (slot)
open MainPrivateScreenReports (State)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open LatePrivatePhysicalSearch (Coins Addresses)
open LatePrivateSourceList (Block)
open LateMainSourceFloorRecursion (descend sourceFit)
open NativeLateMainJointLaw (Tape law accepted)
open scoped Classical
set_option maxRecDepth 24500
set_option maxHeartbeats 13200000

def source (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ) (p : ℕ)
    (bits : Block k N Q r (Coins k N Q r) p) : Outcome N Word :=
  LateMainSourceFloor.run k N (slot N p) n p Q r f xs fieldBad
    (descend k N n Q r f xs fieldBad (slot N p)) bits

def run (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (fs : SmallPart.Factors) (bits : Addresses k N Q r fs) : Outcome N (List ((ℕ×ℕ)×Word)) :=
  PrivateFactorSearchLoop.run (Block k N Q r (Coins k N Q r))
    (source k N n Q r f xs fieldBad) fs bits

theorem coupled (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (fit : LateInternalFloorMachine.Fit k N Q r) (boxes : ∀i : Fin 5,16≤M N*sourceWidth k N i)
    (fs : SmallPart.Factors) (positive : ∀pe∈fs,0<pe.1) :
    ∃ E : Equiv.Perm (Addresses k N Q r fs),∀bits,
      run k N n Q r f xs fieldBad fs bits =
        LatePrivatePhysicalSearch.physicalRun k N n Q r f xs fieldBad fs (E bits) := by
  apply LatePrivateFloorBasis.lift
  intro pe hp
  exact LateMainSourceFloorRecursion.actual k N (slot N pe.1) n pe.1 Q r f xs fieldBad
    (positive pe hp) fit (boxes (slot N pe.1))
theorem stateLaw {k N n Q r a : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) (st : State a)
    (fit : LateInternalFloorMachine.Fit k N Q r) (boxes : ∀i : Fin 5,16≤M N*sourceWidth k N i)
    (test : Outcome N (List ((ℕ×ℕ)×Word))→Prop) :
    Nat.card {b : Addresses k N Q r st.factors //
      test (run k N n Q r f xs fieldBad st.factors b)} =
    Nat.card {b : Addresses k N Q r st.factors //
      test (LatePrivatePhysicalSearch.physicalRun k N n Q r f xs fieldBad st.factors b)} := by
  obtain ⟨E,eq⟩:=coupled k N n Q r f xs fieldBad fit boxes st.factors
    (fun pe h=>(st.valid pe h).1.pos)
  exact Nat.card_congr (E.subtypeEquiv (fun b=>by rw [eq b]))

theorem original {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀{n : ℕ} {B₂ : Polynomial (ZMod 2)}
      (A : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N))
      (z : Tape),z∈(law k N (M N) (n+2) large env).support →
    ∀{a : ℕ} (st : State a) (fieldBad : ℤ) (test : Outcome N (List ((ℕ×ℕ)×Word))→Prop),
    Nat.card {b : Addresses k N z.1.1 z.1.2 st.factors //
      test (run k N n z.1.1 z.1.2 (A.form z.1.1 z.1.2) z.2 fieldBad st.factors b)} =
    Nat.card {b : Addresses k N z.1.1 z.1.2 st.factors //
      test (LatePrivatePhysicalSearch.physicalRun k N n z.1.1 z.1.2 (A.form z.1.1 z.1.2) z.2 fieldBad st.factors b)} := by
  filter_upwards [sourceFit late] with N ready
  intro n B₂ A large env z hz a st fieldBad test
  have address : z.1∈(PhysicalUnmarkedLaw.rational (M N) env).support := (mem_sigma.mp hz).1
  obtain ⟨hQ,hr⟩ := mem_product.mp address
  obtain ⟨fit,boxes⟩ := ready z.1.1 hQ z.1.2 hr
  exact stateLaw (A.form z.1.1 z.1.2) z.2 fieldBad st fit boxes test

end LatePrivateFloorSearch
set_option linter.hashCommand false in
#print axioms LatePrivateFloorSearch.original
