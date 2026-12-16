module

public import LateMainSourceFloorLink
public import LatePrivatePhysicalSearchCode

@[expose] public section

/-! Astra 6.2. Move independent local source tape permutations through
the actual ordered private factor list, preserving both early stops. -/
noncomputable section
namespace LatePrivateFloorBasis

open FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule (sourceWidth)
open PrivateFactorSearchLoop (slot)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open LatePrivatePhysicalSearch (Coins Addresses physicalDescend)
open LatePrivateSourceList (Block)
open scoped Classical
set_option maxRecDepth 24500
set_option maxHeartbeats 9200000

abbrev Descend (k N Q r : ℕ) :=
  ∀(i : Fin 5) (q : ℕ), ZMod q → Coins k N Q r i→Outcome N Word

def source (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (down : Descend k N Q r) (p : ℕ)
    (bits : Block k N Q r (Coins k N Q r) p) : Outcome N Word :=
  LateMainSourceFloor.run k N (slot N p) n p Q r f xs fieldBad (down (slot N p)) bits

def run (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (down : Descend k N Q r) (fs : SmallPart.Factors) (bits : Addresses k N Q r fs) : Outcome N (List ((ℕ×ℕ)×Word)) :=
  PrivateFactorSearchLoop.run (Block k N Q r (Coins k N Q r))
    (source k N n Q r f xs fieldBad down) fs bits

private theorem listMapped {N : ℕ} {W : Type} (B : ℕ→Type) (old new : ∀p,B p→Outcome N W)
    (fs : SmallPart.Factors)
    (moves : ∀pe∈fs,∃ E : Equiv.Perm (B pe.1),∀ t,new pe.1 t=old pe.1 (E t)) :
    ∃ E : Equiv.Perm (PrivateFactorSearchLoop.Coins B fs),∀t,
      PrivateFactorSearchLoop.run B new fs t=PrivateFactorSearchLoop.run B old fs (E t) := by
  induction fs with
  | nil => exact ⟨Equiv.refl _,fun _=>rfl⟩
  | cons pe ps ih =>
    obtain ⟨P,h1⟩:=moves pe (List.mem_cons_self ..)
    obtain ⟨S,h2⟩:=ih (fun e he=>moves e (List.mem_cons_of_mem _ he))
    let E : Equiv.Perm (PrivateFactorSearchLoop.Coins B (pe::ps)):=Equiv.prodCongr P S
    refine ⟨E,?_⟩
    rintro ⟨u,us⟩
    have shape : E (u,us)=(P u,S us) := rfl
    rw [shape]
    simp only [PrivateFactorSearchLoop.run,h1 u,h2 us]

theorem lift (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (down : Descend k N Q r) (fs : SmallPart.Factors)
    (moves : ∀pe∈fs,let B:=Block k N Q r (Coins k N Q r) pe.1
      ∃ E : Equiv.Perm B,∀ bits,
        source k N n Q r f xs fieldBad down pe.1 bits =
        LatePrivateSourceList.source k N n Q r f xs fieldBad
          (physicalDescend k N n Q r f xs fieldBad) pe.1 (E bits)) :
    ∃ E : Equiv.Perm (Addresses k N Q r fs),∀bits,
      run k N n Q r f xs fieldBad down fs bits =
        LatePrivatePhysicalSearch.physicalRun k N n Q r f xs fieldBad fs (E bits) := by
  unfold run LatePrivatePhysicalSearch.physicalRun LatePrivateSourceList.execute
  exact listMapped (Block k N Q r (Coins k N Q r))
    (LatePrivateSourceList.source k N n Q r f xs fieldBad (physicalDescend k N n Q r f xs fieldBad))
    (source k N n Q r f xs fieldBad down) fs moves

theorem top (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (fit : LateInternalFloorMachine.Fit k N Q r) (boxes : ∀i : Fin 5,16≤M N*sourceWidth k N i)
    (fs : SmallPart.Factors) (positive : ∀pe∈fs,0<pe.1) :
    ∃ E : Equiv.Perm (Addresses k N Q r fs),∀bits,
      run k N n Q r f xs bad (physicalDescend k N n Q r f xs bad) fs bits =
        LatePrivatePhysicalSearch.physicalRun k N n Q r f xs bad fs (E bits) := by
  refine lift k N n Q r f xs bad (physicalDescend k N n Q r f xs bad) fs ?_
  intro pe hp
  exact LateMainSourceFloor.coupled k N (slot N pe.1) n pe.1 Q r f xs bad
    (physicalDescend k N n Q r f xs bad (slot N pe.1)) (positive pe hp) fit.Qdraw fit.rdraw (boxes (slot N pe.1))

end LatePrivateFloorBasis
set_option linter.hashCommand false in
#print axioms LatePrivateFloorBasis.top
