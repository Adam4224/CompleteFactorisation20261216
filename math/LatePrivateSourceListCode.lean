module

public import LateMainSourceSearchCode
public import LatePrivateSearchTag

@[expose] public section

/-! Astra 6.2. The literal retained reduced norm is dispatched through the
five window addresses. Each encounter has an independent finite block,
and reached outputs retain the exact verified prime powers. -/
noncomputable section
namespace LatePrivateSourceList

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily marked)
open MainPrivateGenusLimit (Rough)
open MainRoutedSchedule (Tagged)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open MainPrivateScreenReports (State launchable)
open LateMainSourceFirstStep (Child)
open LateMainSourceCleanPoint (Bad fails)
open LateMainSourceNorm (Supported)
open LateMainSourceSearch (NextPrice Address run)
open PrivateFactorSearchLoop (slot)
open PrivateWindowMinimum (represented)
open LatePrivateSourceCoverage (mask)
open KalaiClassLaw (Reduced)
open NativeLateMainJointLaw (Tape)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open scoped Topology Classical
set_option maxRecDepth 25000
set_option maxHeartbeats 9500000

abbrev Block (k N Q r : ℕ) (C : Fin 5→Type) (p : ℕ) :=
  Address k N (slot N p) p Q r (C (slot N p))

abbrev Tapes (k N Q r : ℕ) (C : Fin 5→Type) (fs : SmallPart.Factors) :=
  PrivateFactorSearchLoop.Coins (Block k N Q r C) fs

def source (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) {C : Fin 5→Type}
    (descend : ∀(i : Fin 5) (q : ℕ),ZMod q→C i→Outcome N Word)
    (p : ℕ) (ts : Block k N Q r C p) : Outcome N Word :=
  run k N (slot N p) n p Q r f xs fieldBad (descend (slot N p)) ts

def execute (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) {C : Fin 5→Type}
    (descend : ∀(i : Fin 5) (q : ℕ),ZMod q→C i→Outcome N Word)
    (fs : SmallPart.Factors) (ts : Tapes k N Q r C fs) : Outcome N (List ((ℕ×ℕ)×Word)) :=
  PrivateFactorSearchLoop.run (Block k N Q r C) (source k N n Q r f xs fieldBad descend) fs ts

theorem recorded {k N n Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) {C : Fin 5→Type}
    (descend : ∀(i : Fin 5) (q : ℕ),ZMod q→C i→Outcome N Word)
    (fs : SmallPart.Factors) (ts : Tapes k N Q r C fs) (ws : List ((ℕ×ℕ)×Word))
    (done : execute k N n Q r f xs fieldBad descend fs ts=.row ws) : ws.map Prod.fst=fs :=
  PrivateFactorSearchLoop.recorded _ _ _ _ _ done

theorem trace {N : ℕ} {W : Type} (T : ℕ→Type) (search : (p : ℕ)→T p→Outcome N W)
    (fs : SmallPart.Factors) (bits : PrivateFactorSearchLoop.Coins T fs)
    {ws : List ((ℕ×ℕ)×W)} (returned : PrivateFactorSearchLoop.run T search fs bits=.row ws)
    (record : (ℕ×ℕ)×W) (mem : record∈ws) :
    record.1∈fs ∧ ∃coins,search record.1.1 coins=.row record.2 := by
  induction fs generalizing ws with
  | nil =>
    cases returned
    simp only [List.not_mem_nil] at mem
  | cons pe ps ih =>
    obtain ⟨head,tail⟩:=bits
    cases seen : search pe.1 head with
    | failed => simp only [PrivateFactorSearchLoop.run,seen] at returned; cases returned
    | factor d p => simp only [PrivateFactorSearchLoop.run,seen] at returned; cases returned
    | row w =>
      cases hd : PrivateFactorSearchLoop.run T search ps tail with
      | failed => simp only [PrivateFactorSearchLoop.run,seen,hd,PrivateFactorSearchLoop.consReturned] at returned; cases returned
      | factor d p => simp only [PrivateFactorSearchLoop.run,seen,hd,PrivateFactorSearchLoop.consReturned] at returned; cases returned
      | row more =>
        simp only [PrivateFactorSearchLoop.run,seen,hd,PrivateFactorSearchLoop.consReturned,Outcome.row.injEq] at returned
        subst ws
        rcases List.mem_cons.mp mem with h|h
        · subst record
          exact ⟨List.mem_cons_self,head,seen⟩
        · obtain ⟨inside,t,result⟩:=ih tail hd h
          exact ⟨List.mem_cons_of_mem _ inside,t,result⟩


end LatePrivateSourceList
