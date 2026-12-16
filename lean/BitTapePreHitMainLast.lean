module

public import BitTapePreHitMainJoinedPaid
public import BitTapeCompareGuard

@[expose] public section

/-! On a winning history, rational failure and failed field traversal
are impossible. A public factor is final even if the private lookup
would fail. Only an ordinary public residue needs comparison. -/
noncomputable section
namespace BitTape.PreHit.Main.Joined
open BitYBackend (Call Final Rate)
open BitTape.Pick
open BitTape.Pick.Finish (m n)
open BitTape.Pick.Live (actual)
open BitTape.Rational
open BitTape.Law (seeds)
open SparseSolverField (width)
open LateAuxiliarySchedule (base)
open BitSparseCost (front canonical)
open Exact (first widthKey)
open KalaiExactCoin (Word value encode)
open LiteralSparsePacket (write)
open Filter
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 200000
variable {k N j : ℕ} {tail : List Bool}

open BitPublicBackendClock (itineraryRun runRows)
open BitPublicFinalClock (foldRun compareRun finish)
open ReachedVerifiedFactorOutput (Factor)
open MainInternalChildLoop (Outcome)
variable [NeZero N] (z : Final k N)

def route (u : ZMod N) : Outcome N (ZMod N) :=
  (itineraryRun 0 z.call.archive z.call.F z.call.ids (LiteralArchiveSquare.itinerary N.size) u).1

def Last (d : Factor N) : Prop :=
  rational z=.factor d.val d.property ∨
  ∃ a, rational z=.row a ∧
    (route z a=.factor d.val d.property ∨
    ∃ r v, route z a=.row v ∧ scalar z=some r ∧ r^2=v^2 ∧
       (compareRun 0 r v).1=some d)

omit [NeZero N] in
theorem public_eq :
    (runRows 0 z.call.archive z.call.F z.call.ids).1=
    match rational z with
    | .failed => .failed
    | .factor d h => .factor d h
    | .row a => route z a := by
  unfold runRows
  dsimp only
  generalize h : rational z = q
  unfold rational Build.Live.outcome BitPublicBackendReserve.entries at h
  rw [h]
  cases q <;> rfl

theorem dichotomy {d : Factor N} (done : Main.Stage.Completed z d) : Last z d := by
  unfold Main.Stage.Completed finish at done
  dsimp only at done
  have eq := public_eq z
  unfold BitYBackend.Call.ids at eq
  rw [eq] at done
  unfold Last
  cases h : rational z with
  | failed => rw [h] at done;cases done
  | factor a p =>
    rw [h] at done
    have he : (⟨a,p⟩ : Factor N)=d := Option.some.inj done
    subst d
    exact .inl rfl
  | row a =>
    rw [h] at done
    dsimp only at done
    refine .inr ⟨a,rfl,?_⟩
    cases hh : route z a with
    | failed => rw [hh] at done; cases done
    | factor b p =>
      rw [hh] at done
      have he : (⟨b,p⟩ : Factor N)=d := Option.some.inj done
      subst d
      exact .inl rfl
    | row v =>
      rw [hh] at done
      dsimp only at done
      cases hfold : scalar z with
      | none =>
        change (foldRun 0 z.start (LiteralSelectedRows.absolute z.call.archive
           (LiteralSelectedRows.pickRows z.call.archive z.call.payload)) z.scalars).1=none at hfold
        rw [hfold] at done
        cases done
      | some r =>
        refine .inr ⟨r,v,rfl,rfl,?_⟩
        change (foldRun 0 z.start (LiteralSelectedRows.absolute z.call.archive
           (LiteralSelectedRows.pickRows z.call.archive z.call.payload)) z.scalars).1=some r at hfold
        rw [hfold] at done
        dsimp only at done
        by_cases sq : r^2=v^2
        · rw [ite_eq_left sq] at done
          exact ⟨sq,done⟩
        · rw [ite_eq_right sq] at done
          cases done

end BitTape.PreHit.Main.Joined
#print axioms BitTape.PreHit.Main.Joined.dichotomy
