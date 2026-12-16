module

public import BitXUncut
public import BitXCursorReferenceStable
public import BitXUncutClass
public import BitXUncutSentinel

@[expose] public section

/-! Computable finite-prefix test for the attempt. Outer none means that a
draw is pending. A completed failure returns some (none,tail). -/
namespace BitXUncut

open BitXCursor (Agrees read_prefix)
open FairStoppedSuffix (Reader)
open BitDirectJoinedPaidAttempt (reference)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000

def inspect (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (bits : List Bool) : BitSeededFactor.Phase N :=
  if pos : 0<N then
    (BitDirectJoinedPaidAttempt.pre rh grh N pos bits).bind fun (answer,tail) =>
      match answer with
      | some d => some (some d,tail)
      | none => sentinel (margin N) (rough k N rh grh pos) tail
  else some (none,bits)

theorem inspect_preliminary (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)
    {bits tail : List Bool} {d : SmallFactorBranch.Divisor N}
    (hit : PrintedSmallFactorNativeStages.readInput rh grh N pos bits=some (some d,tail)) :
    inspect k N rh grh bits = some (some d,tail) := by
  rw [inspect,dite_eq_left pos,BitDirectJoinedPaidAttempt.pre_eq,hit]
  rfl

theorem inspect_pending (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)
    {bits : List Bool} (pending : PrintedSmallFactorNativeStages.readInput rh grh N pos bits=none) :
    inspect k N rh grh bits = none := by
  rw [inspect,dite_eq_left pos,BitDirectJoinedPaidAttempt.pre_eq,pending]
  rfl

theorem reference_safe (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N)) (C d : ℕ) :
    Stable (margin N) (reference k N rh grh env pool C d) :=
  BitXCursor.reference_stable_at (margin_pos N) k N rh grh env pool C d
    (Blocks.class_safe rh grh N (ReachedEveryProbeTable.classBudget k N))

theorem inspect_exact (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (big : 16≤M N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (C d : ℕ) {r : Reader (Option (BitSeededFactor.Hit N))}
    (agree : Agrees r (reference k N rh grh env pool C d)) :
    inspect k N rh grh = r.read := by
  let safe := reference_safe k N rh grh env pool C d
  rw [← sentinel_exact safe agree]
  by_cases pos : 0<N
  · obtain ⟨rr,hr⟩ := BitXCursor.rough_agrees k N rh grh env pool C d
    let next (a : Option (SmallFactorBranch.Divisor N)) : Reader (Option (BitSeededFactor.Hit N)) :=
      match a with | none => rr | some hit => .done (some hit)
    let q := BitDirectJoinedPaidAttempt.rough_reference k N rh grh env pool C d
    have more (a : Option (SmallFactorBranch.Divisor N)) :
        Agrees (next a) (BitXCursor.afterPre q a) := by
      cases a with
      | none => exact hr
      | some hit => exact BitXCursor.done (some hit)
    have first := (PrintedSmallFactorCursor.reader_eq rh grh N pos).trans
      (PrintedSmallFactorNativeStages.actual rh grh N pos).symm
    have total : Agrees ((PrintedSmallFactorCursor.reader rh grh N pos).bind next)
        (reference k N rh grh env pool C d) := by
      rw [BitXCursor.reference_pos k N rh grh env pool C d pos]
      exact BitXCursor.bind (BitXCursor.of_eq first) more
    have guarded := BitXCursor.rough_stable_at (margin_pos N) k N rh grh env pool C d
      (Blocks.class_safe rh grh N (ReachedEveryProbeTable.classBudget k N))
    rw [sentinel_exact safe total]
    funext bits
    rw [inspect,dite_eq_left pos,BitDirectJoinedPaidAttempt.pre_eq,
      FairStoppedSuffix.Reader.execute_bind,first]
    cases PrintedSmallFactorNativeStages.readInput rh grh N pos bits with
    | none => rfl
    | some x =>
      obtain ⟨a,t⟩ := x
      cases a with
      | some hit => rfl
      | none =>
        change sentinel (margin N) (rough k N rh grh pos) t = rr.read t
        rw [funext (rough_eq k N rh grh pos big env pool C d),sentinel_exact guarded hr]
  · have total : Agrees (.done none) (reference k N rh grh env pool C d) := by
      rw [BitXCursor.reference_zero k N rh grh env pool C d pos]
      exact BitXCursor.done _
    rw [sentinel_exact safe total]
    funext bits
    rw [inspect,dite_eq_right pos]
    rfl

/-- At the exact consumed prefix inspection succeeds. On all its proper
prefixes it requests a draw, even when the eventual answer is negative. -/
theorem inspect_minimal (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (big : 16≤M N) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    {bits tail : List Bool} {a : Option (BitSeededFactor.Hit N)}
    (seen : inspect k N rh grh bits = some (a,tail)) :
    ∃ used : List Bool, bits = used ++ tail ∧
      (∀ rest, inspect k N rh grh (used++rest) = some (a,rest)) ∧
      (∀ n < used.length, inspect k N rh grh (used.take n) = none) := by
  obtain ⟨r,agree⟩ := BitXCursor.reference_agrees k N rh grh env pool 0 0
  rw [inspect_exact k N rh grh big env pool 0 0 agree] at seen ⊢
  obtain ⟨used,split,_,stop⟩ := read_prefix r seen
  refine ⟨used,split,fun rest => BoundedNativeWord.read_append r used [] a stop rest,?_⟩
  intro n lt
  cases early : r.read (used.take n) with
  | none => rfl
  | some x =>
    obtain ⟨b,t⟩ := x
    have extended := BoundedNativeWord.read_append r _ _ _ early (used.drop n)
    rw [List.take_append_drop,stop] at extended
    have len := congrArg List.length (Prod.mk.inj (Option.some.inj extended)).2
    rw [List.length_nil,List.length_append,List.length_drop] at len
    omega

end BitXUncut
set_option linter.hashCommand false in
#print axioms BitXUncut.inspect_minimal
set_option linter.hashCommand false in
#print axioms BitXUncut.inspect_preliminary
