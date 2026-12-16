module

public import FairFactoredInterval

@[expose] public section

/-! Astra 6.2. The retry multiplier measures the real native factored
interval cursor, including its point of return in the original tape. -/
namespace LiteralIntervalRetry
open FairStoppedSuffix FairStoppedSuffix.Reader KalaiBinaryClassCursor FairFactoredInterval
open FairKalaiRelativeAtoms KalaiPhysicalFactored

theorem consumed {α : Type*} (t : Reader α) (w rest : List Bool) (a : α) (h : t.read w=some (a,rest)) :
    w.length≤rest.length+t.depth := by
  induction t generalizing w with
  | done x => simp only [Reader.read,Option.some.injEq,Prod.mk.injEq] at h;rw [h.2];simp [depth]
  | draw l r il ir =>
    cases w with
    | nil => simp [Reader.read] at h
    | cons b w =>
      cases b
      · have small:=il w h
        simp only [List.length_cons,depth]
        omega
      · have small:=ir w h
        simp only [List.length_cons,depth]
        omega

theorem physical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lo M b t n : ℕ) (w : List Bool)
    (room : n*max ((t+1)*(b*Nat.clog 2 M)) (trial lo M b t).depth≤w.length) :
    (trials (trial lo M b t) n).read w=
      some (erased (retry (factored rh grh lo M b t) n w)) := by
  let F:=factored rh grh lo M b t
  let a:=trial lo M b t
  let B:=max ((t+1)*(b*Nat.clog 2 M)) a.depth
  change n*B≤w.length at room
  change (trials a n).read w=some (erased (retry F n w))
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul] at room
    have roomOne : B≤w.length := (Nat.le_add_left B (n*B)).trans room
    have took : (t+1)*(b*Nat.clog 2 M)≤B := le_max_left _ _
    have one:=FairFactoredInterval.concrete rh grh lo M b t w (took.trans roomOne)
    change a.read w=some (erased (F w)) at one
    cases e : F w with
    | mk result rest =>
      rw [e] at one
      have used:=consumed a w rest (result.map FactorList.values) one
      have dim : a.depth≤B := le_max_right _ _
      have fit : n*B≤rest.length := by omega
      cases result with
      | none => simpa only [trials,execute_bind,one,erased,Option.map_none,retry,e] using ih rest fit
      | some data => simp only [trials,execute_bind,one,erased,Option.map_some,Reader.read,retry,e]

end LiteralIntervalRetry
set_option linter.hashCommand false in
#print axioms LiteralIntervalRetry.physical
