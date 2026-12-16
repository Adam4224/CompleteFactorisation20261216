module

public import BitXUncutStable

@[expose] public section

/-! Detect the exact demand of a stopped reader using only a computable
cursor with a short-block bound. A sentinel is deterministic work space.
It does not inspect any fair bit beyond the supplied prefix. -/
namespace BitXUncut

open BitXCursor (Input Agrees read_prefix)
open FairStoppedSuffix (Reader)

set_option autoImplicit false
variable {α : Type*} {p : Input α} {r : Reader α} {B : ℕ}

/-- A successful parse that leaves a full margin is trustworthy even when
the whole word is shorter than the agreement threshold. -/
theorem guarded_iff (safe : Stable B p) (agree : Agrees r p)
    {w z : List Bool} {a : α} (room : B ≤ z.length) :
    p w = some (a,z) ↔ r.read w = some (a,z) := by
  obtain ⟨K,same⟩ := agree
  let extra := List.replicate K false
  have long : K ≤ (w++extra).length := by simp [extra]
  have plenty : B ≤ (z++extra).length := by rw [List.length_append]; omega
  constructor
  · intro seen
    obtain ⟨u,split,replay⟩ := safe w a z seen
    have extended : r.read (w++extra) = some (a,z++extra) := by
      rw [same _ long,split,List.append_assoc]
      exact replay room _ plenty
    obtain ⟨v,part,_,stop⟩ := read_prefix r extended
    rw [←List.append_assoc] at part
    rw [List.append_cancel_right part]
    exact BoundedNativeWord.read_append r v [] a stop z
  · intro seen
    have extended := BoundedNativeWord.read_append r w z a seen extra
    rw [same _ long] at extended
    obtain ⟨u,split,replay⟩ := safe _ _ _ extended
    rw [←List.append_assoc] at split
    rw [List.append_cancel_right split]
    exact replay plenty z room

def stripMargin (B : ℕ) (v : Option (α × List Bool)) : Option (α × List Bool) :=
  v.bind fun (a,z) =>
    if B ≤ z.length then some (a,z.take (z.length-B)) else none

def sentinel (B : ℕ) (p : Input α) : Input α := fun w =>
  stripMargin B (p (w++List.replicate B false))

theorem strip_eq (safe : Stable B p) (agree : Agrees r p) (w : List Bool) :
    stripMargin B (p w) = stripMargin B (r.read w) := by
  cases seen : p w with
  | none =>
    cases rr : r.read w with
    | none => rfl
    | some x =>
      obtain ⟨a,z⟩ := x
      by_cases enough : B ≤ z.length
      · rw [(guarded_iff safe agree enough).mpr rr] at seen; contradiction
      · simp only [stripMargin,Option.bind_none,Option.bind_some,ite_eq_right enough]
  | some x =>
    obtain ⟨a,z⟩ := x
    by_cases enough : B ≤ z.length
    · rw [(guarded_iff safe agree enough).mp seen]
    cases rr : r.read w with
    | none => simp only [stripMargin,Option.bind_none,Option.bind_some,ite_eq_right enough]
    | some y =>
      obtain ⟨b,t⟩ := y
      by_cases room : B ≤ t.length
      · rw [←seen,(guarded_iff safe agree room).mpr rr]
      · simp only [stripMargin,Option.bind_some,ite_eq_right enough,ite_eq_right room]

theorem strip_read (r : Reader α) (w pad : List Bool) :
    stripMargin pad.length (r.read (w++pad)) = r.read w := by
  induction r generalizing w with
  | done a =>
    simp [Reader.read,stripMargin]
  | draw l u il iu =>
    cases w with
    | nil =>
      cases seen : (Reader.draw l u).read pad with
      | none => simp [stripMargin,seen,Reader.read]
      | some v =>
        obtain ⟨a,z⟩ := v
        have short : z.length < pad.length := by
          cases pad with
          | nil => contradiction
          | cons b rest =>
            cases b with
            | false =>
              obtain ⟨v,split,_,_⟩ := read_prefix l (w:=rest) seen
              rw [List.length_cons,split,List.length_append]; omega
            | true =>
              obtain ⟨v,split,_,_⟩ := read_prefix u (w:=rest) seen
              rw [List.length_cons,split,List.length_append]; omega
        rw [List.nil_append,seen]
        simp only [stripMargin,Option.bind_some,ite_eq_right (Nat.not_le.mpr short),Reader.read]
    | cons b w =>
      cases b with
      | false => exact il w
      | true => exact iu w

/-- Equality on every finite prefix, not just after a common threshold.
Outer none means another draw is needed. The result type may itself encode
a negative answer, which remains a confirmed return. -/
theorem sentinel_exact (safe : Stable B p) (agree : Agrees r p) : sentinel B p = r.read := by
  funext w
  rw [sentinel,strip_eq safe agree]
  simpa only [List.length_replicate] using strip_read r w (List.replicate B false)

end BitXUncut

set_option linter.hashCommand false in
#print axioms BitXUncut.sentinel_exact
