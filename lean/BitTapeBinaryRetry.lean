module

public import BitTapeRetryTransfer
public import BitTapeBinaryWatch

@[expose] public section

/-! Retry directly from a compact, reusable binary deadline. All fair
and work tapes come back to their prescribed call boundaries. -/
namespace BitTape.BinaryRetry
open BinaryWatch (start finish result price)
open Watch (ticks ticks_min)
open MeasureTheory BitZFair
open Retry (good nextStream success)
open scoped ENNReal
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool)
    (x : Watch.Inner I Q) (n : ℕ)

def trial := BinaryWatch.machine M accept (some x.control)

theorem pass (w : Stream) (h : good M accept x n w) :
    (trial M accept x).Halts w (start x n) (finish (M.after x n w) n)
      (price n (ticks M w x n)) := by
  have a := BinaryWatch.cap M accept (some x.control) w x n
  have e : result M accept w x n=finish (M.after x n w) n := by
    unfold result Watch.restored
    rw [ite_eq_left (show Watch.keep M accept (M.after x n w).control=true from h)]
  rw [e] at a
  exact a.halts h

theorem restart (zero : x.cursor=0) (w : Stream) (h : ¬good M accept x n w) :
    ∃ r ≤ price n (ticks M w x n), (trial M accept x).after (start x n) (r+1) w =
      (start x n).offset (M.after x n w).cursor := by
  obtain ⟨r,le,eq⟩ := BinaryWatch.cap M accept (some x.control) w x n
  refine ⟨r,le,?_⟩
  have bad : Watch.keep M accept (M.after x n w).control=false := Bool.eq_false_iff.mpr h
  let z := {M.after x n w with tapes:=x.tapes}
  have e : result M accept w x n=finish z n := by simp [result,Watch.restored,bad,z]
  rw [Machine.after,trial,Function.iterate_succ_apply',eq,e,
    BinaryWatch.again M accept w z n x.control bad]
  have a : (start x n).cursor=0 := zero
  unfold State.offset
  rw [a]
  rfl

theorem resumed (w : Stream) (u r : ℕ)
    (eq : (trial M accept x).after (start x n) r w=(start x n).offset (M.after x n w).cursor) :
    (trial M accept x).after (start x n) (u+r) w =
      ((trial M accept x).after (start x n) u (nextStream M x n w)).offset (M.after x n w).cursor := by
  unfold Machine.after at eq ⊢
  rw [Function.iterate_add_apply,eq]
  exact Machine.after_offset _ _ _ _ _

theorem transfer (zero : x.cursor=0) :
    Retry.Affine M accept x n (trial M accept x) (start x n) 26 (8*n.size+3) := by
  let R := trial M accept x
  constructor
  · intro w h d
    obtain ⟨stop,t,le,e,_⟩ := pass M accept x n w h
    have u : ticks R w (start x n) d ≤ t := ticks_min R w _ (by
      change R.after _ t _ = _ at e
      rw [e]
      exact stop)
    unfold price at le
    unfold R at u
    omega
  · intro w h d
    obtain ⟨r,le,eq⟩ := restart M accept x n zero w h
    let z := start x n
    let v := nextStream M x n w
    let t := ticks R v z d
    have bd : ticks R w z d ≤ t+(r+1) := by
      by_cases early : t<d
      · apply ticks_min
        rw [resumed M accept x n w t _ eq]
        exact Watch.ticks_early R v z early
      · exact (Watch.ticks_le _ _ _ _).trans (by omega)
    unfold price at le
    change ticks R w z d ≤ 26*ticks M w x n + _ + t
    omega

theorem summary (zero : x.cursor=0) {q : ℝ} (pos : 0<q) (ok : q≤success M accept x n) (p : ℕ) :
    let R := trial M accept x
    let init := (start x n).offset p
    law (R.terminates init)=1 ∧ R.expected init ≠ ∞ ∧
      (R.expected init).toReal ≤ (26*(M.meanCap x n).toReal+8*n.size+3)/q := by
  have h := (transfer M accept x n zero).summary pos ok p
  push_cast at h
  simpa only [add_assoc] using h

theorem fresh (zero : x.cursor=0) {q : ℝ} (pos : 0<q) (ok : q≤success M accept x n) (p : ℕ)
    {S : Set Stream} (hs : MeasurableSet S) :
    law ((trial M accept x).returnsTail ((start x n).offset p) (fun _ => Set.univ) S)=law S :=
  Machine.fair_suffix _ _ (summary M accept x n zero pos ok p).1 hs

end BitTape.BinaryRetry
#print axioms BitTape.BinaryRetry.summary
#print axioms BitTape.BinaryRetry.fresh
