module

public import BitTapeOrderTripleLayout

@[expose] public section

/-! A reusable bounded scan. Success stops before another callback
and every exit resets the local counter to zero for the next invocation. -/
namespace BitTape.Order.Triples
open BitTape.Order.Stream (L)
open LiteralPublicOrder BitPublicLiftClock
open Counter (counter)
open BitPublicOrderClock (Run)

def loop (l : Level) (P : Block Wide) := (P.seq (inc l)).loop (go l)
def layer (l : Level) (P : Block Wide) := (mark l).seq ((loop l P).seq (reset l))

def Trial (m : Store Wide Cell) (l : Level) (d C : ℕ) (P : Block Wide) (f : ℕ→Run (Option Word)) : Prop :=
  ∀ i, i<2^d → P.Exec (frame m l d i [] [.mark]) (frame m l d i (Seed.result (f i).1) [.mark]) (C*(f i).2)

def Present (d : ℕ) (f : ℕ→Run (Option Word)) : Prop :=
  ∀ i a, i<2^d → (f i).1=some a → Seed.result (some a)≠[]

private theorem scan_pos (A : ℕ) (f : ℕ→Run (Option Word)) (i n : ℕ) :
    0<(scanRun A f i n).2 := by
  cases n
  · simp [scanRun]
  · unfold scanRun
    cases h : (f i).1 <;> simp [h]

theorem loop_exec {m : Store Wide Cell} {l : Level} {d C : ℕ} {P : Block Wide} {f : ℕ→Run (Option Word)}
    (limit : 2*d+7≤C) (trial : Trial m l d C P f) (present : Present d f)
    (A i fuel : ℕ) (endOf : i+fuel=2^d) :
    ∃ j, (loop l P).Exec (frame m l d i [] (Counter.Inc.active (decide (i<2^d)) []))
      (frame m l d j (Seed.result (scanRun A f i fuel).1) []) (C*(scanRun A f i fuel).2) := by
  induction fuel generalizing i with
  | zero =>
    have no : ¬i<2^d := by omega
    have stay : (loop l P).Exec (frame m l d i [] []) (frame m l d i [] []) 1 :=
      Block.exit (P.seq (inc l)) (i:=go l) (m:=frame m l d i [] []) (flag_frame ..)
    refine ⟨i,?_⟩
    simp only [scanRun,Seed.result,no,decide_false,Counter.Inc.active,Bool.false_and,Bool.false_eq_true,ite_false]
    have fee : C ≤ C*(A+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact stay.mono (by omega)
  | succ fuel ih =>
    have fit : i<2^d := by omega
    have step := (trial i fit).seq (inc_exec m l fit (Seed.result (f i).1))
    have ask : frame m l d i [] [.mark] (go l)≠[] := by rw [flag_frame]; decide
    have fee : C ≤ C*(A+1) := Nat.le_mul_of_pos_right _ (by omega)
    have choose : Counter.Inc.active (decide (i<2^d)) []=[.mark] := by simp [Counter.Inc.active,fit]
    rw [choose]
    cases found : (f i).1 with
    | none =>
      obtain ⟨j,tail⟩ := ih (i+1) (by omega)
      refine ⟨j,?_⟩
      rw [scanRun,found]
      rw [found] at step
      have h := Block.Exec.iter step ask tail
      refine h.mono ?_
      simp only [Counter.Inc.price,Nat.mul_add]
      omega
    | some a =>
      refine ⟨i+1,?_⟩
      rw [scanRun,found]
      have ans := present i a fit found
      have stop : Counter.Inc.active (decide (i+1<2^d)) (Seed.result (some a))=[] := by
        cases e : Seed.result (some a) with
        | nil => exact (ans e).elim
        | cons c cs => simp [Counter.Inc.active]
      rw [found,stop] at step
      have exit : (loop l P).Exec (frame m l d (i+1) (Seed.result (some a)) [])
          (frame m l d (i+1) (Seed.result (some a)) []) 1 :=
        Block.exit (P.seq (inc l)) (i:=go l) (m:=frame m l d (i+1) (Seed.result (some a)) []) (flag_frame ..)
      have h := Block.Exec.iter step ask exit
      refine h.mono ?_
      simp only [Counter.Inc.price,Nat.mul_add]
      omega

def layerPrice (C d : ℕ) : ℕ := C+4*d+10

theorem layer_exec {m : Store Wide Cell} {l : Level} {d C : ℕ} {P : Block Wide} {f : ℕ→Run (Option Word)}
    (limit : 2*d+7≤C) (trial : Trial m l d C P f) (present : Present d f)
    (template : m zero=counter d 0) (A : ℕ) :
    (layer l P).Exec (frame m l d 0 [] [])
      (frame m l d 0 (Seed.result (scanRun A f 0 (2^d)).1) [])
      (layerPrice C d*(scanRun A f 0 (2^d)).2) := by
  obtain ⟨j,h⟩ := loop_exec limit trial present A 0 (2^d) (by simp)
  have go : Counter.Inc.active (decide (0<2^d)) []=[.mark] := by simp [Counter.Inc.active]
  rw [go] at h
  have e := reset_exec m l (i:=j) template (Seed.result (scanRun A f 0 (2^d)).1)
  refine ((mark_exec m l d).seq (h.seq e)).mono ?_
  have charge := Nat.mul_le_mul_left (4*d+10) (Nat.succ_le_of_lt (scan_pos A f 0 (2^d)))
  simp only [layerPrice,Nat.add_mul,Nat.mul_one] at charge ⊢
  omega

theorem scan_present {A d : ℕ} {f : ℕ→Run (Option Word)} (h : Present d f) :
    ∀ a,(scanRun A f 0 (2^d)).1=some a → Seed.result (some a)≠[] := by
  intro a found
  rw [scan_value] at found
  obtain ⟨i,_,fit,ex⟩ := PublicSquareSeedCounter.scan_returns _ _ _ _ found
  exact h i a (by simpa using fit) ex

end BitTape.Order.Triples
