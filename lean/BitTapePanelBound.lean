module

public import BitTapePanelReserve
public import BitTapeRestartRun

@[expose] public section

noncomputable section
namespace BitTape.Panel
open BitTape.Compact (Stack bin)
open BitXHeap (Safe)
open NativeLiteralPrimeTest (test)
open BitZFair (law readPrefix)
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

def valid (N : ℕ) (s : Store Stack Cell) := ∃ u, s=win N u ∧
  match u with
  | none => test N=true
  | some d => Safe N d

theorem bound (P : Engine) {N : ℕ} (pos : 0<N) :
    Restart.Bound (sample P) .flag .x (start N) (2*cap P N) (valid N) := by
  constructor
  · change bin N ≠ []
    intro h
    have e : 0<N.size := Nat.lt_size.mpr (by rw [pow_zero];omega)
    rw [←Compact.bin_len,h] at e
    contradiction
  · intro w
    obtain ⟨a,b⟩ := sample_exec P N pos w
    refine ⟨_,_,_,a,b,Nat.mul_le_mul_left _ (capped P pos w),?_⟩
    cases h : reply P N w with
    | none => rw [ite_eq_right (by intro e;cases e)];rfl
    | some u =>
      rw [ite_eq_left (by rfl)]
      exact ⟨rfl,u,rfl,by cases u <;> exact reply_safe pos h⟩

def probability (P : Engine) (N : ℕ) :=
  Retry.success (Restart.trial (sample P) .flag) Status.accept
    (Restart.initial (sample P) (start N)) (2*cap P N+1)

theorem prob_eq (P : Engine) {N : ℕ} (pos : 0<N) :
    probability P N = law.real {w | (reply P N w).isSome=true} := by
  unfold probability Retry.success
  congr 1
  ext w
  obtain ⟨a,b⟩ := sample_exec P N pos w
  simp only [Set.mem_ofPred_eq,Restart.attempt a b (Nat.mul_le_mul_left 2 (capped P pos w)) .flag]
  cases reply P N w <;> simp [answer,start,load,win,Compact.setup]

theorem prob_prime (P : Engine) {N : ℕ} (pos : 0<N) (h : test N=true) :
    probability P N = 1 := by
  rw [prob_eq P pos]
  simp [reply,h,probReal_univ]

theorem prob_le (P : Engine) (N : ℕ) : probability P N ≤ 1 := by
  unfold probability Retry.success
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem prefix_eq {w : Stream} {x : List Bool} {n : ℕ} (h : Draw.Covers w 0 x) (e : x.length=n) :
    readPrefix n w=x :=
  Draw.covers_eq (covers w n) h (by simp [readPrefix,e])

end BitTape.Panel
#print axioms BitTape.Panel.prob_eq
