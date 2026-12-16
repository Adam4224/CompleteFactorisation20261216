module

public import BitXCursorHeapAppend
public import BitXHeapRegs
public import BitXStop

@[expose] public section

/-! Binary input format and counted deterministic segments for a batched
experiment that supplies one word to the fixed tree evaluator. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree
open BitXCursor.Heap (advance act_pc straight straight_pc step_act step_equal step_test)
open BitXStop (Path coins)

def tagged : Word → Word
  | [] => []
  | b :: bs => true :: b :: tagged bs

def packedWord (k B : ℕ) : Word :=
  tagged (encode k.size k) ++ [false] ++ encode B.size B ++ [true]

def pack (k B : ℕ) : ℕ := value (packedWord k B)

@[simp] theorem tagged_length (w : Word) : (tagged w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [tagged,List.length_cons,ih]; omega

theorem size_high_bit (w : Word) : (value (w ++ [true])).size = w.length+1 := by
  have upper := value_bound (w ++ [true])
  have atLeast : 2^w.length ≤ value (w ++ [true]) := by
    rw [value_append]
    simp [value]
  have noMore : (value (w ++ [true])).size ≤ w.length+1 := by
    apply Nat.size_le.mpr
    simpa only [List.length_append,List.length_singleton] using upper
  have more : w.length < (value (w ++ [true])).size := by
    by_contra! short
    have h : 2^(value (w ++ [true])).size ≤ 2^w.length :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) short
    exact (Nat.lt_size_self _).not_ge (atLeast.trans' h)
  omega

theorem size_pack (k B : ℕ) : (pack k B).size = 2*k.size+B.size+2 := by
  simp only [pack,packedWord,size_high_bit,List.length_append,tagged_length,encode_length,List.length_singleton]
  omega

theorem pack_word (k B : ℕ) : encode (pack k B).size (pack k B) = packedWord k B := by
  have len : (pack k B).size = (packedWord k B).length := by
    rw [size_pack]
    simp only [packedWord,List.length_append,tagged_length,encode_length,List.length_singleton]
    omega
  rw [len]
  exact encode_value _

namespace Op

def relabel {r a b : ℕ} (f : Fin a → Fin b) : BitXHeap.Op r a → BitXHeap.Op r b
  | .fail => .fail
  | .answer => .answer
  | .act op q => .act op (f q)
  | .test i q r => .test i (f q) (f r)
  | .equal i j q r => .equal i j (f q) (f r)
  | .draw i q => .draw i (f q)

end Op

variable {l : ℕ} {P : Program 32 l} {s t u : State 32 l}

def BoundedSteps (P : Program 32 l) (n : ℕ) (s t : State 32 l) : Prop :=
  ∃ i ≤ n, Steps P i s t

theorem BoundedSteps.trans {a b : ℕ} (h : BoundedSteps P a s t) (g : BoundedSteps P b t u) :
    BoundedSteps P (a+b) s u := by
  obtain ⟨i,hi,first⟩ := h
  obtain ⟨j,hj,last⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,first.trans last⟩

theorem BoundedSteps.weaken {a b : ℕ} (h : BoundedSteps P a s t) (room : a ≤ b) :
    BoundedSteps P b s t := by
  obtain ⟨i,hi,run⟩ := h
  exact ⟨i,hi.trans room,run⟩

theorem BoundedSteps.ofSteps {n : ℕ} (h : Steps P n s t) : BoundedSteps P n s t :=
  ⟨n,le_rfl,h⟩

theorem BoundedSteps.one (h : step P s = .work 0 t) : BoundedSteps P 1 s t :=
  ⟨1,le_rfl,.cons h (.refl _)⟩

theorem BoundedSteps.act {a : Act 32} {i j : Fin l}
    (pc : s.pc = i) (code : P.code i = .act a j) : BoundedSteps P 1 s (advance s a j) :=
  .one (step_act (pc.symm ▸ code))

theorem BoundedSteps.equal_yes {i j k : Fin l} {r tReg : Fin 32}
    (pc : s.pc = i) (code : P.code i = .equal r tReg j k) (h : s.ptr r = s.ptr tReg) :
    BoundedSteps P 1 s {s with pc := k} := .one (by simpa only [ite_eq_left h] using step_equal pc code)

theorem BoundedSteps.equal_no {i j k : Fin l} {r tReg : Fin 32}
    (pc : s.pc = i) (code : P.code i = .equal r tReg j k) (h : s.ptr r ≠ s.ptr tReg) :
    BoundedSteps P 1 s {s with pc := j} := .one (by simpa only [ite_eq_right h] using step_equal pc code)

theorem BoundedSteps.test {i j k : Fin l} {r : Fin 32}
    (pc : s.pc = i) (code : P.code i = .test r j k) :
    BoundedSteps P 1 s {s with pc := if s.bits r then k else j} := .one (step_test pc code)

theorem straight_steps (as : List (Act 32)) (pc : ℕ → Fin l) (entry : s.pc = pc 0)
    (code : ∀ i, ∀ hi : i < as.length, P.code (pc i) = .act as[i] (pc (i+1))) :
    Steps P as.length s {straight as s with pc := pc as.length} := by
  induction as generalizing s pc with
  | nil =>
    simp only [straight,List.length_nil,← entry]
    exact .refl _
  | cons a as ih =>
    have head : P.code s.pc = .act a (pc 1) := by rw [entry]; exact code 0 (by simp)
    have tail := ih (s := advance s a (pc 1)) (fun i => pc (i+1)) rfl
      (fun i hi => code (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi))
    simpa only [advance,straight,straight_pc,List.length_cons] using (Steps.cons (step_act head) tail)

theorem prepend_work {i : ℕ} {tr : List (Option Bool)} {a : Option ℕ}
    (h : Steps P i s t) (k : Path (step P) t tr a) :
    Path (step P) s (List.replicate i none ++ tr) a := by
  induction h with
  | refl => exact k
  | cons e _ ih => exact .work e (ih k)

@[simp] theorem coins_work (n : ℕ) (tr : List (Option Bool)) :
    coins (List.replicate n none ++ tr) = coins tr := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

end BitYBatch
