module

public import BitTapeVerifyTranscript

@[expose] public section

/-! Match the raw output against the caller's width by walking the caller's
input once. Discard oversize output and rebuild the retained input. -/
namespace BitTape.Verify.Collect

inductive Stack where
  | x
  | raw
  | d
  | xBack
  | dBack
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.x,.raw,.d,.xBack,.dBack}
  complete i := by cases i <;> simp

inductive PC where
  | scan
  | drain
  | restore (bad : Bool)
  | done (bad : Bool)
  deriving Fintype, DecidableEq

def store (x raw d xBack dBack : List Cell) : Store Stack Cell
  | .x => x
  | .raw => raw
  | .d => d
  | .xBack => xBack
  | .dBack => dBack

def prep (x raw d : List Cell) : Store Stack Cell := store x raw d [] []

def scanCmd (a b : Bool) (raw : Cmd Cell) : Stack → Cmd Cell
  | .x => .pop
  | .raw => raw
  | .xBack => .push (.bit a)
  | .dBack => .push (.bit b)
  | .d => .stay

def restoreCmd (a b bad : Bool) : Stack → Cmd Cell
  | .x => .push (.bit a)
  | .d => if bad then .stay else .push (.bit b)
  | .xBack | .dBack => .pop
  | .raw => .stay

def rule : Rule Stack Cell PC
  | .scan, v =>
    match v .x, v .raw with
    | some (.bit a), some (.bit b) => (.scan, scanCmd a b .pop)
    | some (.bit a), none => (.scan, scanCmd a false .stay)
    | none, none => (.restore false, fun _ => .stay)
    | none, some _ => (.drain, fun _ => .stay)
    | _, _ => (.done true, fun _ => .stay)
  | .drain, v =>
    if (v .raw).isSome then (.drain, fun i => if i = .raw then .pop else .stay)
    else (.restore true, fun _ => .stay)
  | .restore bad, v =>
    match v .xBack, v .dBack with
    | some (.bit a), some (.bit b) => (.restore bad, restoreCmd a b bad)
    | _, _ => (.done bad, fun _ => .stay)
  | .done bad, _ => (.done bad, fun _ => .stay)

theorem stopped (bad : Bool) : Stopped rule (.done bad) := fun _ => rfl

def oversize (x rev : List Bool) : Bool := decide (x.length < rev.length)

def kept (x rev : List Bool) : List Cell := if oversize x rev then [] else bits (padded x.length rev)

def price (n r : ℕ) := 2*n+r+3

private theorem padded_succ_cons (n : ℕ) (b : Bool) (rev : List Bool) :
    padded (n+1) (b :: rev) = b :: padded n rev := by simp [padded]

private theorem padded_succ_nil (n : ℕ) : padded (n+1) [] = false :: padded n [] := by simp [padded,List.replicate_succ]

private theorem drain (raw h g : List Cell) :
    Runs rule .drain (store [] raw [] h g) (.restore true) (store [] [] [] h g) (raw.length+1) := by
  induction raw with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons a raw ih =>
    have step : Runs rule .drain (store [] (a :: raw) [] h g) .drain (store [] raw [] h g) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    exact (step.trans ih).mono (by simp; omega)

theorem scan (x rev : List Bool) (h g : List Cell) :
    Runs rule .scan (store (bits x) (bits rev) [] h g) (.restore (oversize x rev))
      (store [] [] [] ((bits x).reverse ++ h) ((bits (padded x.length rev)).reverse ++ g))
      (x.length+rev.length+2) := by
  induction x generalizing rev h g with
  | nil =>
    cases rev with
    | nil =>
      have step : Runs rule .scan (store [] [] [] h g) (.restore false) (store [] [] [] h g) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      simpa [oversize,bits,padded] using step.mono (by decide : 1 ≤ 2)
    | cons b rev =>
      have step : Runs rule .scan (store [] (bits (b :: rev)) [] h g)
          .drain (store [] (bits (b :: rev)) [] h g) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have all := step.trans (drain (bits (b :: rev)) h g)
      simp only [bits_length] at all
      simpa [oversize,bits,padded,Nat.add_comm 1,Nat.add_assoc] using all
  | cons a x ih =>
    cases rev with
    | nil =>
      have step : Runs rule .scan (store (bits (a :: x)) [] [] h g) .scan
          (store (bits x) [] [] (.bit a :: h) (.bit false :: g)) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have all := step.trans (ih [] (.bit a :: h) (.bit false :: g))
      simp only [List.length_cons,padded_succ_nil]
      simp only [oversize,List.length_nil,Nat.not_lt_zero,decide_false] at all ⊢
      simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at all ⊢
      exact all.mono (by omega)
    | cons b rev =>
      have step : Runs rule .scan (store (bits (a :: x)) (bits (b :: rev)) [] h g) .scan
          (store (bits x) (bits rev) [] (.bit a :: h) (.bit b :: g)) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have all := step.trans (ih rev (.bit a :: h) (.bit b :: g))
      simp only [oversize,List.length_cons,padded_succ_cons,Nat.add_lt_add_iff_right,bits,List.map_cons,
        List.reverse_cons,List.append_assoc,List.singleton_append] at all ⊢
      exact all.mono (by omega)

private theorem restore (x d : List Bool) (w : x.length=d.length) (a b : List Cell) (bad : Bool) :
    Runs rule (.restore bad) (store a [] b (bits x) (bits d))
      (.done bad) (prep ((bits x).reverse ++ a) [] (if bad then b else (bits d).reverse ++ b))
      (x.length+1) := by
  induction x generalizing d a b with
  | nil =>
    have hd : d=[] := List.length_eq_zero_iff.mp w.symm
    subst d
    have step : Runs rule (.restore bad) (store a [] b [] []) (.done bad) (prep a [] b) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    cases bad <;> simpa [bits] using step
  | cons h x ih =>
    cases d with
    | nil => simp at w
    | cons g d =>
      have w' : x.length=d.length := by simpa using w
      have step : Runs rule (.restore bad) (store a [] b (bits (h :: x)) (bits (g :: d)))
          (.restore bad) (store (.bit h :: a) [] (if bad then b else .bit g :: b) (bits x) (bits d)) 1 := by
        cases bad <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
      have all := step.trans (ih d w' (.bit h :: a) (if bad then b else .bit g :: b))
      cases bad <;> simpa [bits,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all

theorem runs (x rev : List Bool) :
    Runs rule .scan (prep (bits x) (bits rev) []) (.done (oversize x rev))
      (prep (bits x) [] (kept x rev)) (price x.length rev.length) := by
  have a := scan x rev [] []
  have b := restore x.reverse (padded x.length rev).reverse (by simp) [] [] (oversize x rev)
  have h (xs : List Bool) : bits xs.reverse = (bits xs).reverse := by simp [bits]
  rw [h,h] at b
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at a b
  exact (a.trans b).mono (by unfold price; omega)

end BitTape.Verify.Collect
