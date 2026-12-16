module

public import BitTapeScaleMathMove

@[expose] public section

/-! One load of the fixed scalar and one complete column pass.
The modulus is read from high to low and rewound after every column. -/
namespace BitTape.Column
open BitTape.ScaleMath (feedback shiftBits)
open BitTape.ScaleRun (maskRow)
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

def tally (k : ℕ) : L := List.replicate k .mark

theorem load (u : List Bool) (s m a y z : L) (p : ℕ) :
    Run .start (bank (maskRow u++s) m a [] [] y (tally p) z [])
        .turn (bank s m ((maskRow u).reverse++a) [] [] ((bits u).reverse++y)
          (tally (p+u.length)) z []) (u.length+1) := by
  induction u generalizing a y p with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons b u ih =>
    have t : Run .start (bank (maskRow (b::u)++s) m a [] [] y (tally p) z [])
        .start (bank (maskRow u++s) m (.bit b::a) [] [] (.bit b::y) (tally (p+1)) z []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [maskRow,bits,show p+1+u.length=p+(u.length+1) by omega,Nat.add_comm 1] using
      t.trans (ih (.bit b::a) (.bit b::y) (p+1))

theorem begin_row (u : List Bool) (s m a z : L) :
    Run .start (bank (maskRow u++s) m a [] [] [] [] z [])
        .test (bank s m ((maskRow u).reverse++a) [] (bits u) [] (tally u.length) z [])
        (2*u.length+2) := by
  have l := load u s m a [] z 0
  simp only [List.append_nil, Nat.zero_add] at l
  have b := turn s m ((maskRow u).reverse++a) (bits u).reverse [] (tally u.length) z
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  exact (l.trans b).mono (by simp [bits]; omega)

theorem write_column (s m a x y n z : L) :
    Run .emit (bank s m a [] x y n z [])
        .emit (bank s m a [] [] (x.reverse++y) n (x.reverse++z) []) x.length := by
  induction x generalizing y z with
  | nil => exact .refl _ _
  | cons c x ih =>
    have t : Run .emit (bank s m a [] (c::x) y n z [])
        .emit (bank s m a [] x (c::y) n (c::z) []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [Nat.add_comm 1] using t.trans (ih (c::y) (c::z))

theorem shift_pass (r : Bool) (ms t : List Bool) (len : ms.length=t.length+1)
    (s a b x n z : L) :
    Run (.shift r) (bank s (bits ms) a b x (bits t) n z [])
        .back (bank s [] a ((bits ms).reverse++b)
          ((bits (List.zipWith (feedback r) ms (t++[false]))).reverse++x) [] n z [])
        (ms.length+1) := by
  induction t generalizing ms b x with
  | nil =>
    obtain _|⟨u,ms⟩ := ms
    · simp at len
    have : ms=[] := by simpa using len
    subst ms
    have step : Run (.shift r) (bank s (bits [u]) a b x [] n z [])
        (.shift r) (bank s [] a (.bit u::b) (.bit (feedback r u false)::x) [] n z []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    exact step.trans (.one rfl (by intro i; cases i <;> rfl))
  | cons d t ih =>
    obtain _|⟨u,ms⟩ := ms
    · simp at len
    have l : ms.length=t.length+1 := Nat.succ.inj len
    have step : Run (.shift r) (bank s (bits (u::ms)) a b x (bits (d::t)) n z [])
        (.shift r) (bank s (bits ms) a (.bit u::b) (.bit (feedback r u d)::x) (bits t) n z []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [bits,Nat.add_comm 1] using step.trans (ih ms l (.bit u::b) (.bit (feedback r u d)::x))

theorem one_column (ms u : List Bool) (len : ms.length=u.length) (pos : 0<u.length)
    (s a z : L) (p : ℕ) :
    Run .test (bank s (bits ms) a [] (bits u) [] (tally (p+1)) z [])
        .test (bank s (bits ms) a [] (bits (shiftBits ms u)) [] (tally p)
          ((maskRow u).reverse++z) []) (3*u.length+4) := by
  have tick : Run .test (bank s (bits ms) a [] (bits u) [] (tally (p+1)) z [])
      .emit (bank s (bits ms) a [] (bits u) [] (tally p) z []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have emit := tick.trans (write_column s (bits ms) a (bits u) [] (tally p) z)
  cases rev : u.reverse with
  | nil => simp [List.reverse_eq_nil_iff.mp rev] at pos
  | cons r t =>
    have count : ms.length=t.length+1 := by
      simpa [len] using congrArg List.length rev
    have b : (bits u).reverse = .bit r :: bits t := by simp [bits,←List.map_reverse,rev]
    rw [List.append_nil,b] at emit
    have go : Run .emit (bank s (bits ms) a [] [] (.bit r::bits t) (tally p)
        ((.bit r::bits t)++z) [])
        (.shift r) (bank s (bits ms) a [] [] (bits t) (tally p) ((maskRow u).reverse++z) []) 1 := by
      rw [maskRow,List.reverse_append,b]
      exact .one rfl (by intro i; cases i <;> rfl)
    have shift := shift_pass r ms t count s a [] [] (tally p) ((maskRow u).reverse++z)
    rw [List.append_nil,List.append_nil] at shift
    have clear := back s [] a (bits ms).reverse
      (bits (List.zipWith (feedback r) ms (t++[false]))).reverse (tally p) ((maskRow u).reverse++z)
    rw [List.reverse_reverse,List.append_nil] at clear
    have run := (((emit.trans go).trans shift).trans clear)
    have eq : bits (shiftBits ms u) =
        (bits (List.zipWith (feedback r) ms (t++[false]))).reverse := by
      simp [shiftBits,rev,bits]
    rw [eq]
    exact run.mono (by simp [bits,len];omega)

end BitTape.Column
#print axioms BitTape.Column.one_column
