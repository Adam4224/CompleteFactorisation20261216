module

public import BitTapeFieldRound

@[expose] public section

/-! One uniform keyless scalar inverter. No program parameter depends
on the width or on the selected irreducible polynomial. -/
namespace BitTape.FieldInverse
open BitTape.Field (word literal invert_eq)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseRecoveryCodec (Code inverseCode)
open SparseBitSeed (search candidates exact_word)
open SparseFieldSeedSearch (picked)
open SparseBitPolynomial (Word)
set_option synthInstance.maxSize 16000
set_option maxRecDepth 26000
set_option maxHeartbeats 5000000
variable {k : ℕ}

def finalPorts : Ports Core Stack where
  slot := some
  owner := id
  own _ := rfl
  unique _ _ h := h.symm

theorem place_final (m : Store Core Cell) :
    finalPorts.put (setup [] [] []) m = Repeat.pair [] m := by
  funext i; cases i <;> rfl

abbrev PC := (Read ⊕ Repeat.PC Round) ⊕ Pass
def start : PC := .inl (.inl .load)
def done : PC := .inr endPass
def rule : Rule Stack Cell PC :=
  chain (chain read .done loop Repeat.start) (.inr Repeat.done)
    (finalPorts.wire (pass .finish)) beginPass

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (finalPorts.stopped (pass_stopped .finish))

def price (k : ℕ) := 4000*(k+1)^4

theorem priced (k : ℕ) :
    2*k+7+1+((k-2)*(roundPrice k+2)+1)+1+unitPrice k ≤ price k := by
  have h := Nat.mul_le_mul_right (roundPrice k+2) (Nat.sub_le k 2)
  unfold roundPrice unitPrice FieldMul.price at h ⊢
  unfold price
  nlinarith only [h,Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (k*k*k),Nat.zero_le (k*k*k*k)]

theorem run (s : Seed k) (pos : 0<k) (x : Code k) :
    let f := seedWord s
    Runs rule start (setup (literal f) (word x) [])
      done (setup (literal f) (word x) (word (inverseCode f x))) (price k) := by
  have a := (read_run (literal (seedWord s)) x).follow read_stopped (loop_run s x)
  have b := (finish_pass s x ((Field.powerStep (seedWord s) x)^[k-2] x)).wire
    finalPorts (setup [] [] [])
  rw [place_final,place_final] at b
  have stop : Stopped (chain read .done loop Repeat.start) (.inr Repeat.done) :=
    chain_stopped _ _ _ (Repeat.stopped _ _ _)
  dsimp only
  rw [←invert_eq s pos]
  exact (a.follow stop b).mono (priced k)

theorem halts (s : Seed k) (pos : 0<k) (x : Code k) (p : ℕ) (r : Stream) :
    let f := seedWord s
    (compile rule done).Halts r
      (enter start (setup (literal f) (word x) []) p)
      (enter done (setup (literal f) (word x) (word (inverseCode f x))) p) (2*price k) :=
  (run s pos x).halts stopped p r

theorem halts_selected (f : Word) (pos : 0<k) (chosen : search k (candidates k)=some f)
    (x : Code k) (p : ℕ) (r : Stream) :
    (compile rule done).Halts r
      (enter start (setup (literal f) (word x) []) p)
      (enter done (setup (literal f) (word x) (word (inverseCode f x))) p) (2*price k) := by
  rw [exact_word k pos] at chosen
  rw [←Option.some.inj chosen]
  exact halts (picked k pos) pos x p r

theorem finite : Finite Stack ∧ Finite Cell ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.FieldInverse
#print axioms BitTape.FieldInverse.halts_selected
#print axioms BitTape.FieldInverse.finite
