module

public import BitTapeRect
public import BitTapeValidatePhase
public import BitPublicOrderClock

@[expose] public section

/-! Local signed magnitudes use a sign cell followed by the canonical
low-first absolute value. The zero sign is always false. -/
namespace BitTape.Rect.Signed

def sign (z : ℤ) : Bool := decide (z < 0)

def tape (z : ℤ) : List Cell := .bit (sign z) :: Rect.nat z.natAbs

inductive PC where
  | start
  | work (left right : Bool) (q : Rect.PC)
  | finish (left right : Bool)
  | done
  deriving Fintype, DecidableEq

def resume (a b : Bool) (q : Rect.PC) : Option PC :=
  if q = .done then some (.finish a b) else none

def initialMoves : Stack → Cmd Cell
  | .left | .right => .pop
  | _ => .stay

def finalMoves (a b c : Bool) : Stack → Cmd Cell
  | .left => .push (.bit a)
  | .right => .push (.bit b)
  | .acc => .push (.bit c)
  | _ => .stay

def rule : Rule Stack Cell PC
  | .start, v =>
    match v .left, v .right with
    | some (.bit a), some (.bit b) => (.work a b .seed, initialMoves)
    | _, _ => (.done, fun _ => .stay)
  | .work a b q, v => Validate.phase (Rect.rule true) (.work a b) (resume a b) q v
  | .finish a b, v =>
    (.done, finalMoves a b (if (v .acc).isSome then xor a b else false))
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def price (a b : ℕ) := Rect.price a b+3

private theorem sign_mul (a b : ℤ) :
    (if a.natAbs*b.natAbs ≠ 0 then xor (sign a) (sign b) else false) = sign (a*b) := by
  by_cases az : a = 0
  · subst a; simp [sign]
  by_cases bz : b = 0
  · subst b; simp [sign]
  have ab : a.natAbs*b.natAbs ≠ 0 := Nat.mul_ne_zero (Int.natAbs_pos.mpr az).ne' (Int.natAbs_pos.mpr bz).ne'
  by_cases na : a < 0 <;> by_cases nb : b < 0
  · have pos := mul_pos_of_neg_of_neg na nb
    simp [sign,ab,na,nb,not_lt_of_ge pos.le]
  · have pb : 0 < b := lt_of_le_of_ne (le_of_not_gt nb) (Ne.symm bz)
    simp [sign,ab,na,nb,mul_neg_of_neg_of_pos na pb]
  · have pa : 0 < a := lt_of_le_of_ne (le_of_not_gt na) (Ne.symm az)
    simp [sign,ab,na,nb,mul_neg_of_pos_of_neg pa nb]
  · have pa : 0 < a := lt_of_le_of_ne (le_of_not_gt na) (Ne.symm az)
    have pb : 0 < b := lt_of_le_of_ne (le_of_not_gt nb) (Ne.symm bz)
    simp [sign,ab,na,nb,not_lt_of_ge (mul_pos pa pb).le]

private theorem nat_present (n : ℕ) : (Rect.nat n).head?.isSome = decide (n ≠ 0) := by
  by_cases h : n = 0
  · subst n
    rfl
  · cases e : Rect.nat n with
    | nil =>
      have size := congrArg List.length e
      simp only [Rect.nat,bits_length,BitXHeap.encode_length,List.length_nil] at size
      have havePos := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
      omega
    | cons c cs => simp [h]

private theorem complete (a b : ℤ) :
    Runs rule (.finish (sign a) (sign b))
      (setup (Rect.nat a.natAbs) (Rect.nat b.natAbs) (Rect.nat (a.natAbs*b.natAbs))) .done
      (setup (tape a) (tape b) (tape (a*b))) 1 := by
  let m := Rect.nat (a.natAbs*b.natAbs)
  let s := if m.head?.isSome then xor (sign a) (sign b) else false
  have step : Runs rule (.finish (sign a) (sign b)) (setup (Rect.nat a.natAbs) (Rect.nat b.natAbs) m)
      .done (setup (tape a) (tape b) (.bit s :: m)) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
  have sg : s = sign (a*b) := by
    simpa only [s,m,nat_present,decide_eq_true_eq] using sign_mul a b
  rw [sg] at step
  simpa only [tape,Int.natAbs_mul,m] using step

theorem runs (a b : ℤ) :
    Runs rule .start (setup (tape a) (tape b) []) .done
      (setup (tape a) (tape b) (tape (a*b))) (price a.natAbs.size b.natAbs.size) := by
  have openSigns : Runs rule .start (setup (tape a) (tape b) []) (.work (sign a) (sign b) .seed)
      (setup (Rect.nat a.natAbs) (Rect.nat b.natAbs) []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
  have spec : ∀ q v, rule (.work (sign a) (sign b) q) v =
      Validate.phase (Rect.rule true) (.work (sign a) (sign b)) (resume (sign a) (sign b)) q v := fun _ _ => rfl
  have stop : ∀ q next, resume (sign a) (sign b) q = some next → Stopped (Rect.rule true) q := by
    intro q next h
    by_cases eq : q = .done
    · subst q; exact Rect.stopped true
    · simp [resume,eq] at h
  have body := Validate.lift_run spec stop (Rect.runs_nat a.natAbs b.natAbs)
  have switch := Validate.jump spec (q:=.done) (next:=.finish (sign a) (sign b)) rfl
    (setup (Rect.nat a.natAbs) (Rect.nat b.natAbs) (Rect.nat (a.natAbs*b.natAbs)))
  exact (((openSigns.trans body).trans switch).trans (complete a b)).mono (by unfold price; omega)

theorem halts (a b : ℤ) (p : ℕ) (stream : Stream) :
    (compile rule .done).Halts stream (enter .start (setup (tape a) (tape b) []) p)
      (enter .done (setup (tape a) (tape b) (tape (a*b))) p) (2*price a.natAbs.size b.natAbs.size) :=
  (runs a b).halts stopped p stream

theorem price_le (clock : ℕ) (a b : ℤ) : 2*price a.natAbs.size b.natAbs.size ≤ BitPublicOrderClock.mulTicks clock a b := by
  unfold price Rect.price BitPublicOrderClock.mulTicks BitPublicOrderClock.width
  ring_nf
  omega

/-- A signed coefficient multiplication fits the existing clock directly. -/
theorem halts_order (clock : ℕ) (a b : ℤ) (p : ℕ) (stream : Stream) :
    (compile rule .done).Halts stream (enter .start (setup (tape a) (tape b) []) p)
      (enter .done (setup (tape a) (tape b) (tape (BitPublicOrderClock.signedProduct a b))) p)
      (BitPublicOrderClock.mulTicks clock a b) := by
  rw [BitPublicOrderClock.signed_value]
  exact ((runs a b).toMachine stopped p stream).mono (price_le clock a b) |>.halts (by rfl)

end BitTape.Rect.Signed
#print axioms BitTape.Rect.Signed.halts_order
