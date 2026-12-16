module

public import BitTapeModPowRound
public import BitPublicModularClock

@[expose] public section

/-! Finite binary square-and-multiply. The low-first exponent and
temporary current base are consumed; the modulus survives. -/
namespace BitTape.Mod.Pow
open BitXHeap (value)
open BitTape.Pick.Scalar (num)

def endBase (N : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | e+1, b => endBase N e (b*b%N)

def loopPrice (w e : ℕ) : ℕ := e*(roundPrice w+2)+1

def price (w e : ℕ) : ℕ := loopPrice w e+w+3

private theorem residue_step {N : ℕ} (a b : ℕ) (c : Bool) (e : List Bool) :
    choose N a b c * (b*b%N)^value e % N = a*b^value (c :: e)%N := by
  have power (z : ZMod N) : (z*z)^value e = z^(2*value e) := by rw [←pow_two,pow_mul]
  have h : ((choose N a b c * (b*b%N)^value e : ℕ):ZMod N) =
      ((a*b^value (c :: e):ℕ):ZMod N) := by
    cases c with
    | false =>
      simp only [choose,Bool.false_eq_true,ite_false,value,Bool.toNat_false,Nat.add_zero,
        Nat.cast_mul,Nat.cast_pow,ZMod.natCast_mod,power]
    | true =>
      simp only [choose,ite_true,value,Bool.toNat_true,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_mod,
        power,pow_succ]
      ring
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h

theorem loop_exec {N w a b : ℕ} (pos : 0<N) (fit : N<2^w) (ha : a<N) (hb : b<N) (e : List Bool) :
    (round.loop expPort).Exec (frame (num w a) (num w b) (num w N) (bits e))
      (frame (num w (a*b^value e % N)) (num w (endBase N e.length b)) (num w N) [])
      (loopPrice w e.length) := by
  induction e generalizing a b with
  | nil =>
    simp only [value,pow_zero,mul_one,Nat.mod_eq_of_lt ha,List.length_nil,endBase,loopPrice,zero_mul,zero_add]
    exact Block.exit round (i:=expPort) (m:=frame (num w a) (num w b) (num w N) []) rfl
  | cons c e ih =>
    have less : choose N a b c < N := by cases c <;> simp [choose,ha,Nat.mod_lt _ pos]
    have rest := ih less (Nat.mod_lt (b*b) pos)
    rw [residue_step a b c e] at rest
    have one := round_exec pos fit ha hb c (bits e)
    have test : frame (num w a) (num w b) (num w N) (bits (c :: e)) expPort ≠ [] := by
      intro h
      cases h
    have h := Block.Exec.iter one test rest
    refine h.mono ?_
    simp only [loopPrice,List.length_cons,Nat.add_mul,one_mul]
    omega

def block : Block Port := Mount.hide ((round.loop expPort).seq (Block.clear basePort))

theorem exec {N w a b : ℕ} (pos : 0<N) (fit : N<2^w) (ha : a<N) (hb : b<N) (e : List Bool) :
    block.Exec (setup (num w a) (num w b) (num w N) (bits e))
      (setup (num w (a*b^value e % N)) [] (num w N) []) (price w e.length) := by
  let r := num w (a*b^value e % N)
  let q := num w (endBase N e.length b)
  have h := loop_exec pos fit ha hb e
  have clear : (Block.clear basePort).Exec (frame r q (num w N) []) (frame r [] (num w N) []) (q.length+2) :=
    Block.clear_exec basePort rfl rfl (by
      rintro (i|i) h
      · cases i <;> first | rfl | exact (h rfl).elim
      · rfl)
  apply Mount.hide_exec (P:=(round.loop expPort).seq (Block.clear basePort))
  rw [←fill,←fill]
  refine (h.seq clear).mono ?_
  simp only [price,q,Update.num_length]
  omega

theorem exec_nat {N w : ℕ} (pos : 0<N) (fit : N<2^w) (a e : ℕ) :
    block.Exec (setup (num w (1%N)) (num w (a%N)) (num w N) (num e.size e))
      (setup (num w (a^e%N)) [] (num w N) []) (price w e.size) := by
  have h := exec pos fit (Nat.mod_lt 1 pos) (Nat.mod_lt a pos) (low e e.size)
  have eval : value (low e e.size) = e := by
    rw [Update.low_eq,BitXHeap.value_encode (Nat.lt_size_self e)]
  have mul : (1%N)*(a%N)^e%N = a^e%N := by
    have h : (((1%N)*(a%N)^e : ℕ):ZMod N) = ((a^e:ℕ):ZMod N) := by
      simp only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_mod,Nat.cast_one,one_mul]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rw [eval,mul] at h
  simpa only [num,low,digits_length] using h

theorem exec_residue {N : ℕ} [NeZero N] (r : ZMod N) (e : ℕ) :
    block.Exec (setup (num N.size (1%N)) (num N.size r.val) (num N.size N) (num e.size e))
      (setup (num N.size (r^e).val) [] (num N.size N) []) (price N.size e.size) := by
  have pos : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h := exec_nat pos (Nat.lt_size_self N) r.val e
  have value_eq : r.val^e%N = (r^e).val := by rw [←ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_zmod_val]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt r),value_eq] at h
  exact h

theorem price_le (w e : ℕ) : 2*price w e ≤ 144*(e+1)*(w+1)^2 := by
  unfold price loopPrice roundPrice timesPrice
  rw [Update.price_eq]
  ring_nf
  omega

theorem clock_bound {N : ℕ} (A : ℕ) (r : ZMod N) (e : ℕ) :
    2*price N.size e.size ≤ 5*(BitPublicModularClock.natPowerRun A r e).2 := by
  apply (price_le _ _).trans
  unfold BitPublicModularClock.natPowerRun BitPublicModularClock.unitTicks
  ring_nf
  omega

theorem paid_clock {N : ℕ} [NeZero N] (A : ℕ) (r : ZMod N) (e : ℕ) :
    block.Paid (setup (num N.size (1%N)) (num N.size r.val) (num N.size N) (num e.size e))
      (setup (num N.size (BitPublicModularClock.natPowerRun A r e).1.val) [] (num N.size N) [])
      (5*(BitPublicModularClock.natPowerRun A r e).2) := by
  rw [BitPublicModularClock.natPower_value]
  intro p stream
  exact (((exec_residue r e).toMachine block.stopped p stream).mono (clock_bound A r e)).halts
    (by simp [compile,enter])

end BitTape.Mod.Pow
#print axioms BitTape.Mod.Pow.exec_residue
