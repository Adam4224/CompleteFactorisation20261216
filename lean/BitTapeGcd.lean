module

public import BitTapeGcdRound
public import BitTapeModMount
public import NativePrimeInstructionClock

@[expose] public section

/-! A finite loop implementing the exact Euclidean nodes counted by the
public comparison clock. Both input tapes become the left-over gcd layout. -/
namespace BitTape.Gcd
open BitTape.Pick.Scalar (num)
open BitTape.Mod
open NativePrimeInstructionClock (gcdMeter gcd_value gcd_count)

def loopPrice (w a b : ℕ) : ℕ := (gcdMeter a b).2*(roundPrice w+2)+1

def iterate : Block Wide := round.loop flag

theorem loop_exec {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) :
    iterate.Exec (store (num w a) (num w b) [] (Mark.flag a))
      (store (num w 0) (num w (gcdMeter a b).1) [] []) (loopPrice w a b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases zero : a=0
    · subst a
      have h : iterate.Exec (store (num w 0) (num w b) [] []) (store (num w 0) (num w b) [] []) 1 :=
        Block.exit round (i:=flag) (m:=store (num w 0) (num w b) [] []) rfl
      rw [loopPrice,gcdMeter,dite_eq_left rfl,show Mark.flag 0=[] from rfl]
      exact h.mono (by omega)
    · have pos := Nat.pos_of_ne_zero zero
      have smaller := Nat.mod_lt b pos
      have tail := ih (b%a) smaller (smaller.trans ha) ha
      have r := round_exec pos ha hb
      have there : store (num w a) (num w b) [] [.mark] flag ≠ [] := by
        change [Cell.mark] ≠ []
        decide
      have h := Block.Exec.iter r there tail
      rw [loopPrice,gcdMeter,dite_eq_right zero,Mark.flag,ite_eq_right zero]
      refine h.mono ?_
      unfold loopPrice
      rw [Nat.add_mul,one_mul]
      omega

def inner : Block Wide := test.seq (iterate.seq (Block.clear small))

def block : Block Port := Mount.hide inner

def price (w a b : ℕ) : ℕ := Mark.price w+loopPrice w a b+w+4

theorem exec {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) :
    block.Exec (setup (num w a) (num w b)) (setup [] (num w (a.gcd b))) (price w a b) := by
  have h := test_exec ha (num w b) []
  have g := loop_exec ha hb
  rw [gcd_value] at g
  have clear : (Block.clear small).Exec (store (num w 0) (num w (a.gcd b)) [] [])
      (store [] (num w (a.gcd b)) [] []) (w+2) := by
    have q := Block.clear_exec (I:=Wide) small (m:=store (num w 0) (num w (a.gcd b)) [] [])
      (s:=store [] (num w (a.gcd b)) [] []) rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
    change (Block.clear small).Exec _ _ ((num w 0).length+2) at q
    simpa only [BitTape.Mod.Update.num_length] using q
  apply Mount.hide_exec (P:=inner)
  rw [←fill,←fill]
  refine (h.seq (g.seq clear)).mono ?_
  unfold price
  omega

theorem price_le (w a b : ℕ) : 2*price w a b ≤ 64*((gcdMeter a b).2+1)*(w+1)^2 := by
  unfold price Mark.price loopPrice roundPrice BitTape.Mod.Rem.price
  ring_nf
  omega

theorem price_bits (w a b : ℕ) (ha : a.size≤w) : 2*price w a b ≤ 192*(w+1)^3 := by
  apply (price_le _ _ _).trans
  have h := gcd_count a b
  have h' : (gcdMeter a b).2+1≤3*(w+1) := by omega
  calc
    _ ≤ 64*(3*(w+1))*(w+1)^2 := by gcongr
    _ = _ := by ring

end BitTape.Gcd
#print axioms BitTape.Gcd.exec
