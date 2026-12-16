module

public import BitTapeModInvEnds

@[expose] public section

/-! The reached extended Euclidean loop computes a modular inverse
whenever the supplied residue is a unit, at a fixed cubic width bound. -/
namespace BitTape.Mod.Inv
open BitTape.Pick.Scalar (num)
open NativePrimeInstructionClock (gcdMeter gcd_value gcd_count)

def loop : Block Wide := round.loop flag

def loopPrice (w a b : ℕ) : ℕ := (gcdMeter a b).2*(roundPrice w+2)+1

theorem loop_exec {N w a b : ℕ} [NeZero N] (fit : N<2^w) (ha : a<2^w) (hb : b<2^w)
    (x : List Cell) (u v : ZMod N) :
    ∃ last, loop.Exec (bank (frame w x a b u v))
      (bank (frame w x 0 (gcdMeter a b).1 last (coeff a b u v))) (loopPrice w a b) := by
  induction a using Nat.strong_induction_on generalizing b u v with
  | ind a ih =>
    by_cases zero : a=0
    · subst a
      refine ⟨u,?_⟩
      have h : loop.Exec (bank (frame w x 0 b u v)) (bank (frame w x 0 b u v)) 1 :=
        Block.exit round (i:=flag) (m:=bank (frame w x 0 b u v)) rfl
      rw [coeff,dite_eq_left rfl,loopPrice,gcdMeter,dite_eq_left rfl]
      exact h.mono (by omega)
    · have pos := Nat.pos_of_ne_zero zero
      have smaller := Nat.mod_lt b pos
      obtain ⟨s,tail⟩ := ih (b%a) smaller (smaller.trans ha) ha (next a b u v) u
      refine ⟨s,?_⟩
      have test : bank (frame w x a b u v) flag ≠ [] := by
        change Gcd.Mark.flag a ≠ []
        simp [Gcd.Mark.flag,zero]
      have step := round_exec fit pos ha hb x u v
      have h := Block.Exec.iter step test tail
      rw [coeff,dite_eq_right zero,loopPrice,gcdMeter,dite_eq_right zero]
      refine h.mono ?_
      unfold loopPrice
      rw [Nat.add_mul,one_mul]
      omega

def inner := init.seq (loop.seq finish)
def block : Block Port := Mount.hide inner

def price (w : ℕ) : ℕ := (2*w+2)*(roundPrice w+2)+17*w+34

theorem exec {N a : ℕ} (big : 1<N) (ha : a<N) (unit : a.gcd N=1) :
    block.Exec (setup (num N.size a) (num N.size N) [])
      (setup (num N.size a) (num N.size N) (num N.size ((a:ZMod N)⁻¹).val)) (price N.size) := by
  let _ : NeZero N := ⟨by omega⟩
  let w := N.size
  have fit : N<2^w := Nat.lt_size_self N
  have start := init_exec big fit ha
  obtain ⟨u,h⟩ := loop_exec fit (ha.trans fit) fit (num w a) 1 0
  rw [coeff_inverse N a unit,gcd_value,unit] at h
  have f := finish_exec (w:=w) (num w a) 1 u ((a:ZMod N)⁻¹)
  apply Mount.hide_exec (P:=inner)
  rw [←fill,←fill]
  refine (start.seq (h.seq f)).mono ?_
  have nodes := gcd_count a N
  have size : a.size≤w := Nat.size_le_size ha.le
  have aux : (gcdMeter a N).2≤2*w+2 := by omega
  have bound := Nat.mul_le_mul_right (roundPrice w+2) aux
  unfold initPrice loopPrice finishPrice price
  change 10*w+15+1+((gcdMeter a N).2*(roundPrice w+2)+1+1+(7*w+16)) ≤
    (2*w+2)*(roundPrice w+2)+17*w+34
  omega

theorem price_le (w : ℕ) : 2*price w≤512*(w+1)^3 := by
  simp only [price,roundPrice,Rem.price,Mul.price_eq,Sub.price,shufflePrice,Gcd.Mark.price]
  ring_nf
  omega

theorem paid {N a : ℕ} (big : 1<N) (ha : a<N) (unit : a.gcd N=1) :
    block.Paid (setup (num N.size a) (num N.size N) [])
      (setup (num N.size a) (num N.size N) (num N.size ((a:ZMod N)⁻¹).val)) (512*(N.size+1)^3) := by
  intro p stream
  exact (((exec big ha unit).toMachine block.stopped p stream).mono (price_le _)).halts (by simp [compile,enter])

end BitTape.Mod.Inv
#print axioms BitTape.Mod.Inv.paid
