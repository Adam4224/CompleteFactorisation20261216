module

public import BitYScreenMember
public import BitYSourceSingleRule
public import BitYArithmeticPrime

@[expose] public section

/-! Select a launch slot once, returning both the table key and the
initial level of the internal descent. -/
namespace BitYSource.Choose
open BitXCode BitYCost
open BitYBackend (Rate Cost)
open BitYScreen (testT testFee test_run)
open BitYArithmetic (primeCode primePrice_bound prime_counted)
open MainRoutedSchedule (route)
open BitPrivateSinglePrime (slot)
open BitPrivateBandTest (member)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
noncomputable section

variable {N p i j k l W M : ℕ} {P A B ρ x y z t : T} {on : Prop}

def packet (s : Fin 5) := T.pair (num s.val) (num (route s))
def choose (n p : T) (s : Fin 5) (rest : T) :=
  T.branch (testT n (.literal (num s.val)) p) rest (.literal (packet s))

def pick (n p : T) :=
  T.branch (.app primeCode p) (.literal (packet 4))
    (choose n p 0 (choose n p 1 (choose n p 2 (choose n p 3 (.literal (packet 4))))))

def upper (w : ℕ) :=
  1000000 * (NativeLiteralPrimeTest.constant + NativeLiteralPrimeTest.constant.size + 1) * (w+1)^8
def cost (w : ℕ) := upper w+4*testFee w+20

theorem choose_run (s : Fin 5) (hn : Within x ρ (num N) i) (hp : Within y ρ (num p) j)
    (a : N.size≤W) (b : p.size≤W) {u : Fin 5} (tail : Within z ρ (packet u) k) :
    Within (choose x y s z) ρ (packet (if member N s p then s else u)) (i+j+testFee W+3+k) := by
  have m := test_run (i:=s) hn .literal hp a b
  cases h : member N s p <;> rw [h] at m
  · exact (m.no tail).mono (by omega)
  · exact (m.yes Within.literal).mono (by omega)

theorem pick_run (hn : Within x ρ (num N) i) (hp : Within y ρ (num p) j)
    (a : N.size≤W) (b : p.size≤W) :
    Within (pick x y) ρ (packet (slot N p)) (4*i+5*j+cost W) := by
  have f := choose_run 0 hn hp a b (choose_run 1 hn hp a b
    (choose_run 2 hn hp a b (choose_run 3 hn hp a b (Within.literal (y:=packet 4)))))
  obtain ⟨q,le,e⟩ := hp
  have m : Within (.app primeCode y) ρ (.bit (NativeLiteralPrimeTest.test p))
      (q+BitYArithmetic.primePrice p.size) := prime_counted e
  have lim : BitYArithmetic.primePrice p.size≤upper W :=
    (primePrice_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ b) 8))
  unfold slot
  cases h : NativeLiteralPrimeTest.test p <;> rw [h] at m
  · exact (m.no Within.literal).mono (by unfold cost; omega)
  · exact (m.yes f).mono (by unfold cost; omega)

theorem route_le (s : Fin 5) : route s≤5 := by fin_cases s <;> decide

theorem cost_rate {X : ℕ→Type} : Rate 0 (fun N (_:X N)=>cost N.size) := by
  let e := Rate.bits (X:=X)
  let c := Rate.c (X:=X)
  have u := (c (1000000*(NativeLiteralPrimeTest.constant+NativeLiteralPrimeTest.constant.size+1))).left
    ((e.add (c 1)).pow 8)
  have w := (((e.add e).add (c 2)).pow (BitYSeed.exp BitYScreen.testFast)).add (c 10)
  exact (u.add ((c 4).left w)).add (c 20)

end
end BitYSource.Choose
set_option linter.hashCommand false in
#print axioms BitYSource.Choose.pick_run
