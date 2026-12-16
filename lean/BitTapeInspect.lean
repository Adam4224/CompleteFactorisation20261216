module

public import BitTapePairCost

@[expose] public section

/-! Return primality as the binary numeral zero or one. The second
numeral gives the input length. It is used as a template for sampling
a bounded schedule index with fresh bits. -/
namespace BitTape.Inspect
open BitXCode BitXHeap.Tree BitYFeasible
open BitYArithmetic (primeCode prime_counted primePrice size_counted primePrice_bound)
open BitYCost (Within)
open BitXCursor.Heap (inputCode)
set_option maxHeartbeats 1400000

def code : T :=
  .mk (.branch (.app primeCode .arg) (.literal (num 0)) (.literal (num 1))) (.app sizeCode .arg)

def ticks (x : ℕ) := (2+primePrice x+1+1)+(2+38*x+6)+1

theorem counted (N : ℕ) :
    Within code (inputCode N 0 []) (.pair (num (NativeLiteralPrimeTest.test N).toNat) (num N.size))
      (ticks N.size) := by
  have a : Counted .arg (inputCode N 0 []) (num N) 2 := .fst .env
  have h : Within (.app primeCode .arg) (inputCode N 0 []) (.bit (NativeLiteralPrimeTest.test N)) (2+primePrice N.size) := prime_counted a
  apply Within.mk _ (size_counted a)
  cases e : NativeLiteralPrimeTest.test N <;> rw [e] at h
  · exact h.no .literal
  · exact h.yes .literal

def block := Pair.block code
def price (N : ℕ) := Pair.cost N 0 (BitZGate.fuel code N 0 (ticks N.size))
  (NativeLiteralPrimeTest.test N).toNat N.size

theorem exec (N : ℕ) : block.Exec (Pair.input N 0)
    (Pair.output N (NativeLiteralPrimeTest.test N).toNat N.size) (price N) :=
  Pair.exec (counted N)

theorem small : Small Nat.size price := by
  have x : Small Nat.size Nat.size := .scale
  have ht : Small Nat.size (fun N => primePrice N.size) :=
    ((Small.const _).mul ((x.add (.const 1)).pow 8)).mono (fun N => primePrice_bound N.size)
  have c : Small Nat.size (fun N => ticks N.size) :=
    (((((Small.const 2).add ht).add (.const 1)).add (.const 1)).add
      (((Small.const 2).add ((Small.const 38).mul x)).add (.const 6))).add (.const 1)
  have u : Small Nat.size (fun N => BitZGate.fuel code N 0 (ticks N.size)) :=
    ((((((Small.const _).add ((Small.const 9).mul x)).add (.const _)).add (.const 15)).add
      (.const 12)).add (.const 8)).add (((Small.const 93).mul c).add (.const 6))
  have a : Small Nat.size (fun N => (NativeLiteralPrimeTest.test N).toNat.size) :=
    (Small.const 1).mono fun N => by cases NativeLiteralPrimeTest.test N <;> decide
  exact Pair.price_small (N:=id) (k:=fun _ => 0) (a:=fun N => (NativeLiteralPrimeTest.test N).toNat)
    (b:=Nat.size) x (.const _) u a x.bits

end BitTape.Inspect
#print axioms BitTape.Inspect.exec
#print axioms BitTape.Inspect.small
