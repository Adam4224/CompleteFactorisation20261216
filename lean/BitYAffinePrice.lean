module

public import BitYCertifiedAffine
public import BitYBackendRate

@[expose] public section

/-! The literal test captured at the private entry has a uniform bound
for every rank. Charge all retries and the entire auxiliary pool. -/
namespace BitYAffine
open BitXCode BitYCost
open BitYArithmetic (primeCode primePrice_bound test_counted)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight)
open BitYBackend (Rate)
open BitYFeasible (Small)
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000
noncomputable section

def C := 1000000 * (NativeLiteralPrimeTest.constant + NativeLiteralPrimeTest.constant.size + 1)
def price (M : ℕ) := C*(M.size+1)^8

theorem rank_price (M : ℕ) (ρ : T) (j : ℕ) (le : j ≤ M) :
    Call (.pair primeCode.right ρ) (num j) (.bit (NativeLiteralPrimeTest.test j)) (price M) := by
  have b := primePrice_bound j.size
  have mono := Nat.size_le_size le
  apply Call.body
  refine BitYCost.Within.mono (test_counted NativeLiteralPrimeTest.constant j _) ?_
  exact (Nat.le_add_right _ 2).trans (b.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ mono) 8)))

def cost (N M : ℕ) :=
  (N.size+M.size+N.size^3+N.size^2+price M+2)^exponent+80

theorem prefix_counted {N M : ℕ} [NeZero N] {xs : List Bool} {a b c d e f g ρ τ : T} {i j k l m n t : ℕ}
    (hN : Within a ρ (num N) i) (hm : Within b ρ (num M) j)
    (hp : Within c ρ (num (N.size^3)) k) (ho : Within d ρ (num (N.size^2)) l)
    (hi : Within e ρ .nil m) (hf : Within f ρ (.pair primeCode.right τ) n)
    (hx : Within g ρ (.bits xs) t) :
    Within (.app (.app (.app (.app (.app (.app (.app
      YPrograms.code.BitNumericalRationalSetup.run a) b) c) d) e) f) g) ρ
      (encode (BitNumericalRationalSetup.run N M (N.size^3) (N.size^2) NativeLiteralPrimeTest.test xs))
      (i+j+k+l+m+n+t+cost N M) := by
  simpa only [cost,Nat.add_assoc,YPrograms.code.BitNumericalRationalSetup.run] using program_counted (N:=N) (M:=M) (test:=NativeLiteralPrimeTest.test) hN hm hp ho hi hf hx (rank_price M τ)

theorem small {M : ℕ → ℕ} (width : Small Nat.size (fun N => (M N).size)) :
    Small Nat.size (fun N => cost N (M N)) := by
  have n := Small.scale (w:=Nat.size)
  have q := (Small.const C).mul ((width.add (.const 1)).pow 8)
  exact ((((((n.add width).add (n.pow 3)).add (n.pow 2)).add q).add (.const 2)).pow exponent).add (.const 80)

def pool (k N : ℕ) := cost N (mainHeight N) + N.size * cost N (auxiliaryHeight k N)

theorem polynomial (k : ℕ) : Small Nat.size (pool k) := by
  have m := BitYSeed.mainSize BitYSeed.natural
  have a := BitYSeed.auxSize (.const k) (.const k) BitYSeed.natural
  exact (small (M:=mainHeight) m.width).add
    (Small.scale.mul (small (M:=auxiliaryHeight k) a.width))

theorem pool_rate (X : ℕ → Type) (k : ℕ) :
    Rate (X:=X) 0 (fun N _ => pool k N) := by
  obtain ⟨m,h⟩ := polynomial k
  exact ((Rate.bits.add (.c 2)).pow m).mono (Filter.Eventually.of_forall fun N _ => h N)

end
end BitYAffine
#print axioms BitYAffine.prefix_counted
#print axioms BitYAffine.pool_rate
