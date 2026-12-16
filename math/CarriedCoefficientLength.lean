module

public import LiteralRootPhase
public import KalaiSamplerCost

@[expose] public section

/-! Astra 6.2. Bound the number of prime powers produced by the actual
list merge, uniformly in the order and multiplicities of its inputs. -/
namespace CarriedCoefficientLength
open KalaiLocalRootCRT KalaiCarriedFactors
open LiteralRectangleFront (Packed)

theorem added (p : ℕ) (prime : p.Prime) (fs : List PrimePower) :
    (addPrime p prime fs).length≤fs.length+1 := by
  induction fs with
  | nil=>simp [addPrime]
  | cons f fs ih=>
    by_cases h : f.p=p
    · simp [addPrime,h]
    · simp [addPrime,h];omega

theorem merged (xs : List ℕ) (h : ∀p∈xs,p.Prime) : (merge xs h).length≤xs.length := by
  induction xs with
  | nil=>exact le_rfl
  | cons x xs ih=>
    let tail:=fun p (hp : p∈xs)=>h p (List.mem_cons_of_mem _ hp)
    exact (added x (h x (List.mem_cons_self)) (merge xs tail)).trans (Nat.succ_le_succ (ih tail))

def primes (p : Packed) := coefficientFactors p.1.values p.2.1.values p.2.2.1.values p.1.valid p.2.1.valid p.2.2.1.valid
def value (p : Packed) := p.1.values.prod^2*p.2.1.values.prod*p.2.2.1.values.prod

theorem cop (p : Packed) : KalaiPhysicalFilter.CoprimeChain (moduli (primes p)) :=
  coefficient_coprime _ _ _ _ _ _

theorem product (p : Packed) : KalaiPhysicalFilter.modulus (moduli (primes p))=value p :=
  coefficient_product _ _ _ _ _ _

theorem bound (p : Packed) (K : ℕ) (size : value p≤2^K) : (primes p).length≤K := by
  obtain ⟨d,u,v,b⟩:=p
  let xs:=d.values++d.values++u.values++v.values
  have prime : ∀q∈xs,q.Prime := by
    intro q h
    simp only [xs,List.mem_append] at h
    rcases h with ((h|h)|h)|h
    · exact d.valid q h
    · exact d.valid q h
    · exact u.valid q h
    · exact v.valid q h
  have eq : xs.prod=value (d,u,v,b) := by simp only [xs,List.prod_append,value,pow_two,mul_assoc]
  exact (merged xs prime).trans (KalaiSamplerCost.factor_list_size xs eq prime size)

theorem debit {b t j K : ℕ} (le : j≤K) :
    LiteralRootPhase.debit b t K≤LiteralRootPhase.debit b t j := by
  have a:=LiteralRootTables.chance_bounds b t
  have g:=FiniteKalaiDistortion.range_good b
  exact mul_le_mul (pow_le_pow_of_le_one a.1 a.2 le)
    (pow_le_pow_of_le_one g.1 g.2 (Nat.succ_le_succ le)) (pow_nonneg g.1 _) (pow_nonneg a.1 _)

end CarriedCoefficientLength
set_option linter.hashCommand false in
#print axioms CarriedCoefficientLength.bound
