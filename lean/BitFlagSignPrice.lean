module

public import BitFlagSignCost
public import BitFlagLocalCosts

@[expose] public section

/-! Astra 6.2. Explicit cost of sign and occurrence flags with their
actual multiplicities. Only the bit length of a multiplicity enters. -/
namespace BitFlagSignPrice
open PrivateWordProduct (Records)
open BitFlagLists BitFlagLocalCosts BitFlagAtom
set_option autoImplicit false
set_option maxHeartbeats 1600000

def fee (A d n w : ℕ) := n*((d+1)*(4*d+22)+7)+1+wordBill A (max n.size w)+6
def occFee (A n w : ℕ) := 3*n+wordBill A (max n.size w)+8

theorem sign {d : ℕ} (F : FieldIncidences.Form d) (A n w : ℕ) (xs : Records) (sz : xs.length≤n)
    (word : ∀r∈xs,r.2.length≤n ∧ r.1.2.size≤w) : (BitFlagSummary.sign F A xs).work≤n*fee A d n w+1 := by
  have b : sumPrice (BitFlagSummary.fee A d) xs≤xs.length*fee A d n w := by
    apply sum_bound; intro r mem
    obtain ⟨l,e⟩ := word r mem
    have width := bit_word_mono (A:=A) le_rfl (max_le_max (Nat.size_le_size l) e)
    unfold BitFlagSummary.fee fee
    have size := Nat.mul_le_mul_right ((d+1)*(4*d+22)+7) l
    omega
  exact (BitFlagSummary.sign F A xs).fits.trans (Nat.add_le_add_right (b.trans (Nat.mul_le_mul_right _ sz)) 1)

theorem occurrence (A n w : ℕ) (xs : Records) (sz : xs.length≤n)
    (word : ∀r∈xs,r.2.length≤n ∧ r.1.2.size≤w) : (BitFlagSummary.occurrences A xs).work≤n*occFee A n w+1 := by
  have b : sumPrice (BitFlagSummary.occFee A) xs≤xs.length*occFee A n w := by
    apply sum_bound; intro r mem
    obtain ⟨l,e⟩ := word r mem
    have width := bit_word_mono (A:=A) le_rfl (max_le_max (Nat.size_le_size l) e)
    unfold BitFlagSummary.occFee occFee; omega
  exact (BitFlagSummary.occurrences A xs).fits.trans (Nat.add_le_add_right (b.trans (Nat.mul_le_mul_right _ sz)) 1)

theorem scans (xs : Records) (n : ℕ) (sz : xs.length≤n) (word : ∀r∈xs,r.2.length≤n) :
    BitFlagSignCost.scans xs≤n*(n+1) := (sum_bound xs (fun r mem=>Nat.succ_le_succ (word r mem))).trans (Nat.mul_le_mul_right _ sz)

theorem occ_size (xs : Records) (n w : ℕ) (sz : xs.length≤n) (word : ∀r∈xs,r.2.length≤n ∧ r.1.2.size≤w) :
    (LiteralPublicFlags.occurrenceCount xs).size≤n.size+n.size+w+1 := by
  have b : LiteralPublicFlags.occurrenceCount xs≤xs.length*(2^w*n) :=
    sum_bound xs (fun r mem=>Nat.mul_le_mul (Nat.size_le.mp (word r mem).2).le (word r mem).1)
  have hn := (Nat.lt_size_self n).le
  have c := b.trans (Nat.mul_le_mul (sz.trans hn) (Nat.mul_le_mul_left (2^w) hn))
  have eq : 2^n.size*(2^w*2^n.size)=2^(n.size+n.size+w) := by rw [←pow_add,←pow_add]; congr 1; omega
  rw [eq] at c
  apply Nat.size_le.mpr
  exact c.trans_lt (by rw [pow_succ]; have h := Nat.two_pow_pos (n.size+n.size+w); omega)

def cap (A d n w : ℕ) := (n*fee A d n w+1+8*(d+n*(n+1)+1))*wordBill A
  ((d+1).size+w+d*w+1+(n.size+n.size+w+1)+(n*(n+1)).size+3)

theorem actual {d : ℕ} (F : FieldIncidences.Form d) (A n w : ℕ) (xs : Records) (sz : xs.length≤n)
    (word : ∀r∈xs,r.2.length≤n ∧ r.1.2.size≤w) (hf : (BitFlagHeight.coefficient F).size≤w)
    (hv : (BitFlagSignCost.maxCoord xs).size≤w) :
    (BitFlagSignCost.sign F A (LiteralPublicFlags.occurrenceCount xs) xs).2≤cap A d n w := by
  have b := sign F A n w xs sz word
  have sc := scans xs n sz (fun r h=>(word r h).1)
  have oc := occ_size xs n w sz word
  have sw := Nat.size_le_size sc
  dsimp only [BitFlagSignCost.sign,BitFlagSignCost.tariff,BitFlagHeight.width,cap]
  apply Nat.mul_le_mul
  · omega
  · apply bit_word_mono le_rfl
    have m := Nat.mul_le_mul_left d hv
    omega

end BitFlagSignPrice
set_option linter.hashCommand false in
#print axioms BitFlagSignPrice.actual
