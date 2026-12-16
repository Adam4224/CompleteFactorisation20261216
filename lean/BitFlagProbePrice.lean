module

public import BitFlagProbe
public import BitFlagLocalCosts

@[expose] public section

/-! Astra 6.2. At each retained row the probe loop is linear in its
installed probes, words and atoms. No probe loop visits another row. -/
namespace BitFlagProbePrice
open BitFlagLists BitFlagProbe BitFlagLocalCosts BitFlagAtom
open MainInternalRequestLoop (Atom Word)
open NativeMixedLedger (Family FieldSlot)
set_option autoImplicit false
set_option maxHeartbeats 1700000

def atomCap (A w : ℕ) := powerBill A w+2*wordBill A w+5
def wordCap (A n w : ℕ) := n*(atomCap A w+6)+1
def rowCap (A n w : ℕ) := n*(wordCap A n w+wordBill A w+7)+1

theorem atom_bound (A p w : ℕ) (a : Atom) (hp : p.size≤w) (hx : a.point.1.size≤w) (hy : a.point.2.size≤w) :
    atomBill A p a≤atomCap A w := by
  have h : span p a≤w := max_le hp (max_le hx hy)
  have ha := bit_power_mono (A:=A) le_rfl hp
  have hb := bit_word_mono (A:=A) le_rfl hp
  have hc := bit_word_mono (A:=A) le_rfl h
  unfold atomBill atomCap; omega

theorem word_bound (A p n w : ℕ) (xs : Word) (hp : p.size≤w) (len : xs.length≤n)
    (coords : ∀a∈xs,a.point.1.size≤w ∧ a.point.2.size≤w) : wordBill' A p xs≤wordCap A n w := by
  have cost : sumPrice (fun a=>atomBill A p a+6) xs≤xs.length*(atomCap A w+6) :=
    sum_bound xs (fun a mem=>Nat.add_le_add_right (atom_bound A p w a hp (coords a mem).1 (coords a mem).2) _)
  exact Nat.add_le_add_right (cost.trans (Nat.mul_le_mul_right _ len)) 1

theorem row_bound (A p n w : ℕ) (xs : Records) (hp : p.size≤w) (len : xs.length≤n)
    (words : ∀r∈xs,r.2.length≤n ∧ r.1.2.size≤w ∧ ∀a∈r.2,a.point.1.size≤w ∧ a.point.2.size≤w) :
    rowBill A p xs≤rowCap A n w := by
  apply Nat.add_le_add_right
  apply (sum_bound xs (v:=wordCap A n w+wordBill A w+7) ?_).trans (Nat.mul_le_mul_right _ len)
  intro r mem
  exact Nat.add_le_add_right (Nat.add_le_add (word_bound A p n w r.2 hp (words r mem).1 (words r mem).2.2)
    (bit_word_mono le_rfl (words r mem).2.1)) 7

theorem actual {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : Records) (n w : ℕ)
    (len : rs.length≤n) (primes : ∀ i : F.Probe j,(F.probes j i).p.size≤w)
    (words : ∀r∈rs,r.2.length≤n ∧ r.1.2.size≤w ∧ ∀a∈r.2,a.point.1.size≤w ∧ a.point.2.size≤w) :
    (entries A F j rs).work≤F.probeCount j*(rowCap A n w+6+4)+1 := by
  apply mapped
  · exact List.length_finRange.le
  · intro i _
    exact Nat.add_le_add_right (row_bound A _ n w rs (primes i) len words) 6

end BitFlagProbePrice
set_option linter.hashCommand false in
#print axioms BitFlagProbePrice.actual
