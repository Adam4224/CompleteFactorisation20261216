module

public import BitFlagRowData
public import BitFlagSignPrice
public import BitFlagProbePrice

@[expose] public section

/-! Astra 6.2. Bound the actual generators and their tags on the input
records of one reached row. -/
namespace BitFlagEmitBudget
open BitSparsePaidFold BitFlagLocalCosts BitFlagRowData
open BitFlagEmission (Run)
open PrivateWordProduct (Records)
open NativeMixedLedger (Family FieldSlot)
open NativePrintedExtras (MatrixKey)
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem relabel_cost {α β : Type} (src : Run (List α)) (f : α→β) (fee : α→ℕ) (t len w : ℕ)
    (price : src.2≤t) (l : src.1.length≤len) (each : ∀z∈src.1,fee z≤w) :
    (BitFlagEmission.relabel src f fee).2≤t+(len*(w+4)+1) :=
  Nat.add_le_add price (mapped _ _ _ _ l each)

theorem sum_sign {N k : ℕ} (F : Family N k) (j : FieldSlot k) (rs : Records) :
    LiteralPublicFlags.signCount F j rs≤LiteralPublicFlags.occurrenceCount rs := by
  exact BitFlagLists.sum_mono rs (fun r _=>Nat.mul_le_mul_left r.1.2 (List.length_filter_le _ _))

def idealCap (A n w : ℕ) := n*(BitFlagEntryPrice.wordPrice n n (n*BitFlagIdealPrice.factorCap A w+1)+
    (n*n*(BitFlagAtom.wordBill A w+4)+1)+3*(n*n+1)+4)+1

theorem ideal (A : ℕ) (bad : ℤ) (rs : Records) (n w : ℕ) (hb : bad.natAbs.size≤w)
    (l : rs.length≤n) (ws : Words rs n w) : (BitFlagEmission.ideal A bad rs).work≤ idealCap A n w := by
  let paid := fun r : BitFlagEntries.RowWord=>let q := BitFlagIdeal.weighted A bad r
    (⟨q.1,q.2,BitFlagIdeal.weighted_value A bad r,le_rfl⟩ : Paid (BitFlagEmission.oldIdeal bad r) q.2)
  have bound := flatten_live paid rs (n*n) _
    (fun r hr=>by
      rw [BitFlagEmission.oldIdeal,List.length_map]
      exact BitFlagIdealPrice.word_len bad r.2 n w (ws r hr).2.1 (fun a ha=>((ws r hr).2.2 a ha).1))
    (fun r hr=>BitFlagIdealPrice.weighted A bad r n w hb (ws r hr).1 (ws r hr).2.1 (fun a ha=>((ws r hr).2.2 a ha).1))
  exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)

def rationalCap (A n w : ℕ) := BitFlagEntryPrice.wordPrice n (n*(n+2)) (BitFlagEntryPrice.wordPrice n (n+2)
  (BitFlagEntryPrice.rationalAtomCap A n w)) + (n*(n*(n+2))*(BitFlagAtom.wordBill A (w+w)+4)+1)

theorem rational {α : Type} (A field n w : ℕ) (rs : Records) (tag : BitFlagEntries.Rat→α)
    (one : 1≤w) (l : rs.length≤n) (ws : Words rs n w) :
    (BitFlagEmission.relabel (BitFlagEmission.forget (BitFlagEntries.rational A field rs)) tag
      (fun z=>BitFlagAtom.wordBill A z.2.natAbs.size)).2≤rationalCap A n w := by
  apply relabel_cost
  · exact BitFlagEntryPrice.rational A field n w rs one l (fun r hr=>⟨(ws r hr).1,(ws r hr).2.1,
      fun a ha=>⟨((ws r hr).2.2 a ha).2.1,fun pe hp=>(((ws r hr).2.2 a ha).2.2 pe hp).2⟩⟩)
  · exact (congrArg List.length (BitFlagEntries.rational_value A field rs)).le.trans (rational_length field rs n w l ws)
  · intro z hz; apply bit_word_mono le_rfl
    apply rational_width field rs n w one ws z
    exact (BitFlagEntries.rational_value A field rs) ▸ hz

def normCap (A n w : ℕ) := BitFlagEntryPrice.wordPrice n (n*n) (BitFlagEntryPrice.wordPrice n n
  (n*(BitFlagEntryPrice.factorPrice A w+4)+1)) + (n*(n*n)*(BitFlagAtom.wordBill A (w+w)+4)+1)

theorem norm {α : Type} (A n w : ℕ) (rs : Records) (tag : (ℕ×ℕ)→α) (l : rs.length≤n) (ws : Words rs n w) :
    (BitFlagEmission.relabel (BitFlagEmission.forget (BitFlagEntries.norm A rs)) tag
      (fun z=>BitFlagAtom.wordBill A z.2.size)).2≤normCap A n w := by
  apply relabel_cost
  · exact BitFlagEntryPrice.norm A n w rs l (fun r hr=>⟨(ws r hr).1,(ws r hr).2.1,
      fun a ha=>⟨((ws r hr).2.2 a ha).1.1,fun pe hp=>(((ws r hr).2.2 a ha).1.2.2.2 pe hp).2⟩⟩)
  · exact (congrArg List.length (BitFlagEntries.norm_value A rs)).le.trans (norm_length rs n w l ws)
  · intro z hz; apply bit_word_mono le_rfl
    apply norm_width rs n w ws z; exact (BitFlagEntries.norm_value A rs) ▸ hz

end BitFlagEmitBudget
set_option linter.hashCommand false in
#print axioms BitFlagEmitBudget.rational
