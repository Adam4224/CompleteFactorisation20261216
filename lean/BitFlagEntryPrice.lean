module

public import BitFlagEntries
public import BitFlagLocalCosts

@[expose] public section

/-! Astra 6.2. Price the rational and norm lists on the physical records.
All three traversals are within one row, including every repeated entry. -/
namespace BitFlagEntryPrice
open MainInternalRequestLoop (Atom Word)
open BitFlagEntries (Records RowWord)
open BitFlagLists BitFlagLocalCosts
set_option autoImplicit false
set_option maxHeartbeats 2200000

def factorPrice (A w : ℕ) := 16*(A+1)*(w+2)*(w+2)+4
def wordPrice (n len atom : ℕ) := n*(atom+3*(len+1)+4)+1

theorem norm_atom (A m n w : ℕ) (a : Atom) (sz : a.algebraic.length≤n) (hm : m.size≤w)
    (he : ∀pe∈a.algebraic,pe.2.size≤w) :
    (BitFlagEntries.normAtom A m a).work≤n*(factorPrice A w+4)+1 := by
  apply mapped _ _ _ _ sz
  intro pe hit
  exact Nat.add_le_add_right (mul_bill (m:ℤ) (pe.2:ℤ) hm (he pe hit)) 4

theorem norm_word_length (m n : ℕ) (xs : Word) (len : xs.length≤n) (sz : ∀a∈xs,a.algebraic.length≤n) :
    ((xs.map fun a=>(a.algebraic.map fun pe=>(pe.1,m*pe.2))).flatten).length≤n*n := by
  apply join_length _ _ _ _ len; intro a mem; simpa only [List.length_map] using sz a mem

theorem norm_word (A n w : ℕ) (r : RowWord) (hm : r.1.2.size≤w) (len : r.2.length≤n)
    (atoms : ∀a∈r.2,a.algebraic.length≤n ∧ ∀pe∈a.algebraic,pe.2.size≤w) :
    (BitFlagEntries.normWord A r).work≤wordPrice n n (n*(factorPrice A w+4)+1) := by
  have h := flatten_live (BitFlagEntries.normAtom A r.1.2) r.2 n (n*(factorPrice A w+4)+1)
    (fun a ha=>by simpa only [List.length_map] using (atoms a ha).1)
    (fun a ha=>norm_atom A _ n w a (atoms a ha).1 hm (atoms a ha).2)
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)

theorem norm (A n w : ℕ) (rs : Records) (len : rs.length≤n)
    (rows : ∀r∈rs,r.1.2.size≤w ∧ r.2.length≤n ∧
      ∀a∈r.2,a.algebraic.length≤n ∧ ∀pe∈a.algebraic,pe.2.size≤w) :
    (BitFlagEntries.norm A rs).work≤wordPrice n (n*n) (wordPrice n n (n*(factorPrice A w+4)+1)) := by
  have h := flatten_live (BitFlagEntries.normWord A) rs (n*n) _
    (fun r hr=>norm_word_length r.1.2 n r.2 (rows r hr).2.1 (fun a ha=>((rows r hr).2.2 a ha).1))
    (fun r hr=>norm_word A n w r (rows r hr).1 (rows r hr).2.1 (rows r hr).2.2)
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)

theorem correction_len (field : ℕ) (a : Atom) : (FifthSignedSourceWord.correction field a).length=a.rational.length+2 := by
  simp [FifthSignedSourceWord.correction,List.length_map]

theorem correction_width (field : ℕ) (a : Atom) (w : ℕ) (one : 1≤w) (he : ∀pe∈a.rational,pe.2.size≤w)
    (z : BitFlagEntries.Rat) (hit : z∈FifthSignedSourceWord.correction field a) : z.2.natAbs.size≤w := by
  simp only [FifthSignedSourceWord.correction,List.mem_cons,List.mem_map] at hit
  rcases hit with rfl|rfl|⟨pe,hp,rfl⟩
  · exact one
  · simpa only [Int.natAbs_one,Nat.size_one] using one
  · simpa only [Int.natAbs_neg,Int.natAbs_natCast] using he pe hp

def rationalAtomCap (A n w : ℕ) := 9*n+12+((n+2)*(factorPrice A w+4)+1)

theorem rational_atom (A field m n w : ℕ) (a : Atom) (one : 1≤w) (hm : m.size≤w)
    (sz : a.rational.length≤n) (he : ∀pe∈a.rational,pe.2.size≤w) :
    BitFlagEntries.atomPrice A field m a≤rationalAtomCap A n w := by
  have len : (FifthSignedSourceWord.correction field a).length≤n+2 := (correction_len field a).le.trans (Nat.add_le_add_right sz 2)
  have bound := sum_bound (FifthSignedSourceWord.correction field a) (v:=factorPrice A w+4)
    (f:=fun z : BitFlagEntries.Rat=>BitPublicOrderClock.mulTicks A (m:ℤ) z.2+4+4)
    (fun z hz=>Nat.add_le_add_right (Nat.add_le_add_right (mul_bill (m:ℤ) z.2 hm (correction_width field a w one he z hz)) 4) 4)
  have b := bound.trans (Nat.mul_le_mul_right _ len)
  unfold BitFlagEntries.atomPrice rationalAtomCap; omega

theorem rational (A field n w : ℕ) (rs : Records) (one : 1≤w) (len : rs.length≤n)
    (rows : ∀r∈rs,r.1.2.size≤w ∧ r.2.length≤n ∧
      ∀a∈r.2,a.rational.length≤n ∧ ∀pe∈a.rational,pe.2.size≤w) :
    (BitFlagEntries.rational A field rs).work≤wordPrice n (n*(n+2)) (wordPrice n (n+2) (rationalAtomCap A n w)) := by
  have atom_len (r : RowWord) (hr : r∈rs) (a : Atom) (ha : a∈r.2) :
      (FifthSignedSourceWord.correction field a).length≤n+2 :=
    (correction_len field a).le.trans (Nat.add_le_add_right ((rows r hr).2.2 a ha).1 _)
  have word (r : RowWord) (hr : r∈rs) : (BitFlagEntries.word A field r).work≤wordPrice n (n+2) (rationalAtomCap A n w) :=
    flattened _ _ _ _ _ (rows r hr).2.1 (fun a ha=>by simpa only [List.length_map] using atom_len r hr a ha)
      (fun a ha=>rational_atom A field r.1.2 n w a one (rows r hr).1 ((rows r hr).2.2 a ha).1 ((rows r hr).2.2 a ha).2)
  have h := flatten_live (BitFlagEntries.word A field) rs (n*(n+2)) _
    (fun r hr=>join_length _ _ _ _ (rows r hr).2.1 (fun a ha=>by simpa only [List.length_map] using atom_len r hr a ha)) word
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)

end BitFlagEntryPrice
set_option linter.hashCommand false in
#print axioms BitFlagEntryPrice.rational
set_option linter.hashCommand false in
#print axioms BitFlagEntryPrice.norm
