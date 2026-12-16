module

public import BitFlagEntryPrice
public import BitFlagIdealPrice
public import BitFlagEmission
public import Batteries.Tactic.OpenPrivate
import all BitPublicOrderClock

@[expose] public section

/-! Astra 6.2. The relabeling step sees products of given exponents.
Their bit lengths grow additively, even for repeated labels. -/
namespace BitFlagRowData
open BitFlagLocalCosts BitFlagEntryPrice
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom)
open BitFlagEntries (RowWord)
open private size_mul from BitPublicOrderClock
set_option autoImplicit false
set_option maxHeartbeats 1600000

def Atoms (a : Atom) (n w : ℕ) : Prop :=
  BitFlagIdealPrice.AtomRoom a n w ∧ a.rational.length≤n ∧ ∀pe∈a.rational,pe.1.size≤w ∧ pe.2.size≤w

def Words (rs : Records) (n w : ℕ) : Prop :=
  ∀r∈rs,r.1.2.size≤w ∧ r.2.length≤n ∧ ∀a∈r.2,Atoms a n w

theorem norm_width (rs : Records) (n w : ℕ) (words : Words rs n w) (z : ℕ×ℕ) (mem : z∈LiteralPublicFlags.normEntries rs) :
    z.2.size≤w+w := by
  obtain ⟨l,hl,zl⟩ := List.mem_flatten.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  obtain ⟨l,hl,zl⟩ := List.mem_flatten.mp zl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  obtain ⟨pe,hp,rfl⟩ := List.mem_map.mp zl
  exact (size_mul _ _).trans (Nat.add_le_add (words r hr).1 (((words r hr).2.2 a ha).1.2.2.2 pe hp).2)

theorem rational_width (field : ℕ) (rs : Records) (n w : ℕ) (one : 1≤w) (words : Words rs n w) (z : BitFlagEntries.Rat)
    (mem : z∈NativePhysicalExponents.entries field rs) : z.2.natAbs.size≤w+w := by
  induction rs with
  | nil => cases mem
  | cons r tl ih =>
    have head := words r (List.mem_cons_self)
    rw [NativePhysicalExponents.entries,List.mem_append] at mem
    rcases mem with fromRow|later
    · obtain ⟨l,hl,zl⟩ := List.mem_flatten.mp fromRow
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp zl
      have width := correction_width field a w one (fun pe hp=>((head.2.2 a ha).2.2 pe hp).2) y hy
      simp only [Int.natAbs_mul,Int.natAbs_natCast]
      exact (size_mul _ _).trans (Nat.add_le_add head.1 width)
    · exact ih (fun v hv=>words v (List.mem_cons_of_mem _ hv)) later

theorem rational_length (field : ℕ) (rs : Records) (n w : ℕ) (len : rs.length≤n) (words : Words rs n w) :
    (NativePhysicalExponents.entries field rs).length≤n*(n*(n+2)) := by
  rw [←BitFlagEntries.rational_value 0,(BitFlagEntries.rational 0 field rs).agrees]
  apply join_length _ _ _ _ len; intro r hr
  apply join_length _ _ _ _ (words r hr).2.1; intro a ha
  rw [List.length_map,correction_len]
  exact Nat.add_le_add_right ((words r hr).2.2 a ha).2.1 2

theorem norm_length (rs : Records) (n w : ℕ) (len : rs.length≤n) (words : Words rs n w) :
    (LiteralPublicFlags.normEntries rs).length≤n*(n*n) := by
  apply join_length _ _ _ _ len; intro r hr
  exact norm_word_length _ n _ (words r hr).2.1 (fun a ha=>((words r hr).2.2 a ha).1.1)

theorem ideal_length (bad : ℤ) (rs : Records) (n w : ℕ) (len : rs.length≤n) (words : Words rs n w) :
    (LiteralPublicFlags.rowIdeal bad rs).length≤n*(n*n) := by
  apply join_length _ _ _ _ len; intro r hr
  rw [List.length_map]
  exact BitFlagIdealPrice.word_len bad r.2 n w (words r hr).2.1 (fun a ha=>((words r hr).2.2 a ha).1)

end BitFlagRowData
set_option linter.hashCommand false in
#print axioms BitFlagRowData.rational_width
