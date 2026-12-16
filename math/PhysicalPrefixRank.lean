module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. A checked logarithmic count search. Empty denominator
slices are skipped automatically, and the selected slice contains the
exact original rank. -/
namespace PhysicalPrefixRank

def seek (count : ℕ→ℕ) (rank : ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0,lo,_ => lo
  | fuel+1,lo,hi =>
    if hi≤lo+1 then lo else
      let mid := (lo+hi)/2
      if rank<count mid then seek count rank fuel lo mid else seek count rank fuel mid hi

theorem find (count : ℕ→ℕ) (rank : ℕ) :
    ∀fuel lo hi,hi-lo≤2^fuel → count lo≤rank → rank<count hi → lo≤hi →
    let b:=seek count rank fuel lo hi
    lo≤b ∧ b<hi ∧ count b≤rank ∧ rank<count (b+1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi fit l h order b
    have ne : lo≠hi := by intro eq;rw [eq] at l;omega
    have eq : hi=lo+1 := by simp only [pow_zero] at fit;omega
    subst hi
    exact ⟨le_rfl,Nat.lt_succ_self _,l,h⟩
  | succ fuel ih =>
    intro lo hi fit l h order b
    have ne : lo≠hi := by intro eq;rw [eq] at l;omega
    by_cases close : hi≤lo+1
    · have eq : hi=lo+1 := by omega
      subst hi
      have bEq : b=lo := by simp only [b,seek,if_pos (Nat.le_refl _)]
      exact ⟨bEq.ge,by omega,bEq.symm ▸ l,by rw [bEq];exact h⟩
    · let mid := (lo+hi)/2
      have between : lo<mid ∧ mid<hi := by dsimp only [mid];omega
      have leftFit : mid-lo≤2^fuel := by dsimp only [mid];omega
      have rightFit : hi-mid≤2^fuel := by dsimp only [mid];omega
      by_cases lc : rank<count mid
      · have hit := ih lo mid leftFit l lc between.1.le
        have bEq : b=seek count rank fuel lo mid := by simp only [b,seek,if_neg close,if_pos lc,mid]
        rw [bEq]
        exact ⟨hit.1,hit.2.1.trans between.2,hit.2.2⟩
      · have hit := ih mid hi rightFit (Nat.le_of_not_gt lc) h between.2.le
        have bEq : b=seek count rank fuel mid hi := by simp only [b,seek,if_neg close,if_neg lc,mid]
        rw [bEq]
        exact ⟨between.1.le.trans hit.1,hit.2⟩

def select (count : ℕ→ℕ) (len rank : ℕ) : Option ℕ :=
  if rank<count len then some (seek count rank len.size 0 len) else none

theorem select_some (count : ℕ→ℕ) (start : count 0=0) {len rank b : ℕ}
    (hit : select count len rank=some b) :
    b<len ∧ count b≤rank ∧ rank<count (b+1) := by
  unfold select at hit
  by_cases ok : rank<count len
  · rw [if_pos ok,Option.some.injEq] at hit
    subst b
    have room : len-0≤2^len.size := by simpa only [Nat.sub_zero] using (Nat.lt_size_self len).le
    have home : count 0≤rank := by rw [start];exact Nat.zero_le _
    exact (find count rank len.size 0 len room home ok (Nat.zero_le _)).2
  · rw [if_neg ok] at hit
    cases hit

end PhysicalPrefixRank
