module

public import SmallPart
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-! Astra 6.2. Preserve the verified small powers and append the returned
fast-tree factors of the actual numerical residual. -/
namespace FastEllipticMergedReport
open SmallPart

theorem positive {n : ℕ} (t : Tree n) : 0<n := by
  induction t with
  | one => decide
  | prime p h => have := h.1; omega
  | exhausted a h => omega
  | split _ _ _ _ hl hr => exact Nat.mul_pos hl hr
  | power _ k ht => exact Nat.pow_pos ht

private theorem extractOne (y : ℕ) (t : Tree 1) : extract y t=([],1) := by
  obtain ⟨ok,eq⟩ := extractSound y t
  have rem : (extract y t).2=1 := Nat.dvd_one.mp ⟨_,by rw [Nat.mul_comm]; exact eq.symm⟩
  have val : value (extract y t).1=1 := by simpa only [rem,mul_one] using eq
  cases e : (extract y t).1 with
  | nil => exact Prod.ext e rem
  | cons z L =>
    have hz := ok z (e ▸ List.mem_cons_self ..)
    have dvd : z.1∣value (extract y t).1 := by
      rw [e]
      exact (dvd_pow_self _ hz.2.2.ne').trans (dvd_mul_right _ _)
    rw [val] at dvd
    have eq1 := Nat.dvd_one.mp dvd
    have lo := hz.1.1
    omega

def join {a b : ℕ} (t : Tree a) (u : Tree b) : Tree (a*b) := by
  by_cases ha : a=1
  · exact (show b=a*b by simp [ha]) ▸ u
  by_cases hb : b=1
  · exact (show a=a*b by simp [hb]) ▸ t
  have pa := positive t
  have pb := positive u
  exact Tree.split (by omega) (by omega) t u

private theorem extractCast {a b : ℕ} (h : a=b) (y : ℕ) (t : Tree a) :
    extract y (h ▸ t)=extract y t := by cases h; rfl

private theorem extractJoin {a b : ℕ} (y : ℕ) (t : Tree a) (u : Tree b) :
    extract y (join t u)=((extract y t).1++(extract y u).1,(extract y t).2*(extract y u).2) := by
  by_cases ha : a=1
  · subst a
    unfold join
    rw [dif_pos rfl,extractCast,extractOne y t]
    simp
  by_cases hb : b=1
  · subst b
    unfold join
    rw [dif_neg ha,dif_pos rfl,extractCast,extractOne y u]
    simp
  · unfold join
    rw [dif_neg ha,dif_neg hb]
    rfl

def pack (base : ℕ) : (F : Factors) → verified base F → Tree (value F)
  | [], _ => Tree.one
  | (p,0)::_, h => False.elim (Nat.not_lt_zero _ (h (p,0) (List.mem_cons_self ..)).2.2)
  | (p,e+1)::F, h =>
    join (Tree.power (Tree.prime p (h (p,e+1) (List.mem_cons_self ..)).1) e)
      (pack base F (fun pe hp => h pe (List.mem_cons_of_mem _ hp)))

private theorem extractPack {base y : ℕ} (baseLe : base≤y) (F : Factors) (h : verified base F) :
    extract y (pack base F h)=(F,1) := by
  induction F with
  | nil => rfl
  | cons z F ih =>
    rcases z with ⟨p,e⟩
    have allowed : p≤y := (h (p,e) (List.mem_cons_self ..)).2.1.trans baseLe
    cases e with
    | zero => exact (Nat.not_lt_zero _ (h (p,0) (List.mem_cons_self ..)).2.2).elim
    | succ e =>
      have tailOK : verified base F := fun pe hp => h pe (List.mem_cons_of_mem _ hp)
      let head := Tree.power (Tree.prime p (h (p,e+1) (List.mem_cons_self ..)).1) e
      rw [pack]
      change extract y (join head (pack base F tailOK)) = _
      rw [extractJoin, ih tailOK]
      simp [head, extract, allowed, raise]

/-- Replace the verified base report by its certified prime powers, then
append the actual tree run on the single residual from that report. -/
def mergeTree {n : ℕ} (base : ℕ) (before : Tree n)
    (after : Tree (extract base before).2) : Tree n :=
  (extractSound base before).2 ▸ join (pack base (extract base before).1
    (extractSound base before).1) after

theorem extraction {base y n : ℕ} (baseLe : base≤y) (before : Tree n)
    (after : Tree (extract base before).2) :
    extract y (mergeTree base before after)=((extract base before).1++(extract y after).1,(extract y after).2) := by
  unfold mergeTree
  rw [extractCast,extractJoin,extractPack baseLe]
  simp

theorem completeness {base y n : ℕ} (baseLe : base≤y) (before : Tree n)
    (after : Tree (extract base before).2) :
    safe y (mergeTree base before after) ↔ safe y after := by
  rw [←completeIff,extraction baseLe,completeIff]

theorem residualDvd {n : ℕ} (base : ℕ) (before : Tree n) : (extract base before).2∣n :=
  ⟨value (extract base before).1,by rw [mul_comm]; exact (extractSound base before).2.symm⟩

theorem residualPositive {n : ℕ} (base : ℕ) (before : Tree n) : 0<(extract base before).2 :=
  Nat.pos_of_dvd_of_pos (residualDvd base before) (positive before)

#print axioms extraction
#print axioms completeness

end FastEllipticMergedReport
