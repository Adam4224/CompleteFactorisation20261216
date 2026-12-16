module

public import RetainedColumnCodes
public import LatePublicSparseErasure

@[expose] public section

/-! Astra 6.2. Bit widths of the column codes actually compared by the
archive sorter, and the reached comparisons in its indexed binary search. -/
namespace BitArchiveKeys
open NativeMixedLedger FifthSignedSourceWord

theorem pair_width {u v w : ℕ} (hu : u.size≤w) (hv : v.size≤w) :
    (Nat.pair u v).size≤2*w := by
  apply Nat.size_le.mpr
  have bound := Nat.pair_lt_max_add_one_sq u v
  have fit : max u v+1≤2^w := Nat.succ_le_of_lt (max_lt (Nat.size_le.mp hu) (Nat.size_le.mp hv))
  exact (bound.trans_le (Nat.pow_le_pow_left fit 2)).trans_eq (by rw [←pow_mul,Nat.mul_comm w 2])

variable {k : ℕ} (count : FieldSlot k→ℕ)
local notation "P" => (fun f : FieldSlot k=>Fin (count f))
local notation "Inner" => PublicDependencyLedger.Key (FieldSlot k) RationalKey P
local notation "Outer" => PrintedPublicMatrixLayout.Key (FieldSlot k) RationalKey P

def rationalWidth : RationalKey→ℕ
  | .sign => 0
  | .prime p | .denominator p => p.size

def innerWidth : Inner→ℕ
  | .rational r => rationalWidth r
  | .ideal f z => max (slotID f).size (max z.1.size (RetainedColumnCodes.residue z.1 z.2).size)
  | .probe f i => max (slotID f).size i.val.size

def width : Outer→ℕ
  | .certificate c => innerWidth count c
  | .occurrence f => (slotID f).size
  | .normPrime p => p.size
  | .normSign | .privateParity => 0

private theorem tag {w : ℕ} (fit : 3≤w) {n : ℕ} (small : n≤4) : n.size≤w :=
  (Nat.size_le_size small).trans ((by decide : Nat.size 4≤3).trans fit)

private theorem rational_bound {w : ℕ} (tags : 3≤w) (r : RationalKey) (fits : rationalWidth r≤w) :
    (RetainedColumnCodes.rational r).size≤2*w := by
  cases r with
  | sign => exact pair_width (tag tags (by decide)) (tag tags (by decide))
  | prime p => exact pair_width (tag tags (by decide)) fits
  | denominator i => exact pair_width (tag tags (by decide)) fits

private theorem inner_bound {w : ℕ} (tags : 3≤w) (c : Inner) (fits : innerWidth count c≤w) :
    (RetainedColumnCodes.inner count c).size≤8*w := by
  cases c with
  | rational r =>
    have v := rational_bound tags r fits
    have z := pair_width (tag (show 3≤2*w by omega) (by decide : 0≤4)) v
    exact z.trans (by omega)
  | ideal f z =>
    change max _ (max _ _)≤w at fits
    obtain ⟨fs,pq⟩ := max_le_iff.mp fits
    obtain ⟨p,r⟩ := max_le_iff.mp pq
    have label := pair_width p r
    have field := pair_width (fs.trans (show w≤2*w by omega)) label
    exact (pair_width (tag (show 3≤2*(2*w) by omega) (by decide : 1≤4)) field).trans (by omega)
  | probe f i =>
    obtain ⟨fs,ix⟩ := max_le_iff.mp fits
    have field := pair_width fs ix
    exact (pair_width (tag (show 3≤2*w by omega) (by decide : 2≤4)) field).trans (by omega)

theorem code_width {w : ℕ} (tags : 3≤w) (c : Outer) (fits : width count c≤w) :
    (RetainedColumnCodes.code count c).size≤16*w := by
  cases c with
  | certificate c =>
    exact (pair_width (tag (show 3≤8*w by omega) (by decide : 0≤4)) (inner_bound count tags c fits)).trans (by omega)
  | occurrence f => exact (pair_width (tag tags (by decide : 1≤4)) fits).trans (by omega)
  | normPrime p => exact (pair_width (tag tags (by decide : 2≤4)) fits).trans (by omega)
  | normSign => exact (pair_width (tag tags (by decide : 3≤4)) (tag tags (by decide : 0≤4))).trans (by omega)
  | privateParity => exact (pair_width (tag tags (by decide : 4≤4)) (tag tags (by decide : 0≤4))).trans (by omega)

theorem positive_residue {p : ℕ} (pos : 0<p) (z : ZMod p) :
    (RetainedColumnCodes.residue p z).size≤p.size := by
  cases p with
  | zero => omega
  | succ p => exact Nat.size_le_size (Nat.le_of_lt z.val_lt)

/-- The returned index and the number of dictionary probes on this key.
One read of the cached code supports both comparisons. -/
def find {n : ℕ} (code : Fin n→ℕ) (key : ℕ) : ℕ→ℕ→ℕ→Option (Fin n)×ℕ
  | 0,_,_ => (none,0)
  | f+1,lo,hi =>
    if span : lo<hi ∧ hi≤n then
      let m : Fin n := ⟨lo+(hi-lo)/2,by omega⟩
      let word := code m
      if word=key then (some m,1)
      else
        let child := if word<key then find code key f (m.val+1) hi else find code key f lo m.val
        (child.1,child.2+1)
    else (none,0)

theorem find_spec {n : ℕ} (code : Fin n→ℕ) (key f lo hi : ℕ) :
    (find code key f lo hi).1=SparseOrderedColumns.find code key f lo hi ∧
    (find code key f lo hi).2≤f := by
  induction f generalizing lo hi with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ f ih =>
    by_cases span : lo<hi ∧ hi≤n
    · let m : Fin n := ⟨lo+(hi-lo)/2,by omega⟩
      by_cases same : code m=key
      · simp only [find,SparseOrderedColumns.find,dif_pos span,m] at *
        simp [same,m] at *
      · by_cases left : code m<key
        · simpa only [find,SparseOrderedColumns.find,dif_pos span,
            if_neg same,if_pos left,m] using And.intro (ih (m.val+1) hi).1 (Nat.succ_le_succ (ih (m.val+1) hi).2)
        · simpa only [find,SparseOrderedColumns.find,dif_pos span,if_neg same,if_neg left,m]
            using And.intro (ih lo m.val).1 (Nat.succ_le_succ (ih lo m.val).2)
    · simp [find,SparseOrderedColumns.find,span]

end BitArchiveKeys
