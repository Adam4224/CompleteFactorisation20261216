module

public import BitYSparseLoop

@[expose] public section

/-! The charged quotient has a separate zero-divisor exit. In the live
case its counters use the actual degrees of both arguments. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparseCorePrice.Recovery (Tape)
open BitSparsePaidScan (degree trim)
variable {a b : Tape w} {W : ℕ}
variable {z' : Packed w}
open BitSparsePaidDivision (shift eliminate loop)
open BitSparsePaidScan (take)
open BitSparsePaidQuotient (divide)
open BitSparsePaidFold (inv)

def countShifts (a : Tape w) (d : ℕ) : ℕ :=
  match (degree a).value with
  | none => 0
  | some e => e+1-d

theorem shifts_le {d : ℕ} (h : (degree b).value=some d) (ha : a.length≤W)
    (hb : b.length≤W) : d+countShifts a d≤W ∧ d+1≤W := by
  have db := BitSparseCorePrice.Recovery.degree_small b ((degree b).agrees.symm.trans h)
  unfold countShifts
  cases eq : (degree a).value with
  | none => change d+0≤W ∧ _; omega
  | some e =>
    have da := BitSparseCorePrice.Recovery.degree_small a ((degree a).agrees.symm.trans eq)
    change d+(e+1-d)≤W ∧ _
    omega

theorem divisor_len (d : ℕ) (b : Tape w) : (take (d+1) b).value.length≤d+1 := by
  rw [(take (d+1) b).agrees,List.length_take]
  omega

theorem divide_empty (wp : 0<w) (hf : f.length≤w+1) (sa : a.length≤W) (sb : b.length≤W)
    (e : (degree b).value=none) :
    (divide f wp hf a b sa sb).value=([],a) ∧
    (divide f wp hf a b sa sb).work=(degree b).work+2 := by
  unfold divide
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · rename_i h
    rw [e] at h
    contradiction

theorem divide_full {d : ℕ} (wp : 0<w) (hf : f.length≤w+1) (sa : a.length≤W) (sb : b.length≤W)
    (e : (degree b).value=some d) :
    let t := take (d+1) b
    let l := listItem d t.value
    let i := inv f wp hf l.value
    let r := loop f hf d t.value i.value (divisor_len d b) (countShifts a d) a sa (shifts_le e sa sb).1
    (divide f wp hf a b sa sb).value=r.value ∧
    (divide f wp hf a b sa sb).work=(degree b).work+(degree a).work+
      t.work+l.work+i.work+r.work+w+12 := by
  unfold divide
  dsimp only
  split
  · rename_i h
    rw [e] at h
    contradiction
  · rename_i h
    rw [e] at h
    cases h
    exact ⟨rfl,rfl⟩

def countCode (a d : T) : T := .branch a (lit 0) (minus (inc (.fst a)) d)
theorem count_eval {d : ℕ} (ha : Within p ρ (ordinal (degree a).value) i)
    (hd : Within q ρ (num d) j) (ok : (degree a).work≤B) (sm : d≤B) :
    Within (countCode p q) ρ (num (countShifts a d)) (2*i+j+2*tick B+4) := by
  unfold countShifts
  cases e : (degree a).value with
  | none =>
    rw [e] at ha
    exact (ha.no .literal).mono (by omega)
  | some l =>
    rw [e] at ha
    have le := (degree_le a e).trans ok
    exact (ha.yes (minusB (inc_eval ha.left le) hd le sm)).mono (by omega)

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.divide_full
