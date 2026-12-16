module

public import BitTapeScaleMathModulus
public import BitYBinaryProgram

@[expose] public section

/-! The prescribed monics are exactly the consecutive binary counters
from 2^d to 2^(d+1)-1. The high coefficient supplies the leading bit. -/
namespace BitTape.FieldSearch
open SparseBitPolynomial (Word)
open SparseBitSeed (lowWords lowWords_width lowWords_length candidates search check)
open SparseBitField (seedWord)
open SparseFieldSeedSearch (picked)
open BitTape.ScaleMath (bit)
open BitXHeap (encode value)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {d i n : ℕ}

def number (x : Word) := value (x.map bit)

theorem extend (x : Word) (z : ZMod 2) :
    number (x++[z]) = number x + 2^x.length * (bit z).toNat := by
  simp [number,BitXHeap.value_append,value]

theorem low (d i : ℕ) (h : i<(lowWords d).length) :
    number ((lowWords d)[i])=i := by
  induction d generalizing i with
  | zero =>
    have e : i=0 := by simp [lowWords] at h;omega
    subst i
    rfl
  | succ d ih =>
    simp only [lowWords] at h ⊢
    by_cases e : i<(lowWords d).length
    · rw [List.getElem_append_left (by simpa using e),List.getElem_map,extend,ih i e]
      simp [bit]
    · rw [List.getElem_append_right (by simpa using le_of_not_gt e),List.getElem_map,extend]
      have hwidth := lowWords_width (List.getElem_mem (n:=i-((lowWords d).map (fun w => w++[(0:ZMod 2)])).length) (l:=lowWords d)
        (by simp only [List.length_append,List.length_map] at h ⊢;omega))
      rw [hwidth,ih]
      have t : (bit 1).toNat=1 := by decide
      simp only [t,Nat.mul_one,List.length_map]
      rw [lowWords_length] at e ⊢
      omega

theorem ordered (d i : ℕ) (h : i<(candidates d).length) :
    number ((candidates d)[i])=2^d+i := by
  simp only [candidates,List.length_map] at h
  simp only [candidates,List.getElem_map,extend,low d i h,
    lowWords_width (List.getElem_mem h),show (bit 1).toNat=1 by decide]
  omega

theorem digits {x : Word} (h : x∈candidates d) :
    (number x).size=d+1 ∧ encode (number x).size (number x)=x.map bit := by
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
  have len := lowWords_width m
  have a : d<(number (u++[1])).size := Nat.lt_size.mpr (by
    rw [extend,len,show (bit 1).toNat=1 by decide];omega)
  have b : (number (u++[1])).size≤((u++[1]).map bit).length :=
    Nat.size_le.mpr (BitXHeap.value_bound _)
  have c : ((u++[1]).map bit).length=d+1 := by simp [len]
  have l : (number (u++[1])).size=d+1 := by omega
  exact ⟨l,by rw [l,←c];exact BitXHeap.encode_value _⟩

end BitTape.FieldSearch
#print axioms BitTape.FieldSearch.ordered
