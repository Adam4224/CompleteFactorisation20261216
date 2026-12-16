module

public import BitYSparseSlot

@[expose] public section

/-! Numerical volume bounds for actual retained factors. Both labels
and multiplicities are bounded by the bit length of the original
argument. The private quota is independent of the number of retries
used to find a completed word. -/
namespace BitYSparse
open BitFlagScan (atom record walk pair)
open MainInternalRequestLoop (Atom Word)
open BitDirectPrivateSlots (Trial)
open PrivateWordProduct (Records)
open SmallPart (Factors)
set_option autoImplicit false
set_option maxHeartbeats 1600000

def FactorRoom (b : ℕ) (fs : Factors) : Prop :=
  (∀ pe∈fs,pe.1.Prime ∧ 0<pe.2) ∧ SmallPart.value fs < 2^b

theorem FactorRoom.length {b : ℕ} {fs : Factors} (h : FactorRoom b fs) : fs.length≤b :=
  ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((PrivateFactorSearchLoop.lengthPrice fs h.1).trans_lt h.2)).le

theorem FactorRoom.label {b : ℕ} {fs : Factors} (h : FactorRoom b fs) {pe : ℕ×ℕ}
    (inside : pe ∈ fs) : pe.1.size ≤ b ∧ pe.2 ≤ b ∧ pe.1≤SmallPart.value fs := by
  have pow : pe.1^pe.2≤SmallPart.value fs := by
    induction fs with
    | nil => contradiction
    | cons a fs ih =>
      obtain ⟨p,m⟩ := h.1 a List.mem_cons_self
      have high : 0<a.1^a.2 := Nat.pow_pos p.pos
      have tail : ∀ x∈fs,x.1.Prime ∧ 0<x.2 := fun x hx=>h.1 x (List.mem_cons_of_mem a hx)
      have lo := lt_of_lt_of_le (by positivity : 0<2^fs.length) (PrivateFactorSearchLoop.lengthPrice fs tail)
      have eq : SmallPart.value (a::fs)=a.1^a.2*SmallPart.value fs := by cases a; rfl
      rw [eq]
      rcases List.mem_cons.mp inside with rfl|mem
      · exact Nat.le_mul_of_pos_right _ lo
      · have right := Nat.le_mul_of_pos_left (SmallPart.value fs) high
        exact (ih ⟨tail,(right.trans_eq eq.symm).trans_lt h.2⟩ mem).trans right
  obtain ⟨p,m⟩ := h.1 pe inside
  have lower : pe.1≤pe.1^pe.2 := by
    simpa using Nat.pow_le_pow_right p.pos (show 1≤pe.2 from m)
  have small := lower.trans pow
  have depth := Nat.pow_le_pow_left p.two_le pe.2
  exact ⟨Nat.size_le.mpr (small.trans_lt h.2),
    ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((depth.trans pow).trans_lt h.2)).le,small⟩

def pairBits (b : ℕ) := (b+1)+(b+1)+1
def factorsBits (b : ℕ) := b*(pairBits b+1)+1
def atomBits (b : ℕ) := pairBits b+(factorsBits b+(pairBits b+factorsBits b+1)+1)+1
def rowBits (b w : ℕ) := b*((b+1)+w+1+1)+1

theorem pair_bound {b : ℕ} {v : ℕ×ℕ} (a : v.1.size≤b) (c : v.2.size≤b) :
    (pair v).bits≤pairBits b := by
  simp only [pair,BitFlagScan.join,BitFlagScan.read,pairBits]
  omega

theorem FactorRoom.price {b : ℕ} {fs : Factors} (h : FactorRoom b fs) :
    (walk pair fs).bits≤factorsBits b := by
  apply walk_bits _ _ _ _ h.length
  intro pe mem
  obtain ⟨x,y,_⟩ := h.label mem
  exact pair_bound x ((self_size _).trans y)

theorem origin_price {N w : ℕ} {single : Trial N} {rs : Records} (h : Origin single rs)
    (bound : ∀ p : ℕ, p.Prime → p ≤ N → ∀ x y word,
      single p x=some (.row word,y) → wordBits word ≤ w) :
    volume rs ≤ rowBits N.size w := by
  have valid : FactorRoom N.size (rs.map Prod.fst) :=
    ⟨h.1,h.2.1.trans_lt (Nat.lt_size_self N)⟩
  have len := valid.length
  rw [List.length_map] at len
  apply walk_bits _ _ _ _ len
  intro r mem
  have fs : r.1∈rs.map Prod.fst := List.mem_map.mpr ⟨r,mem,rfl⟩
  obtain ⟨_,e,p⟩ := valid.label fs
  obtain ⟨bits,tail,hr⟩ := h.2.2 r mem
  have t := bound r.1.1 (valid.1 _ fs).1 (p.trans h.2.1) bits tail _ hr
  have m := (self_size _).trans e
  change r.1.2.size+1+wordBits r.2+1 ≤ _
  omega

theorem pivot_price {p : ℕ} {word : Word} :
    volume [((p,1),word)]≤wordBits word+5 := by
  change Nat.size 1+1+wordBits word+1+(Nat.size 0+1)+1 ≤ _
  have : Nat.size 1=1 := by decide
  have : Nat.size 0=0 := by decide
  omega

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.origin_price
