module

public import KalaiFactoredBits
public import FairStoppedSuffix

@[expose] public section

/-! Astra 6.2. Exact law of the sequential fair-bit interval sampler.
Every in-range integer has the same finite-fuel mass and the only
remaining mass is the geometric timeout. The real cursor is used
directly and the unused suffix is preserved. -/
namespace FairKalaiIndex
open FairStoppedSuffix FairStoppedSuffix.Reader KalaiExactCoin KalaiFactoredBits
open scoped BigOperators
set_option maxHeartbeats 800000

def word : (k : ℕ) → Reader (Word k)
  | 0=>.done ()
  | k+1=>.draw ((word k).bind fun x=>.done (false,x)) ((word k).bind fun x=>.done (true,x))

theorem word_read (k : ℕ) (bits : List Bool) : (word k).read bits=readWord k bits := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih =>
    cases bits with
    | nil => rfl
    | cons bit tail =>
      cases bit <;> simp only [word,Reader.read,execute_bind,ih,readWord] <;> cases readWord k tail <;> rfl

theorem word_mean (k : ℕ) (f : Word k→ℝ) :
    (word k).mean f=(∑ w : Word k,f w)/(2:ℝ)^k := by
  induction k with
  | zero =>
    let g : Unit → ℝ := f
    change g () = (∑ w : Unit, g w) / (2 : ℝ)^0
    rw [pow_zero, div_one, Fintype.sum_unique]
  | succ k ih =>
    let g : Bool × Word k → ℝ := f
    have mean_eq : (word (k+1)).mean f =
        (((word k).mean fun a => g (false,a)) + (word k).mean fun a => g (true,a))/2 := by
      change (Reader.draw ((word k).bind fun x => Reader.done (false,x))
        ((word k).bind fun x => Reader.done (true,x))).mean g = _
      rw [mean, mean_bind, mean_bind] <;> rfl
    rw [mean_eq, ih, ih]
    change _ = (∑ w : Bool × Word k,g w)/(2:ℝ)^(k+1)
    rw [Fintype.sum_prod_type,Fintype.sum_bool,pow_succ]
    ring

theorem numbers (k : ℕ) (f : ℕ→ℝ) :
    (word k).mean (fun w=>f (value k w))=(∑ i∈Finset.range (2^k),f i)/(2:ℝ)^k := by
  rw [word_mean,←Fin.sum_univ_eq_sum_range]
  congr 1
  exact (Equiv.sum_comp (binaryDecode k) (fun i=>f i.val))

def choose (m : ℕ) : ℕ→Reader (Option ℕ)
  | 0=>.done none
  | t+1=>(word (Nat.clog 2 m)).bind fun w =>
    let x:=value (Nat.clog 2 m) w
    if x<m then .done (some x) else choose m t

theorem enough_word {k : ℕ} (bits : List Bool) (h : k≤bits.length) : ∃ w tail,readWord k bits=some (w,tail) := by
  induction k generalizing bits with
  | zero => exact ⟨(),bits,rfl⟩
  | succ k ih =>
    cases bits with
    | nil => simp at h
    | cons bit tail =>
      obtain ⟨w,end_,rw'⟩:=ih tail (by simpa using h)
      exact ⟨(bit,w),end_,by simp [readWord,rw']⟩

theorem concrete (m t : ℕ) (bits : List Bool) (room : t*Nat.clog 2 m≤bits.length) :
    (choose m t).read bits=some ((readIndex m t bits).value,(readIndex m t bits).remaining) := by
  induction t generalizing bits with
  | zero => rfl
  | succ t ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨w,tail,out⟩:=enough_word bits ((Nat.le_add_left (Nat.clog 2 m) (t*Nat.clog 2 m)).trans room)
    have next:=read_word_length out
    simp only [choose,execute_bind,word_read,out,readIndex]
    by_cases ok : value (Nat.clog 2 m) w<m
    · simp [ok,Reader.read]
    · simpa [ok] using ih tail (by omega)

private theorem parts {m b : ℕ} (size : m≤b) (f : ℕ→ℝ) (v : ℝ) :
    (∑ i∈Finset.range b,if i<m then f i else v)=(∑ i∈Finset.range m,f i)+(b-m:ℕ)*v := by
  rw [←Nat.add_sub_of_le size] 
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    rw [if_pos (Finset.mem_range.mp hx)]
  · simp only [show ∀i:ℕ,¬m+i<m by omega,if_false,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.add_sub_cancel_left]

theorem law (m : ℕ) (pos : 0<m) (t : ℕ) (f : Option ℕ→ℝ) :
    (choose m t).mean f=cappedIndexMass m t*(∑i∈Finset.range m,f (some i))+reject m^t*f none := by
  induction t with
  | zero => simp [choose,mean,cappedIndexMass]
  | succ t ih =>
    rw [choose,mean_bind]
    have term (w : Word (Nat.clog 2 m)) :
        (if value (Nat.clog 2 m) w<m then Reader.done (some (value _ w)) else choose m t).mean f =
        if value _ w<m then f (some (value _ w)) else (choose m t).mean f := by split <;> rfl
    simp_rw [term]
    rw [numbers (Nat.clog 2 m) (fun x=>if x<m then f (some x) else (choose m t).mean f)]
    rw [show (2:ℝ)^Nat.clog 2 m=(block m:ℝ) by simp [block]]
    rw [show (2:ℕ)^Nat.clog 2 m=block m from rfl]
    rw [parts (block_bounds m pos).1 (fun i=>f (some i)) ((choose m t).mean f),ih]
    simp only [cappedIndexMass,Finset.sum_range_succ',pow_succ',pow_zero,one_mul]
    have iden : ∀i:ℕ,reject m*(reject m^i*(1/(block m:ℝ)))=reject m*reject m^i*(1/(block m:ℝ)) := by intro i;ring
    simp_rw [←iden,←Finset.mul_sum]
    rw [Nat.cast_sub (block_bounds m pos).1]
    unfold reject
    field_simp [show (block m:ℝ)≠0 by exact_mod_cast (pos.trans_le (block_bounds m pos).1).ne']
    ring

end FairKalaiIndex
set_option linter.hashCommand false in
#print axioms FairKalaiIndex.concrete
set_option linter.hashCommand false in
#print axioms FairKalaiIndex.law
