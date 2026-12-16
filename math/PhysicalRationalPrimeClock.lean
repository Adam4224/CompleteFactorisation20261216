module

public import NativePrimeInstructionClock
public import Mathlib.Data.Nat.Size
public import PhysicalRationalClock

@[expose] public section

/-! Astra 6.2. Charge each actual in-band prime candidate during the
first-success rational draw. The all-slot bound also covers tapes stopped
by the early denominator gcd. -/
noncomputable section
namespace PhysicalRationalPrimeClock

open NativeEulerJacobi (test)
open NativePrimeInstructionClock PhysicalRationalBits PhysicalRationalAffine
open OriginalRationalFieldExecution
open MainInternalChildLoop (Tape)
set_option maxHeartbeats 1300000

def candidate (C M : ℕ) (t : PrimeBits M) : Option ℕ×ℕ :=
  match affine (3*M/4) M (NativeProbeFairBits.decode _ t) with
  | none => (none,0)
  | some q =>
    let h := meteredTest C q
    (if h.1 then some q else none,h.2*(8*(q.size+1)+C.size)^2)

theorem candidate_value (C M : ℕ) (t : PrimeBits M) :
    (candidate C M t).1=primeWord (test C) M t := by
  unfold candidate primeWord
  cases affine (3*M/4) M (NativeProbeFairBits.decode _ t) with
  | none => rfl
  | some q => simp only [test_value]; rfl

def perCandidate (C N : ℕ) := 128*(C+1)*(8+C.size)^2*(N.size+1)^8

theorem candidate_bound (C : ℕ) {M N : ℕ} (le : M≤N) (t : PrimeBits M) :
    (candidate C M t).2≤perCandidate C N := by
  unfold candidate
  split
  · exact Nat.zero_le _
  · rename_i q eq
    have qm : q≤M := by
      unfold affine at eq
      split at eq
      · rename_i h
        have e := Option.some.inj eq
        have ge : 3*M/4≤M := by omega
        omega
      · contradiction
    have k := Nat.size_le_size (qm.trans le)
    exact (bitClock_bound C q).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right k _) _))

def firstMeter {A : Type*} (f : A→Option ℕ×ℕ) : ∀ k,Tape A k→Option ℕ×ℕ
  | 0,_ => (none,0)
  | k+1,(t,ts) =>
    let w := f t
    match w.1 with
    | some _ => w
    | none => let v := firstMeter f k ts; (v.1,w.2+v.2)

theorem first_value {A : Type*} (f : A→Option ℕ×ℕ) (k : ℕ) (t : Tape A k) :
    (firstMeter f k t).1=first (fun a=>(f a).1) k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,as⟩ := t
    cases e : (f a).1 with
    | none => simpa only [firstMeter,first,e] using ih as
    | some n => simp only [firstMeter,first,e]

theorem first_bound {A : Type*} (f : A→Option ℕ×ℕ) (c : ℕ) (p : ∀ a,(f a).2≤c)
    (k : ℕ) (t : Tape A k) : (firstMeter f k t).2≤k*c := by
  induction k with
  | zero => simp [firstMeter]
  | succ k ih =>
    obtain ⟨a,as⟩ := t
    cases e : (f a).1 with
    | none =>
      simp only [firstMeter,e,Nat.succ_mul]
      exact (Nat.add_le_add (p a) (ih as)).trans_eq (Nat.add_comm _ _)
    | some n =>
      simp only [firstMeter,e,Nat.succ_mul]
      exact (p a).trans (Nat.le_add_left _ _)

def primeMeter (C M k : ℕ) (t : Tape (PrimeBits M) k) := firstMeter (candidate C M) k t

theorem prime_value (C M k : ℕ) (t : Tape (PrimeBits M) k) :
    (primeMeter C M k t).1=prime (test C) M k t := by
  unfold primeMeter prime
  rw [first_value]
  simp only [candidate_value]

theorem prime_bound (C : ℕ) {M N : ℕ} (le : M≤N)
    (k : ℕ) (t : Tape (PrimeBits M) k) : (primeMeter C M k t).2≤k*perCandidate C N :=
  first_bound _ _ (candidate_bound C le) _ _

def poolClock (C : ℕ) {N M A : ℕ} (t : Tape (PrimeBits M) (N.size^3))
    (ts : List (Tape (PrimeBits A) (N.size^3))) :=
  (primeMeter C M _ t).2+(ts.map (fun s=>(primeMeter C A _ s).2)).sum

theorem pool_bound (C : ℕ) {N M A : ℕ} (hm : M≤N) (ha : A≤N)
    (t : Tape (PrimeBits M) (N.size^3)) (ts : List (Tape (PrimeBits A) (N.size^3)))
    (length : ts.length≤N.size) :
    poolClock C t ts≤128*(C+1)*(8+C.size)^2*(N.size+1)^12 := by
  let b:=N.size
  let c:=perCandidate C N
  let s:=b^3*c
  have norm : s≤128*(C+1)*(8+C.size)^2*(b+1)^11 := by
    have h := Nat.pow_le_pow_left (Nat.le_succ b) 3
    calc s ≤ (b+1)^3*c := Nat.mul_le_mul_right _ h
         _ = _ := by dsimp only [c,perCandidate,b];ring
  have aux (ws : List (Tape (PrimeBits A) (N.size^3))) :
      (ws.map (fun w=>(primeMeter C A _ w).2)).sum≤ws.length*s := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (prime_bound C ha _ w) ih).trans_eq (Nat.add_comm _ _)
  calc poolClock C t ts ≤ s+ts.length*s := Nat.add_le_add (prime_bound C hm _ t) (aux ts)
       _ = (ts.length+1)*s := by ring
       _ ≤ (b+1)*(128*(C+1)*(8+C.size)^2*(b+1)^11) :=
         Nat.mul_le_mul (Nat.add_le_add_right length _) norm
       _ = _ := by dsimp only [b];ring

end PhysicalRationalPrimeClock
