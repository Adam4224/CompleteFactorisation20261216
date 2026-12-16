module

public import PhysicalRationalGcd

@[expose] public section

/-! Astra 6.2. Count the actual words read by the early denominator
gcd scanner, including zero paid offset words on a factor exit. -/
noncomputable section
namespace PhysicalRationalClock

open PhysicalRationalBits PhysicalRationalAffine PhysicalRationalGcd
open OriginalRationalFieldExecution
open MainInternalChildLoop (Tape Outcome)
open FieldIncidences (Form)
open GuardedPublicDependency (guardUnit)
open PhysicalFieldSetup (stopFailure)
set_option maxHeartbeats 1800000

def firstClock {A : Type*} (f : A→Option ℕ) : ∀ k,Tape A k→Option ℕ×ℕ
  | 0,_ => (none,0)
  | k+1,(a,as) => match f a with
    | none => let r:=firstClock f k as; (r.1,r.2+1)
    | some n => (some n,1)

theorem first_value {A : Type*} (f : A→Option ℕ) (k : ℕ) (t : Tape A k) :
    (firstClock f k t).1=first f k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,as⟩ := t
    cases e : f a with
    | none => simpa only [firstClock,first,e] using ih as
    | some n => simp only [firstClock,first,e]

theorem first_bound {A : Type*} (f : A→Option ℕ) (k : ℕ) (t : Tape A k) :
    (firstClock f k t).2≤k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    obtain ⟨a,as⟩ := t
    cases e : f a with
    | none => simpa only [firstClock,e] using Nat.succ_le_succ (ih as)
    | some n => simpa only [firstClock,e] using Nat.succ_le_succ (Nat.zero_le k)

structure Reads where
  primeWords : ℕ
  offsetWords : ℕ
deriving DecidableEq

def reads (test : ℕ→Bool) {M b N : ℕ} [NeZero N] (t : Packet M b) : Reads :=
  let q := firstClock (primeWord test M) (b^3) t.words.1
  let r := fun () => (firstClock (offsetWord M) (b^2) t.words.2).2
  ⟨q.2,match q.1 with
    | none => 0
    | some Q => match guardUnit (Q:ZMod N) with
      | .error _ => 0
      | .ok _ => r ()⟩

theorem guards_before_offset (test : ℕ→Bool) {M b N : ℕ} [NeZero N] (t : Packet M b)
    (Q : ℕ) (hq : prime test M (b^3) t.words.1=some Q)
    (e : GuardedPublicDependency.Failure N) (hg : guardUnit (Q:ZMod N)=.error e) :
    (reads (N:=N) test t).offsetWords=0 := by
  simp only [reads,first_value]; rw [show first (primeWord test M) (b^3) t.words.1 = some Q from hq]; simp only [hg]

theorem reads_bound (test : ℕ→Bool) {M b N : ℕ} [NeZero N] (t : Packet M b) :
    (reads (N:=N) test t).primeWords≤b^3 ∧ (reads (N:=N) test t).offsetWords≤b^2 := by
  refine ⟨first_bound _ _ _,?_⟩
  unfold reads
  simp only [first_value]; change (match prime test M (b^3) t.words.1 with
    | none => 0
    | some Q => match guardUnit (Q:ZMod N) with
      | .error _ => 0
      | .ok _ => (firstClock (offsetWord M) (b^2) t.words.2).2)≤b^2
  cases prime test M (b^3) t.words.1 with
  | none => exact Nat.zero_le _
  | some Q =>
    change (match guardUnit (Q:ZMod N) with
      | .error _ => 0
      | .ok _ => (firstClock (offsetWord M) (b^2) t.words.2).2)≤b^2
    cases guardUnit (Q:ZMod N) with
    | error => exact Nat.zero_le _
    | ok => exact first_bound _ _ _

def bitReads (test : ℕ→Bool) {M b N : ℕ} [NeZero N] (t : Packet M b) :=
  let c := reads (N:=N) test t
  c.primeWords*width (3*M/4) M+c.offsetWords*width (M/2) (3*M/4)

theorem bits_bound (test : ℕ→Bool) {M N : ℕ} [NeZero N] (h : M≤N) (t : Packet M N.size) :
    bitReads (N:=N) test t≤N.size^4+N.size^3 := by
  have c := reads_bound (N:=N) test t
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ c.1) (Nat.mul_le_mul_right _ c.2)).trans (bitCap_bound h)

def poolBits (test : ℕ→Bool) {N b A B : ℕ} [NeZero N] (main : Packet A b) (aux : List (Packet B b)) :=
  bitReads (N:=N) test main+(aux.map (bitReads (N:=N) test)).sum

theorem pool_bound (test : ℕ→Bool) {N A B : ℕ} [NeZero N] (ha : A≤N) (hb : B≤N)
    (main : Packet A N.size) (aux : List (Packet B N.size)) (baux : aux.length≤N.size) :
    poolBits (N:=N) test main aux≤(N.size+1)*(N.size^4+N.size^3) := by
  let C := N.size^4+N.size^3
  have hi (ps : List (Packet B N.size)) : (ps.map (bitReads (N:=N) test)).sum≤ps.length*C := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have q : bitReads (N:=N) test p≤C := bits_bound test hb p
      omega
  have h := Nat.add_le_add (bits_bound test ha main) (hi aux)
  have h' := Nat.add_le_add_left (Nat.mul_le_mul_right C baux) C
  exact h.trans (h'.trans_eq (by rw [Nat.succ_mul,Nat.add_comm]))

end PhysicalRationalClock
