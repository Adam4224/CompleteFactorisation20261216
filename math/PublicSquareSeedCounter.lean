module

public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The public square seed generator advances numeric
counters. Every binary coefficient word occurs in its exact width. -/
namespace PublicSquareSeedCounter
set_option maxHeartbeats 1800000

def digits : ℕ → ℕ → List ℤ
  | 0,_ => []
  | d+1,i => (i%2 : ℕ)::digits d (i/2)

def address : List ℤ → ℕ
  | [] => 0
  | a::as => a.toNat+2*address as

theorem digits_length (d i : ℕ) : (digits d i).length=d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [digits,List.length_cons,ih]

theorem address_range (l : List ℤ) (bits : ∀ a∈l,a=0 ∨ a=1) : address l<2^l.length := by
  induction l with
  | nil => decide
  | cons a rest ih =>
    have bound := ih (fun b mb=>bits b (List.mem_cons_of_mem _ mb))
    have head := bits a List.mem_cons_self
    rcases head with rfl|rfl
    · simp only [address,Int.toNat_zero,List.length_cons,pow_succ]
      omega
    · simp only [address,Int.toNat_one,List.length_cons,pow_succ]
      omega

theorem digits_address (l : List ℤ) (bits : ∀ a∈l,a=0 ∨ a=1) :
    digits l.length (address l)=l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih (fun b mb=>bits b (List.mem_cons_of_mem _ mb))
    have head := bits a List.mem_cons_self
    rcases head with rfl|rfl
    · simp only [List.length_cons,address,Int.toNat_zero,digits,zero_add,Nat.mul_mod_right,
        Nat.cast_zero]
      congr 1
      simpa only [Nat.mul_comm 2,Nat.mul_div_cancel _ (by decide : 0<2)] using tail
    · simp only [List.length_cons,address,Int.toNat_one,digits]
      have rem : (1+2*address rest)%2=1 := by omega
      have div : (1+2*address rest)/2=address rest := by omega
      rw [rem,div,tail]
      rfl

def scan {A : Type*} (f : ℕ → Option A) (first : ℕ) : ℕ → Option A
  | 0 => none
  | n+1 =>
    match f first with
    | some a => some a
    | none => scan f (first+1) n

theorem scan_empty {A : Type*} (f : ℕ → Option A) (first n : ℕ) :
    scan f first n=none ↔ ∀ i, first ≤ i → i<first+n → f i=none := by
  induction n generalizing first with
  | zero => simp only [scan,true_iff,Nat.add_zero]; intro i a b; omega
  | succ n ih =>
    cases e : f first with
    | none =>
      simp only [scan,e,ih]
      constructor
      · intro hh i a b
        rcases eq_or_lt_of_le a with rfl|a
        · exact e
        · exact hh i (by omega) (by omega)
      · intro hh i a b
        exact hh i (by omega) (by omega)
    | some a =>
      simp only [scan,e,Option.some_ne_none,false_iff]
      intro h
      have bad := h first le_rfl (by omega)
      rw [e] at bad
      cases bad

theorem scan_returns {A : Type*} (f : ℕ → Option A) (first n : ℕ) (a : A)
    (actual : scan f first n=some a) :
    ∃ i, first ≤ i ∧ i<first+n ∧ f i=some a := by
  induction n generalizing first with
  | zero => cases actual
  | succ n ih =>
    cases e : f first with
    | none =>
      obtain ⟨i,lo,hi,eq⟩ := ih (first+1) (by simpa only [scan,e] using actual)
      exact ⟨i,by omega,by omega,eq⟩
    | some x =>
      have same := Option.some.inj (show some x=some a by simpa only [scan,e] using actual)
      exact ⟨first,le_rfl,by omega,e.trans (congrArg some same)⟩

def triples {A : Type*} (d : ℕ) (test : List ℤ→List ℤ→List ℤ→Option A) : Option A :=
  scan (fun a=>scan (fun y=>scan (fun b=>test (digits d a) (digits d y) (digits d b)) 0 (2^d))
    0 (2^d)) 0 (2^d)

theorem triples_occurs {A : Type*} (d : ℕ) (test : List ℤ→List ℤ→List ℤ→Option A)
    {a y b : List ℤ} (ha : a.length=d) (hy : y.length=d) (hb : b.length=d)
    (ba : ∀ x∈a,x=0 ∨ x=1) (by' : ∀ x∈y,x=0 ∨ x=1) (bb : ∀ x∈b,x=0 ∨ x=1)
    {out : A} (good : test a y b=some out) : (triples d test).isSome := by
  have ar : address a<2^d := ha ▸ address_range a ba
  have yr : address y<2^d := hy ▸ address_range y by'
  have br : address b<2^d := hb ▸ address_range b bb
  have ad : digits d (address a)=a := ha ▸ digits_address a ba
  have yd : digits d (address y)=y := hy ▸ digits_address y by'
  have bd : digits d (address b)=b := hb ▸ digits_address b bb
  by_contra no
  have empty : triples d test=none := by
    cases result : triples d test with
    | none => rfl
    | some a => exact False.elim (no (by simp [result]))
  unfold triples at empty
  have x := (scan_empty _ _ _).mp empty (address a) (Nat.zero_le _) (by simpa using ar)
  have z := (scan_empty _ _ _).mp x (address y) (Nat.zero_le _) (by simpa using yr)
  have bad := (scan_empty _ _ _).mp z (address b) (Nat.zero_le _) (by simpa using br)
  rw [ad,yd,bd,good] at bad
  cases bad

theorem triples_returns {A : Type*} (d : ℕ) (test : List ℤ→List ℤ→List ℤ→Option A)
    {out : A} (h : triples d test=some out) :
    ∃ a y b : ℕ, a<2^d ∧ y<2^d ∧ b<2^d ∧ test (digits d a) (digits d y) (digits d b)=some out := by
  unfold triples at h
  obtain ⟨a,_,ha,eq⟩ := scan_returns _ _ _ _ h
  obtain ⟨y,_,hy,ey⟩ := scan_returns _ _ _ _ eq
  obtain ⟨b,_,hb,ret⟩ := scan_returns _ _ _ _ ey
  exact ⟨a,y,b,by simpa using ha,by simpa using hy,by simpa using hb,ret⟩

end PublicSquareSeedCounter
set_option linter.hashCommand false in
#print axioms PublicSquareSeedCounter.triples_occurs
