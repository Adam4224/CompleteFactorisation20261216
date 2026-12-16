module

public import BitDirectJoinedPaidAttempt

@[expose] public section

/-! Localize a successful scan on the original input, with an
independent replacement suffix after each full packet. -/
namespace BitTape.PreHit
open SmallFactorStreamedTrials
open SmallFactorPreparation (power trialDivisor)
open SmallFactorBranch (Divisor)
open BitDirectJoinedPaidAttempt (pre)
open BitCantorBudgetedTrial (execute)
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 12000
variable {N k n : ℕ} {w t : List Bool}

open KalaiExactCoin (readWord Word encode read_word_encode)
variable {α β : Type}

theorem word_prefix {b : Word k} (h : readWord k w = some (b,t)) :
    w = encode k b ++ t := by
  induction k generalizing w with
  | zero =>
    simp only [readWord,Option.some.injEq] at h
    exact congrArg Prod.snd h
  | succ k ih =>
    cases w with
    | nil => simp [readWord] at h
    | cons x w =>
      cases e : readWord k w with
      | none => simp [readWord,e] at h
      | some v =>
        obtain ⟨b',u⟩ := v
        simp only [readWord,e,Option.map_some,Option.some.injEq] at h
        cases h
        rw [ih e]
        rfl

def Fixed (n : ℕ) (p : Input α) : Prop :=
  ∀ {w t : List Bool} {b : α},p w = some (b,t) →
    ∃ u : List Bool,u.length=n ∧ w=u++t ∧ ∀ v,p (u++v)=some (b,v)

theorem digit_fixed (k : ℕ) : Fixed k (digitInput k) := by
  intro w t b h
  cases e : readWord k w with
  | none => simp [digitInput,transform,thenRead,e] at h
  | some v =>
    obtain ⟨x,u⟩ := v
    simp only [digitInput,transform,thenRead,e,ret,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    refine ⟨encode k x,?_,word_prefix e,?_⟩
    · have m := KalaiExactCoin.read_word_length e
      rw [word_prefix e,List.length_append] at m
      omega
    · intro v
      simp [digitInput,transform,thenRead,ret,read_word_encode]

theorem tuple_fixed (k n : ℕ) : Fixed (n*k) (tuple (digitInput k) n) := by
  induction n with
  | zero =>
    intro w t b h
    simp only [tuple,ret,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨[],by simp,rfl,fun _=>rfl⟩
  | succ n ih =>
    intro w t b h
    cases e : digitInput k w with
    | none => simp [tuple,thenRead,e] at h
    | some v =>
      obtain ⟨x,u⟩ := v
      obtain ⟨a,ha,rfl,read⟩ := digit_fixed k e
      cases f : tuple (digitInput k) n u with
      | none => simp [tuple,thenRead,transform,e,f] at h
      | some v =>
        obtain ⟨y,z⟩ := v
        simp only [tuple,thenRead,transform,ret,e,f,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨c,hc,rfl,next⟩ := ih f
        refine ⟨a++c,by rw [List.length_append,ha,hc,Nat.succ_mul,Nat.add_comm],by simp,?_⟩
        intro t
        simp [List.append_assoc,tuple,thenRead,transform,ret,read,next]

theorem Fixed.drop {p : Input α} (fix : Fixed n p) {b : α} (h : p w = some (b,t)) :
    w.drop n=t := by
  obtain ⟨u,hu,rfl,_⟩ := fix h
  rw [←hu,List.drop_left]

theorem held {p : Input α} {test : α→Option β} {a : β} {b : Option β}
    (h : scan p test n (some a) w=some (b,t)) : b=some a := by
  induction n generalizing w with
  | zero => exact congrArg Prod.fst (Option.some.inj h.symm)
  | succ n ih =>
    cases e : p w with
    | none => simp [scan,thenRead,e] at h
    | some v =>
      obtain ⟨x,u⟩ := v
      simp only [scan,thenRead,e] at h
      exact ih h

theorem scan_hit {p : Input α} (fix : Fixed k p) {test : α→Option β} {a : β}
    (h : scan p test n none w=some (some a,t)) :
    ∃ i<n,∃ b u,p (w.drop (i*k))=some (b,u) ∧ test b=some a := by
  induction n generalizing w with
  | zero => simp [scan,ret] at h
  | succ n ih =>
    cases e : p w with
    | none => simp [scan,thenRead,e] at h
    | some v =>
      obtain ⟨x,u⟩ := v
      simp only [scan,thenRead,e] at h
      cases f : test x with
      | some y =>
        rw [f] at h
        exact ⟨0,by omega,x,u,by simpa using e,f.trans (held h).symm⟩
      | none =>
        rw [f] at h
        obtain ⟨i,hi,b,v,hb,ok⟩ := ih h
        refine ⟨i+1,by omega,b,v,?_,ok⟩
        rw [Nat.succ_mul,Nat.add_comm,←List.drop_drop,fix.drop e]
        exact hb

end BitTape.PreHit
#print axioms BitTape.PreHit.scan_hit
#print axioms BitTape.PreHit.tuple_fixed
