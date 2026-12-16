module

public import BitYSparseChildren

@[expose] public section

/-! Only committed child words appear in a returned source point.
Restoring a parent label adds one pair to the head atom. -/
namespace BitYSparse
open SmallFactorStreamedTrials (Input ret thenRead transform)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open BitFlagScan (atom pair walk)
open FifthPrintedGateWiring (Report)
open FifthRecursiveSourceTransaction (Result)
open BitPrivatePointInput (afterAlg afterRat run)
open AuxiliaryExecutedFrame (Mode)
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

variable {N : ℕ}

def Fresh (p w : ℕ) (z : Outcome N Word) : Prop :=
  Holds (fun xs=>∃ a tail,xs=a::tail ∧ a.parent=p ∧ wordBits xs≤w) z

theorem Fresh.short {p w : ℕ} {z : Outcome N Word} (h : Fresh p w z) : Short w z := by
  cases z with
  | failed | factor => trivial
  | row xs => obtain ⟨_,_,_,_,le⟩ := h; exact le

theorem restore_alg (p : ℕ) (a : Atom) (tail : Word) :
    wordBits ({a with algebraic:=(p,1)::a.algebraic}::tail) ≤ wordBits (a::tail)+p.size+5 := by
  simp only [wordBits,walk,atom,pair,BitFlagScan.join,BitFlagScan.read]
  have : Nat.size 1=1 := by decide
  omega

theorem restore_rat (p : ℕ) (a : Atom) (tail : Word) :
    wordBits ({a with rational:=(p,1)::a.rational}::tail) ≤ wordBits (a::tail)+p.size+5 := by
  simp only [wordBits,walk,atom,pair,BitFlagScan.join,BitFlagScan.read]
  have : Nat.size 1=1 := by decide
  omega

theorem Fresh.internal {p w : ℕ} {z : Outcome N Word} (h : Fresh p w z) :
    Short (w+p.size+5) (ReachedInternalLiveDraft.restore z) := by
  cases z with
  | failed | factor => trivial
  | row xs =>
    obtain ⟨a,t,rfl,rfl,le⟩ := h
    exact (restore_alg _ a t).trans (Nat.add_le_add_right (Nat.add_le_add_right le _) _)

theorem Short.auxiliary {w : ℕ} {z : Outcome N Word} (h : Short w z) (m : Mode) :
    Short (w+m.prime.size+5) (AuxiliaryExecutedFrame.restore m z) := by
  cases z with
  | failed | factor => trivial
  | row xs =>
    change wordBits xs≤w at h
    cases xs with
    | nil => exact h.trans (by omega : w≤w+m.prime.size+5)
    | cons a t =>
      cases m with
      | source p => exact (restore_rat p a t).trans (Nat.add_le_add_right (Nat.add_le_add_right h _) _)
      | internal q s => exact (restore_alg q a t).trans (Nat.add_le_add_right (Nat.add_le_add_right h _) _)

theorem atom_price {b : ℕ} (p : ℕ) (v : ℕ×ℕ) (rat alg : Report)
    (hv : v.1.size≤b ∧ v.2.size≤b) (hr : GoodReport b rat) (ha : GoodReport b alg) :
    (atom ⟨p,v,rat.factors,alg.factors⟩).bits ≤ atomBits b := by
  have pt := pair_bound hv.1 hv.2
  have r := FactorRoom.price hr
  have a := FactorRoom.price ha
  simp only [atom,BitFlagScan.join,atomBits]
  omega

theorem point_bound {p y Y x z b w : ℕ} {v : ℕ×ℕ} {rat alg : Input Report}
    {descend : Report→Input (Outcome N (List Word))}
    (hv : v.1.size≤b ∧ v.2.size≤b)
    (hr : Yields rat (GoodReport b)) (ha : Yields alg (GoodReport b))
    (hc : ∀ r,Yields (descend r) (Committed w)) :
    Yields (run N p y Y x z v rat alg descend)
      (fun r=>Fresh p (atomBits b+w+1) r.outcome) := by
  unfold run
  split
  case isFalse => exact Yields.pure trivial
  refine Yields.bind hr ?_
  intro r goodR
  unfold afterRat
  split
  · exact Yields.pure trivial
  split
  case isFalse => exact Yields.pure trivial
  refine Yields.bind ha ?_
  intro a goodA
  unfold afterAlg
  split
  · exact Yields.pure trivial
  split
  case isFalse => exact Yields.pure trivial
  refine Yields.map (hc a) ?_
  intro out valid
  cases out with
  | failed | factor => trivial
  | row ws =>
    change wordBits ws.flatten ≤ w at valid
    refine ⟨⟨p,v,r.factors,a.factors⟩,ws.flatten,rfl,rfl,?_⟩
    exact Nat.add_le_add_right (Nat.add_le_add (atom_price p v r a hv goodR goodA) valid) 1

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.point_bound
