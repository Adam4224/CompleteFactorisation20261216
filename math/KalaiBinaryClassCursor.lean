module

public import KalaiCarriedFactors
public import KalaiNativePrimeClock
public import NativeLiteralPrimeTest
public import PrivateCompletedTape

@[expose] public section

/-! Astra 6.2. One forward binary cursor for a complete private draw.
Each rejected trial resumes at its returned suffix. The proof
parameters validating retained primes are erased. -/
namespace KalaiBinaryClassCursor
open KalaiClassLaw KalaiDyadicProposal KalaiFactoredBits KalaiAcceptedIdeal
open PrivateCanonicalProduct
abbrev Cursor (α : Type*) := List Bool → Option α × List Bool

def pureValue (x : α) : Cursor α := fun w=>(some x,w)
def reject : Cursor α := fun w=>(none,w)
def bind (p : Cursor α) (k : α→Cursor β) : Cursor β := fun w=>
  let r:=p w
  match r.1 with | some a=>k a r.2 | none=>(none,r.2)

def retry (p : Cursor α) : ℕ→Cursor α
  | 0 => reject
  | k+1 => fun w=>
    let r:=p w
    match r.1 with | some _=>r | none=>retry p k r.2

inductive Skipped (p : Cursor α) : ℕ → List Bool → List Bool → Prop
  | zero (w) : Skipped p 0 w w
  | succ {k w tail live} : p w=(none,tail) → Skipped p k tail live → Skipped p (k+1) w live

theorem first_return (p : Cursor α) (k : ℕ) (w : List Bool) (x : α) (tail : List Bool) :
    retry p k w=(some x,tail) ↔
      ∃ j<k,∃ live,Skipped p j w live ∧ p live=(some x,tail) := by
  induction k generalizing w with
  | zero => simp [retry,reject]
  | succ k ih =>
    constructor
    · intro seen
      cases r : p w with
      | mk a next =>
        cases a with
        | none =>
          obtain ⟨j,h,live,skipped,found⟩ := (ih next).mp (by simpa only [retry,r] using seen)
          exact ⟨j+1,by omega,live,.succ r skipped,found⟩
        | some y =>
          have eq : (some y,next)=(some x,tail) := by simpa only [retry,r] using seen
          exact ⟨0,by omega,w,.zero w,r.trans eq⟩
    · rintro ⟨j,h,live,skipped,found⟩
      cases skipped with
      | zero => simp [retry,found]
      | succ r skipped =>
        simp only [retry,r]
        exact (ih _).mpr ⟨_,by omega,live,skipped,found⟩

def index (m blocks : ℕ) : Cursor ℕ := fun bits=>
  let r:=readIndex m blocks bits
  (r.value,r.remaining)

def rectangles (K : ℕ) : List (ℕ×ℕ) := (List.range (K+1)).flatMap (fun i=>
  ((List.range (K+1)).filter (fun j=>decide (2*i+j≤K))).map (fun j=>(i,j)))

theorem legal {K i j : ℕ} : (i,j)∈rectangles K ↔ 2*i+j≤K := by
  simp only [rectangles,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨a,_,b,⟨_,h⟩,rfl,rfl⟩; exact h
  · intro h;exact ⟨i,by omega,j,⟨by omega,h⟩,rfl,rfl⟩

def label (K blocks : ℕ) : Cursor (ℕ×ℕ) :=
  let ls:=rectangles K
  bind (index ls.length blocks) (fun i bits=>(ls[i]?,bits))

structure FactorList where
  values : List ℕ
  valid : ∀p∈values,p.Prime

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

def factored (lo hi blocks steps : ℕ) : Cursor FactorList := fun bits=>
  let r:=KalaiNativePrimeClock.retain NativeLiteralPrimeTest.constant hi blocks steps bits
  match e : r.factors with
  | none=>(none,r.remaining)
  | some ps=>
    if lo≤ps.prod then
      let v : ∀p∈ps,p.Prime := by
        apply KalaiCarriedFactors.retained_primes (M:=hi) (blocks:=blocks) (t:=steps) (bits:=bits)
        have h:=congrArg Prod.fst (KalaiNativePrimeClock.retained_eq (NativeLiteralPrimeTest.correct rh grh) hi blocks steps bits)
        exact h.symm.trans e
      (some ⟨ps,v⟩,r.remaining)
    else (none,r.remaining)

structure Limits where
  blocks : ℕ
  chain : ℕ
  inner : ℕ
  trials : ℕ
  outer : ℕ

def rectangle (N K i j : ℕ) (L : Limits) : Cursor (Reduced N) :=
  bind (retry (factored rh grh (2^i) (bandUpper i) L.blocks L.chain) L.inner) fun d=>
  bind (retry (factored rh grh (2^j) (bandUpper j) L.blocks L.chain) L.inner) fun u=>
  bind (retry (factored rh grh 1 (2^(K-2*i-j)) L.blocks L.chain) L.inner) fun v=>
  bind (index (2^(i+1)) L.blocks) fun b=>
    if b+1≤d.values.prod then
      KalaiCarriedFactors.runFactored N d.values u.values v.values d.valid u.valid v.valid L.blocks L.trials
    else reject

def propose (N : ℕ) (L : Limits) : Cursor (Reduced N) :=
  let K:=Nat.clog 2 (cap N)
  bind (label K L.blocks) (fun ij=>rectangle rh grh N K ij.1 ij.2 L)

def accepted (N : ℕ) (L : Limits) := retry (propose rh grh N L) L.outer

def read (N : ℕ) (L : Limits) : Cursor PairCode :=
  bind (accepted rh grh N L) (fun x=>pureValue (PairCode.ofAccepted x))

private theorem cast_code {d e : ℤ} (h : d=e) (x : Accepted d) :
    PairCode.ofAccepted ((Equiv.cast (congrArg Accepted h)) x)=PairCode.ofAccepted x := by
  cases h
  rfl

/-- Every pair actually handed to the private reducer is its canonical
class representative. This applies to any input tape and remaining
suffix, including under finite local budgets. -/
theorem canonical {u v : ℕ} [Fact (2<u)] [Fact (2<v)] (L : Limits)
    (bits tail : List Bool) (out : PairCode)
    (seen : read rh grh (u*v) L bits=(some out,tail)) :
    ∃ x : Reduced (u*v),accepted rh grh (u*v) L bits=(some x,tail) ∧
      out=PairCode.ofAccepted (PrivateChronological.canonPair (KalaiCompositeRow.classEquiv x)) := by
  unfold read bind at seen
  cases e : accepted rh grh (u*v) L bits with
  | mk a rest =>
    cases a with
    | none => simp [e] at seen
    | some x =>
      simp only [e,pureValue,Prod.mk.injEq,Option.some.injEq] at seen
      obtain ⟨rfl,rfl⟩:=seen
      refine ⟨x,rfl,?_⟩
      rw [PrivateChronological.canonPair,Equiv.symm_apply_apply]
      exact (cast_code (show disc (u*v)=PrivateChronological.orderDisc u v by dsimp [disc,PrivateChronological.orderDisc];push_cast;ring) x).symm

end KalaiBinaryClassCursor
set_option linter.hashCommand false in
#print axioms KalaiBinaryClassCursor.canonical
