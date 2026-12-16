module

public import NativeLiteralPrimeTest
public import Mathlib.Data.Nat.Size
public import PublicCanonicalFactor

@[expose] public section

/-! Astra 6.2. The recursive factorisation driver checks every proposed
divisor and runs the literal bounded Euler--Jacobi test at each node.
The index list records the order of recursive calls. -/
namespace VerifiedFactorTree
open KalaiCompositeHalving (proper)

inductive Tree
  | leaf (p : ℕ)
  | node (left right : Tree)
  deriving Repr

namespace Tree
def primes : Tree → List ℕ
  | .leaf p => [p]
  | .node l r => l.primes++r.primes

def input : Tree → ℕ
  | .leaf p => p
  | .node l r => l.input*r.input

def nodes : Tree → ℕ
  | .leaf _ => 1
  | .node l r => l.nodes+r.nodes+1

theorem product (t : Tree) : t.primes.prod=t.input := by
  induction t with
  | leaf p => simp [primes,input]
  | node l r hl hr => simp [primes,input,hl,hr,List.prod_append]

theorem calls (t : Tree) : t.nodes+1=2*t.primes.length := by
  induction t with
  | leaf p => rfl
  | node l r hl hr => simp only [primes,nodes,List.length_append];omega

theorem atLeast (t : Tree) (ok : ∀p∈t.primes,p.Prime) : 2^t.primes.length≤t.input := by
  induction t with
  | leaf p => simpa [primes,input] using (ok p (by simp [primes])).two_le
  | node l r hl hr =>
    simp only [primes,List.mem_append] at ok
    simpa only [primes,input,List.length_append,pow_add] using
      Nat.mul_le_mul (hl (fun p hp=>ok p (Or.inl hp))) (hr (fun p hp=>ok p (Or.inr hp)))

theorem bounded (t : Tree) (ok : ∀p∈t.primes,p.Prime) :
    t.primes.length<t.input.size ∧ t.nodes+1≤2*t.input.size := by
  have h := Nat.lt_size.mpr (atLeast t ok)
  exact ⟨h,by rw [calls];omega⟩
end Tree

abbrev Request := List Bool→ℕ→Option ℕ

/-- Even a malformed splitter output is checked locally before it can
be fed to recursion. The private sign order is absorbed by check. -/
def certified (f : Request) (address : List Bool) (N : ℕ) : Option {d : ℕ // proper N d} :=
  if h : N=0 then none else
    letI : NeZero N := ⟨h⟩
    (f address N).bind (PublicCanonicalFactor.check (N:=N))

def descend (f : Request) : ℕ→List Bool→ℕ→Option Tree
  | 0,_,N => if NativeLiteralPrimeTest.test N then some (.leaf N) else none
  | t+1,path,N =>
    if NativeLiteralPrimeTest.test N then some (.leaf N) else do
      let d ← certified f path N
      let l ← descend f t (false::path) d.val
      let r ← descend f t (true::path) (N/d.val)
      return .node l r

def run (f : Request) (N : ℕ) := descend f N.size [] N

theorem child_bounds {N d : ℕ} (ok : proper N d) :
    1<N/d ∧ d.size<N.size ∧ (N/d).size<N.size := by
  obtain ⟨g,ltN,div⟩ := ok
  let q:=N/d
  have prod : d*q=N := Nat.mul_div_cancel' div
  have qtwo : 1<q := by
    by_contra! le
    have mn := Nat.mul_le_mul_left d le
    rw [prod,Nat.mul_one] at mn
    omega
  have half (a b : ℕ) (ha : 1<a) (hb : 1<b) (eq : a*b=N) : a.size<N.size := by
    have h : a+a≤N := by simpa [←eq,Nat.mul_two] using Nat.mul_le_mul_left a (show 2≤b by omega)
    have ms := Nat.size_le_size h
    have bi : (a+a).size=a.size+1 := by
      simpa [Nat.shiftLeft_eq,Nat.mul_two] using Nat.size_shiftLeft (show a≠0 by omega) 1
    rw [bi] at ms
    omega
  exact ⟨qtwo,half d q g qtwo prod,half q d qtwo g ((Nat.mul_comm q d).trans prod)⟩

theorem sound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (f : Request)
    (fuel : ℕ) (path : List Bool) (N : ℕ) {t : Tree} (ret : descend f fuel path N=some t) :
    t.input=N ∧ ∀p∈t.primes,p.Prime := by
  have leaf (n : ℕ) (h : NativeLiteralPrimeTest.test n=true) :
      (Tree.leaf n).input=n ∧ ∀p∈(Tree.leaf n).primes,p.Prime := by
    simpa [Tree.primes,Tree.input] using (NativeLiteralPrimeTest.correct rh grh n).mp h
  induction fuel generalizing path N t with
  | zero =>
    cases e : NativeLiteralPrimeTest.test N with
    | false => simp [descend,e] at ret
    | true => simp [descend,e] at ret;exact ret ▸ leaf N e
  | succ k ih =>
    cases e : NativeLiteralPrimeTest.test N with
    | true => simp [descend,e] at ret;exact ret ▸ leaf N e
    | false =>
      cases v : certified f path N with
      | none => simp [descend,e,v] at ret
      | some d =>
        cases l : descend f k (false::path) d.val with
        | none => simp [descend,e,v,l] at ret
        | some a =>
          cases r : descend f k (true::path) (N/d.val) with
          | none => simp [descend,e,v,l,r] at ret
          | some b =>
            simp [descend,e,v,l,r] at ret
            subst t
            obtain ⟨ea,pa⟩ := ih _ _ l
            obtain ⟨eb,pb⟩ := ih _ _ r
            refine ⟨?_,?_⟩
            · simp only [Tree.input,ea,eb,Nat.mul_div_cancel' d.property.2.2]
            · intro p mem
              exact (List.mem_append.mp mem).elim (pa p) (pb p)

theorem complete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (f : Request)
    (split : ∀ path N,1<N → ¬N.Prime → ∃ d,certified f path N=some d)
    (fuel : ℕ) (path : List Bool) (N : ℕ) (nontrivial : 1<N) (room : N.size≤fuel) :
    ∃ t,descend f fuel path N=some t := by
  induction fuel generalizing path N with
  | zero => have := Nat.size_pos.mpr (show 0<N by omega);omega
  | succ k ih =>
    cases e : NativeLiteralPrimeTest.test N with
    | true => exact ⟨Tree.leaf N,by simp [descend,e]⟩
    | false =>
      have composite : ¬N.Prime := fun p=>by have := (NativeLiteralPrimeTest.correct rh grh N).mpr p; simp [e] at this
      obtain ⟨d,out⟩ := split path N nontrivial composite
      obtain ⟨qt,lt,rt⟩ := child_bounds d.property
      obtain ⟨l,la⟩ := ih (false::path) d.val d.property.1 (by omega)
      obtain ⟨r,ra⟩ := ih (true::path) (N/d.val) qt (by omega)
      exact ⟨Tree.node l r,by simp [descend,e,out,la,ra]⟩
end VerifiedFactorTree
