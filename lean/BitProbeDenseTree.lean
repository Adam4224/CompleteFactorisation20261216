module

public import BitProbeDenseArithmetic

@[expose] public section

/-! Astra 6.2. Each probe root request uses its reached dense factor.
The old decision order and coefficient addresses are preserved. -/
namespace BitProbeDenseTree

open Polynomial
open NativeProbeLazyRoots (Rank ScalarNode ScalarTree)
open NativeProbeNodeRate (Attempt tailPolynomial)
open BitCantorDenseCoefficients (poly fromFn from_fn)
open BitCantorDenseDegree (degree_eq)
open BitProbeDenseArithmetic (Word split split_value)
open scoped Polynomial BigOperators
set_option maxHeartbeats 5800000
set_option maxRecDepth 19500

variable {p : ℕ} [Fact p.Prime]

def coefficients (g : Word (p:=p)) (d : ℕ) (t : Attempt p d) : Word (p:=p) :=
  t.2.1::t.2.2::fromFn (fun i : Fin (d-2)=>if i.val+2<BitCantorDenseDegree.degree g then t.1 i else 0)

theorem coefficients_value (g : Word (p:=p)) (d : ℕ) (t : Attempt p d) :
    poly (coefficients g d t)=NativeProbeNodeRate.polynomial (poly g) d t := by
  let tail := fun i : Fin (d-2)=>if i.val+2<(poly g).natDegree then t.1 i else 0
  have shift : X*(X*CoefficientFibres.pack tail)=tailPolynomial (poly g) d t.1 := by
    rw [CoefficientFibres.pack,Finset.mul_sum,Finset.mul_sum,tailPolynomial]
    apply Finset.sum_congr rfl
    intro i _
    by_cases active : i.val+2<(poly g).natDegree
    · simp only [tail,if_pos active,X_mul_monomial]
    · simp only [tail,if_neg active,monomial_zero_right,mul_zero]
  simp only [coefficients,poly,from_fn,degree_eq,NativeProbeNodeRate.polynomial]
  change C t.2.1+X*(C t.2.2+X*CoefficientFibres.pack tail)=_
  rw [←shift]
  ring

noncomputable def pairImage (qr : Word (p:=p)×Word (p:=p)) := (poly qr.1,poly qr.2)

def trial (g : Word (p:=p)) (d : ℕ) (c : Rank d→Option (ZMod p)) :
    Option (Option (Word (p:=p)×Word (p:=p))) := do
  let lo ← c (.inr false)
  let hi ← c (.inr true)
  let tail ← NativeProbeOrderedAssembly.seq (d-2) (fun i : Fin (d-2)=>
    if i.val+2<BitCantorDenseDegree.degree g then c (.inl i) else some 0)
  pure (split g (coefficients g d (tail,(lo,hi))))

theorem trial_value (g : Word (p:=p)) (d : ℕ) (c : Rank d→Option (ZMod p)) :
    (trial g d c).map (Option.map pairImage)=NativeProbeOperationalRoots.trial (poly g) d c := by
  classical
  have sameInput : (fun i : Fin (d-2)=>if i.val+2<BitCantorDenseDegree.degree g then c (.inl i) else some 0)=
      (fun i : Fin (d-2)=>if NativeProbeLazyRoots.active (poly g) i then c (.inl i) else some 0) := by
    funext i
    have test : i.val+2<BitCantorDenseDegree.degree g ↔ NativeProbeLazyRoots.active (poly g) i := by
      rw [degree_eq,NativeProbeLazyRoots.active]
    by_cases good : i.val+2<BitCantorDenseDegree.degree g
    · simp only [if_pos good,if_pos (test.mp good)]
    · simp only [if_neg good,if_neg (fun h=>good (test.mpr h))]
  unfold trial NativeProbeOperationalRoots.trial
  rw [sameInput]
  cases c (.inr false) with
  | none => rfl
  | some lo =>
    cases c (.inr true) with
    | none => rfl
    | some hi =>
      cases NativeProbeOrderedAssembly.seq (d-2) (fun i : Fin (d-2)=>
          if NativeProbeLazyRoots.active (poly g) i then c (.inl i) else some 0) with
      | none => rfl
      | some tail =>
        change some ((split g (coefficients g d (tail,(lo,hi)))).map pairImage)=
          some (NativeProbeNodeRate.trial (poly g) d (tail,(lo,hi)))
        have factors := split_value g (coefficients g d (tail,(lo,hi)))
        rw [coefficients_value] at factors
        exact congrArg some factors

def node (g : Word (p:=p)) (d : ℕ) :
    (attempts : ℕ) → ScalarNode p d attempts → Option (Word (p:=p)×Word (p:=p))
  | 0,_=>none
  | attempts+1,t=>match trial g d (t 0) with
    | none=>none
    | some none=>node g d attempts (fun j=>t j.succ)
    | some (some qr)=>some qr

theorem node_value (g : Word (p:=p)) (d attempts : ℕ) (t : ScalarNode p d attempts) :
    (node g d attempts t).map pairImage=NativeProbeOperationalRoots.node (poly g) d attempts t := by
  induction attempts with
  | zero => rfl
  | succ attempts ih =>
    rw [node,NativeProbeOperationalRoots.node,←trial_value]
    cases trial g d (t 0) with
    | none => rfl
    | some result =>
      cases result with
      | none => exact ih (fun j=>t j.succ)
      | some qr => rfl

structure State (p : ℕ) where
  pending : List (Word (p:=p))
  found : List (ZMod p)

noncomputable def image (s : State p) : NativeProbeSplitTree.State p :=
  ⟨s.pending.map poly,s.found⟩

def leaf (g : Word (p:=p)) : List (ZMod p) :=
  if BitCantorDenseDegree.degree g=1 then [-(BitCantorDenseCoefficients.coeff g 0)] else []

theorem leaf_value (g : Word (p:=p)) : leaf g=NativeProbeNodeRate.leaf (poly g) := by
  simp only [leaf,degree_eq,BitCantorDenseCoefficients.coeff_eq,NativeProbeNodeRate.leaf]

def push (g : Word (p:=p)) (s : State p) : State p :=
  if 2≤BitCantorDenseDegree.degree g then ⟨g::s.pending,s.found⟩ else ⟨s.pending,leaf g++s.found⟩

theorem push_value (g : Word (p:=p)) (s : State p) :
    image (push g s)=NativeProbeSplitTree.push (poly g) (image s) := by
  simp only [push,NativeProbeSplitTree.push,degree_eq]
  split
  · rfl
  · simp only [image,leaf_value]

def tree (d attempts : ℕ) :
    (fuel : ℕ) → State p → ScalarTree p d attempts fuel → Option (List (ZMod p))
  | 0,⟨[],roots⟩,_=>some roots
  | 0,⟨_::_,_⟩,_=>none
  | _+1,⟨[],roots⟩,_=>some roots
  | fuel+1,⟨g::todo,roots⟩,t=>
    match node g d attempts (t 0) with
    | none=>none
    | some (q,r)=>tree d attempts fuel (push q (push r ⟨todo,roots⟩)) (fun i=>t i.succ)

theorem tree_value (d attempts fuel : ℕ) (s : State p) (t : ScalarTree p d attempts fuel) :
    tree d attempts fuel s t=NativeProbeOperationalRoots.tree d attempts fuel (image s) t := by
  induction fuel generalizing s with
  | zero =>
    obtain ⟨s,r⟩ := s
    cases s <;> rfl
  | succ fuel ih =>
    obtain ⟨s,r⟩ := s
    cases s with
    | nil => rfl
    | cons g todo =>
      simp only [tree,image,List.map_cons,NativeProbeOperationalRoots.tree,←node_value]
      cases node g d attempts (t 0) with
      | none => rfl
      | some qr =>
        obtain ⟨q,r'⟩ := qr
        change tree d attempts fuel (push q (push r' ⟨todo,r⟩)) (fun i=>t i.succ)=
          NativeProbeOperationalRoots.tree d attempts fuel
            (NativeProbeSplitTree.push (poly q) (NativeProbeSplitTree.push (poly r') (image ⟨todo,r⟩)))
            (fun i=>t i.succ)
        simpa only [push_value] using ih (push q (push r' ⟨todo,r⟩)) (fun i=>t i.succ)

end BitProbeDenseTree

set_option linter.hashCommand false in
#print axioms BitProbeDenseTree.tree_value
