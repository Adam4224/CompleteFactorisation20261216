module

public import BitProbeDenseNode
public import BitProbeDenseProposal

@[expose] public section

/-! The tree meter preserves node order, including the first failed
trial. Its estimate is uniform in the particular addresses read. -/
namespace BitProbeDenseForest
open BitProbeDenseTree (State push tree)
open BitProbeDenseArithmetic (Word monic monic_value start start_value)
open BitProbeDenseNode (Fits attemptCap)
open BitCantorDenseCoefficients (poly)
open NativeProbeLazyRoots (ScalarTree)
open BitProbeDenseProposal (reduced reduced_value fieldRun)
open NativeProbeLiteralProposal (Guard RootTape wordSize root_width)
open NativeProbePrimeAddress (Choice value)
open BitProbeDenseClock (normalizeRun normalize_bound normalization)
open BitProbeDenseFactor (initial initial_bound initial_value factorCap)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

variable {p : ℕ} [Fact p.Prime]

def Ready (s : State p) (n : ℕ) : Prop := ∀ g ∈ s.pending, Fits g n

theorem push_ready {g : Word (p:=p)} {s : State p} {n : ℕ} (h : Fits g n) (hs : Ready s n) :
    Ready (push g s) n := by
  unfold push
  split
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · exact h
    · exact hs a mem
  · exact hs

def stepFee (n : ℕ) := 64*(n+1)

def walk (d b n : ℕ) : (k : ℕ) → State p → ScalarTree p d b k → Option (List (ZMod p)) × ℕ
  | 0,⟨[],roots⟩,_ => (some roots,1)
  | 0,⟨_::_,_⟩,_ => (none,1)
  | _+1,⟨[],roots⟩,_ => (some roots,1)
  | k+1,⟨g::todo,roots⟩,t =>
    let q := BitProbeDenseNode.run g d b n b (t 0)
    match q.1 with
    | none => (none,q.2+stepFee n)
    | some (l,r) =>
      let t' := walk d b n k (push l (push r ⟨todo,roots⟩)) (fun i => t i.succ)
      (t'.1,t'.2+(q.2+stepFee n))

theorem walk_value (d b n k : ℕ) (s : State p) (t : ScalarTree p d b k) :
    (walk d b n k s t).1 = tree d b k s t := by
  induction k generalizing s with
  | zero =>
    obtain ⟨l,_⟩ := s
    cases l <;> rfl
  | succ k ih =>
    obtain ⟨l,r⟩ := s
    cases l with
    | nil => rfl
    | cons g todo =>
      simp only [walk,tree,BitProbeDenseNode.value]
      cases BitProbeDenseTree.node g d b (t 0) with
      | none => rfl
      | some pair => exact ih _ (fun i => t i.succ)

def walkCap (d b n w k : ℕ) := 1+k*(1+b*attemptCap d b n w+stepFee n)

theorem walk_bound (d b n w k : ℕ) (s : State p) (t : ScalarTree p d b k)
    (hs : Ready s n) (hn : d+2 ≤ n) (hw : p.size ≤ w) :
    (walk d b n k s t).2 ≤ walkCap d b n w k := by
  induction k generalizing s with
  | zero =>
    obtain ⟨l,_⟩ := s
    cases l <;> simp [walk,walkCap]
  | succ k ih =>
    obtain ⟨l,r⟩ := s
    cases l with
    | nil => simp [walk,walkCap]
    | cons g todo =>
      have hg := hs g (List.mem_cons_self)
      have ready : Ready (⟨todo,r⟩ : State p) n := fun a ha => hs a (List.mem_cons_of_mem _ ha)
      have c := BitProbeDenseNode.bound g d b n w b (t 0) hg hn hw
      rw [walk,walkCap,Nat.succ_mul k,←Nat.add_assoc 1]
      dsimp only
      cases h : (BitProbeDenseNode.run g d b n b (t 0)).1 with
      | none => dsimp only; omega
      | some pair =>
        obtain ⟨l,r'⟩ := pair
        have hh := BitProbeDenseNode.children g d b n b (t 0) hg h
        exact Nat.add_le_add (ih _ (fun i => t i.succ) (push_ready hh.1 (push_ready hh.2 ready)))
          (Nat.add_le_add_right c _)

def fieldCap (d b n w : ℕ) :=
  32*(n+1)+normalization n w+factorCap n w+stepFee n+walkCap d b n w d

def field {α : ℕ} (F : FieldIncidences.Form α) (x d b n : ℕ) (a : Choice x)
    (hp : (value a).Prime) (t : RootTape x d b) : Option (List (ZMod (value a))) × ℕ :=
  letI : Fact (value a).Prime := ⟨hp⟩
  let g := normalizeRun (reduced F (value a))
  let q := initial g.1
  let result := walk d b n d (push q.1 ⟨[],[]⟩)
    (NativeProbeLazyRoots.read (wordSize x d) d b b d (root_width x d a) t)
  (result.1,32*(α+2)+g.2+q.2+stepFee n+result.2)

theorem field_value {α : ℕ} (F : FieldIncidences.Form α) (x d b n : ℕ) (a : Choice x)
    (hp : (value a).Prime) (t : RootTape x d b) :
    (field F x d b n a hp t).1 = fieldRun F x d b a hp t := by
  let _ : Fact (value a).Prime := ⟨hp⟩
  simp only [field,walk_value,initial_value,BitProbeDenseClock.normalize_value,fieldRun]

theorem field_bound {α : ℕ} (F : FieldIncidences.Form α) (x d b n w : ℕ) (a : Choice x)
    (hp : (value a).Prime) (t : RootTape x d b) (H : Guard (NativeSampledPolynomial.ofForm F) x d)
    (hf : α+1 ≤ n) (hn : d+2 ≤ n) (hw : (value a).size ≤ w) :
    (field F x d b n a hp t).2 ≤ fieldCap d b n w := by
  let _ : Fact (value a).Prime := ⟨hp⟩
  let f := reduced F (value a)
  have lf : f.length ≤ n := by
    simpa only [f,reduced,BitCantorDenseCoefficients.fromFn,List.length_ofFn] using hf
  have hg : (poly (monic f)).Monic := by
    rw [monic_value,reduced_value]
    exact Polynomial.monic_normalize (H.good a)
  have lg := (BitProbeDenseLengths.monic_length f).trans lf
  have ls : Fits (start (monic f)) n := by
    refine ⟨?_,(BitProbeDenseLengths.start_length_monic _ hg).trans lg⟩
    rw [start_value]
    exact NativeProbeSplitCore.start_linear _ hg
  have ready := push_ready (s:=⟨[],[]⟩) ls (by simp [Ready])
  simp only [field,initial_value,BitProbeDenseClock.normalize_value,fieldCap]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 32 (by omega)) (normalize_bound f n w lf hw))
    (initial_bound _ n w hg lg (by omega) hw)) _) (walk_bound d b n w d _ _ ready hn hw)

end BitProbeDenseForest
