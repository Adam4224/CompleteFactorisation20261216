module

public import NativeProbeOrderedRoots
public import NativeProbeBinaryScalar

@[expose] public section

/-! Astra 6.2. The literal root finder evaluates only the reached
coefficient requests. Exhaustion of a reached request stops the proposal.
The full addressed tape is used only to compare with an exact uniform
coefficient tape; this does not read unreached words. -/
noncomputable section
namespace NativeProbeLazyRoots

open NativeProbeSplitCore NativeProbeSplitTree NativeProbeNodeRate
open NativeProbeRejectionTable Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

variable {p : ℕ} [Fact p.Prime]

abbrev Rank (d : ℕ) := Sum (Fin (d-2)) Bool
abbrev Address (d attempts fuel : ℕ) := Fin fuel × Fin attempts × Rank d
abbrev WordTape (w d attempts scalar fuel : ℕ) :=
  Address d attempts fuel → NativeProbeBinaryScalar.Tape w scalar
abbrev ScalarNode (p d attempts : ℕ) := Fin attempts→Rank d→Option (ZMod p)
abbrev ScalarTree (p d attempts fuel : ℕ) := Fin fuel→ScalarNode p d attempts

def pack (d : ℕ) (c : Rank d→ZMod p) : Attempt p d :=
  (fun i=>c (.inl i),(c (.inr false),c (.inr true)))

def unpack (d : ℕ) (c : Attempt p d) : Rank d→ZMod p :=
  Sum.elim c.1 (fun i=>if i then c.2.2 else c.2.1)

def packEquiv (d : ℕ) : (Rank d→ZMod p) ≃ Attempt p d where
  toFun := pack d
  invFun := unpack d
  left_inv c := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => cases i <;> rfl
  right_inv c := rfl

def read (w d attempts scalar fuel : ℕ) (hw : NativeProbeBinaryScalar.width p≤w)
    (t : WordTape w d attempts scalar fuel) : ScalarTree p d attempts fuel :=
  fun i j k=>(NativeProbeBinaryScalar.draw p w scalar hw (t (i,j,k))).map (fun x=>((x.val : ℕ) : ZMod p))

def active (g : R (p:=p)) (i : Fin (d-2)) := i.val+2<g.natDegree

def readTrial (g : R (p:=p)) (d : ℕ) (c : Rank d→Option (ZMod p)) :
    Option (Option (R (p:=p)×R (p:=p))) := do
  let lo ← c (.inr false)
  let hi ← c (.inr true)
  let tail ← assemble (fun i : Fin (d-2)=>if active g i then c (.inl i) else some 0)
  pure (trial g d (tail,(lo,hi)))

private theorem same_trial_of_same_active (g : R (p:=p)) (d : ℕ)
    (a b : Tail p d) (u v : ZMod p)
    (h : ∀ i,active g i→a i=b i) :
    trial g d (a,(u,v))=trial g d (b,(u,v)) := by
  unfold trial polynomial tailPolynomial
  congr 1
  apply congrArg (fun t=>C u + C v * X + t)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : active g i
  · simp only [active] at hi
    simp only [if_pos hi]
    rw [h i hi]
  · simp only [active] at hi
    simp only [if_neg hi]

theorem readTrial_sound (g : R (p:=p)) (d : ℕ) (c : Rank d→Option (ZMod p))
    (v : Rank d→ZMod p) (safe : ∀i a,c i=some a→v i=a)
    {q : Option (R (p:=p)×R (p:=p))} (eq : readTrial g d c=some q) :
    trial g d (pack d v)=q := by
  unfold readTrial at eq
  cases h₀ : c (.inr false) with
  | none => rw [h₀] at eq; cases eq
  | some c₀ =>
    cases h₁ : c (.inr true) with
    | none => rw [h₀,h₁] at eq; cases eq
    | some c₁ =>
      cases h₂ : assemble (fun i : Fin (d-2)=>if active g i then c (.inl i) else some 0) with
      | none => rw [h₀,h₁,h₂] at eq; cases eq
      | some t =>
        have he : trial g d (t,(c₀,c₁))=q := by
          rw [h₀,h₁,h₂] at eq
          exact Option.some.inj eq
        have same (i : Fin (d-2)) (a : active g i) : v (.inl i)=t i :=
          safe (.inl i) _ (by simpa only [if_pos a] using ((assemble_law _ _).mp h₂ i))
        unfold pack
        rw [safe (.inr false) _ h₀,safe (.inr true) _ h₁]
        exact (same_trial_of_same_active g d _ _ _ _ same).trans he

theorem readTrial_total (g : R (p:=p)) (d : ℕ) (c : Rank d→Option (ZMod p))
    (v : Rank d→ZMod p) (safe : ∀ i,c i=some (v i)) :
    readTrial g d c=some (trial g d (pack d v)) := by
  let tail : Tail p d := fun i=>if active g i then v (.inl i) else 0
  have all : assemble (fun i : Fin (d-2)=>if active g i then c (.inl i) else some 0)=some tail := by
    apply assemble_some
    intro i
    by_cases h : active g i <;> simp [h,tail,safe]
  have h₀ := safe (.inr false)
  have h₁ := safe (.inr true)
  unfold readTrial
  rw [h₀,h₁,all]
  exact congrArg some (same_trial_of_same_active g d _ _ _ _ (fun i h=>by simp [tail,h,pack]))

def readNode (g : R (p:=p)) (d : ℕ) :
    (attempts : ℕ)→ScalarNode p d attempts→Option (R (p:=p)×R (p:=p))
  | 0,_ => none
  | m+1,t =>
    match readTrial g d (t 0) with
    | none => none
    | some none => readNode g d m (fun j=>t j.succ)
    | some (some qr) => some qr

theorem readNode_sound (g : R (p:=p)) (d attempts : ℕ) (t : ScalarNode p d attempts)
    (v : Fin attempts→Rank d→ZMod p) (safe : ∀j i a,t j i=some a→v j i=a)
    {q : R (p:=p)×R (p:=p)} (eq : readNode g d attempts t=some q) :
    attemptNode g d attempts (fun i=>pack d (v i))=some q := by
  induction attempts with
  | zero => cases eq
  | succ m ih =>
    unfold readNode at eq
    cases ht : readTrial g d (t 0) with
    | none => rw [ht] at eq; cases eq
    | some x =>
      have xeq := readTrial_sound g d (t 0) (v 0) (safe 0) ht
      unfold attemptNode
      simp only [NativeProbeFirstSuccess.run,xeq]
      cases x with
      | none =>
        apply ih (fun j=>t j.succ) (fun j=>v j.succ) (fun j=>safe j.succ)
        rwa [ht] at eq
      | some qr =>
        rwa [ht] at eq

theorem readNode_total (g : R (p:=p)) (d attempts : ℕ) (t : ScalarNode p d attempts)
    (v : Fin attempts→Rank d→ZMod p) (safe : ∀j i,t j i=some (v j i)) :
    readNode g d attempts t=attemptNode g d attempts (fun i=>pack d (v i)) := by
  induction attempts with
  | zero => rfl
  | succ m ih =>
    simp only [readNode,readTrial_total g d _ _ (safe 0),attemptNode,NativeProbeFirstSuccess.run]
    cases trial g d (pack d (v 0)) with
    | none => exact ih (fun j=>t j.succ) (fun j=>v j.succ) (fun j=>safe j.succ)
    | some _ => rfl

def run (d attempts : ℕ) :
    (fuel : ℕ) → State p → ScalarTree p d attempts fuel → Option (List (ZMod p))
  | 0, ⟨[],found⟩, _ => some found
  | 0, ⟨_::_,_⟩, _ => none
  | _+1, ⟨[],found⟩, _ => some found
  | fuel+1, ⟨g::todo,found⟩, t =>
    match readNode g d attempts (t 0) with
    | none => none
    | some (q,r) => run d attempts fuel (push q (push r ⟨todo,found⟩)) (fun i=>t i.succ)

def exactTable (d fuel attempts : ℕ)
    (v : Address d attempts fuel→ZMod p) : NativeProbeSplitTree.Tape p d attempts fuel :=
  fun i j=>pack d (fun k=>v (i,j,k))

theorem run_sound (d attempts fuel : ℕ) (s : State p) (t : ScalarTree p d attempts fuel)
    (v : Address d attempts fuel→ZMod p) (safe : ∀i j k a,t i j k=some a→v (i,j,k)=a)
    {out : List (ZMod p)} (h : run d attempts fuel s t=some out) :
    NativeProbeSplitTree.run d attempts fuel s (exactTable d fuel attempts v)=some out := by
  induction fuel generalizing s with
  | zero =>
    obtain ⟨todo,rs⟩ := s
    cases todo <;> exact h
  | succ fuel ih =>
    obtain ⟨todo,rs⟩ := s
    cases todo with
    | nil => exact h
    | cons g gs =>
      simp only [run] at h
      cases hn : readNode g d attempts (t 0) with
      | none => rw [hn] at h; cases h
      | some qr =>
        obtain ⟨q,r⟩ := qr
        have node := readNode_sound g d attempts (t 0) (fun j k=>v (0,j,k)) (safe 0) hn
        change attemptNode g d attempts (exactTable d (fuel+1) attempts v 0)=some (q,r) at node
        simp only [NativeProbeSplitTree.run,node]
        rw [hn] at h
        exact ih _ (fun i=>t i.succ) (fun a=>v (a.1.succ,a.2)) (fun i=>safe i.succ) h

theorem run_total (d attempts fuel : ℕ) (s : State p) (t : ScalarTree p d attempts fuel)
    (v : Address d attempts fuel→ZMod p) (safe : ∀i j k,t i j k=some (v (i,j,k))) :
    run d attempts fuel s t=NativeProbeSplitTree.run d attempts fuel s (exactTable d fuel attempts v) := by
  induction fuel generalizing s with
  | zero =>
    obtain ⟨todo,rs⟩ := s
    cases todo <;> rfl
  | succ fuel ih =>
    obtain ⟨todo,rs⟩ := s
    cases todo with
    | nil => rfl
    | cons g gs =>
      have node := readNode_total g d attempts (t 0) (fun j k=>v (0,j,k)) (safe 0)
      change readNode g d attempts (t 0)=attemptNode g d attempts (exactTable d (fuel+1) attempts v 0) at node
      simp only [run,NativeProbeSplitTree.run,node]
      cases hn : attemptNode g d attempts (exactTable d (fuel+1) attempts v 0) with
      | none => rfl
      | some qr =>
        obtain ⟨q,r⟩ := qr
        exact ih _ (fun i=>t i.succ) (fun a=>v (a.1.succ,a.2)) (fun i=>safe i.succ)

def enumerate (g : R (p:=p)) (d attempts : ℕ) (t : ScalarTree p d attempts d) :
    Option (List (ZMod p)) :=
  run d attempts d (push (linearStart g) empty) t

theorem enumerate_sound (g : R (p:=p)) (gm : g.Monic) (d attempts : ℕ)
    (t : ScalarTree p d attempts d) {out : List (ZMod p)} (h : enumerate g d attempts t=some out) :
    (out : Multiset (ZMod p))=(linearStart g).roots := by
  let v (a : Address d attempts d) : ZMod p := (t a.1 a.2.1 a.2.2).getD 0
  have safe (i j k a) (h : t i j k=some a) : v (i,j,k)=a := by simp [v,h]
  have r := run_sound d attempts d _ t v safe h
  exact NativeProbeSplitTree.enumerate_sound g gm d attempts _ r

theorem enumerate_total (g : R (p:=p)) (d attempts : ℕ) (t : ScalarTree p d attempts d)
    (v : Address d attempts d→ZMod p) (safe : ∀i j k,t i j k=some (v (i,j,k))) :
    enumerate g d attempts t=NativeProbeSplitTree.enumerate g d attempts (exactTable d d attempts v) :=
  run_total d attempts d _ t v safe

end NativeProbeLazyRoots
