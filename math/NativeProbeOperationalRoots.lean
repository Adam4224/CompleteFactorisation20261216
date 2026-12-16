module

public import NativeProbeLiteralTable
public import NativeProbeOrderedAssembly

@[expose] public section

/-! Astra 6.2. Natural execution order on reached root requests, with a
replaceable exact deterministic primality code. The physical tape output
agrees pointwise with the analyzed bounded sampler. -/
noncomputable section
namespace NativeProbeOperationalRoots

open NativeProbeLiteralProposal NativeProbeLazyRoots NativeProbeSplitCore
open NativeProbeSplitTree NativeProbeNodeRate NativeProbeOrderedAssembly
open NativeProbePrimeAddress NativeProbeOrderedRoots Polynomial SignedCertificates
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000

section Local
variable {p : ℕ} [Fact p.Prime]

def trial (g : R (p:=p)) (d : ℕ) (c : Rank d→Option (ZMod p)) :
    Option (Option (R (p:=p)×R (p:=p))) := do
  let lo ← c (.inr false)
  let hi ← c (.inr true)
  let tail ← seq (d-2) (fun i : Fin (d-2)=>if active g i then c (.inl i) else some 0)
  pure (NativeProbeNodeRate.trial g d (tail,(lo,hi)))

theorem trial_eq (g : R (p:=p)) (d : ℕ) (c : Rank d→Option (ZMod p)) :
    trial g d c=readTrial g d c := by
  unfold trial readTrial
  rw [seq_eq]

def node (g : R (p:=p)) (d : ℕ) :
    (attempts : ℕ) → ScalarNode p d attempts → Option (R (p:=p)×R (p:=p))
  | 0,_ => none
  | n+1,t =>
    match trial g d (t 0) with
    | none => none
    | some none => node g d n (fun j=>t j.succ)
    | some (some qr) => some qr

theorem node_eq (g : R (p:=p)) (d n : ℕ) (t : ScalarNode p d n) :
    node g d n t=readNode g d n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [node,readNode,trial_eq]
    cases readTrial g d (t 0) with
    | none => rfl
    | some v =>
      cases v with
      | none => exact ih (fun j=>t j.succ)
      | some _ => rfl

def tree (d n : ℕ) :
    (fuel : ℕ) → State p → ScalarTree p d n fuel → Option (List (ZMod p))
  | 0,⟨[],roots⟩,_ => some roots
  | 0,⟨_::_,_⟩,_ => none
  | _+1,⟨[],roots⟩,_ => some roots
  | fuel+1,⟨g::todo,roots⟩,t =>
    match node g d n (t 0) with
    | none => none
    | some (q,r) => tree d n fuel (push q (push r ⟨todo,roots⟩)) (fun i=>t i.succ)

theorem tree_eq (d n fuel : ℕ) (s : State p) (t : ScalarTree p d n fuel) :
    tree d n fuel s t=NativeProbeLazyRoots.run d n fuel s t := by
  induction fuel generalizing s with
  | zero =>
    rcases s with ⟨s,r⟩
    cases s <;> rfl
  | succ fuel ih =>
    rcases s with ⟨s,r⟩
    cases s with
    | nil => rfl
    | cons g gs =>
      simp only [tree,NativeProbeLazyRoots.run,node_eq]
      cases readNode g d n (t 0) with
      | none => rfl
      | some z =>
        rcases z with ⟨u,v⟩
        exact ih _ (fun i=>t i.succ)

end Local

variable (f : ℤ[X]) (x d b : ℕ)

def fieldRun (a : Choice x) (hp : (value a).Prime) (t : RootTape x d b) :
    Option (List (ZMod (value a))) :=
  letI : Fact (value a).Prime := ⟨hp⟩
  let g := normalize (reduced f (value a))
  tree d b d (push (linearStart g) empty) (read (wordSize x d) d b b d (root_width x d a) t)

theorem fieldRun_eq (a : Choice x) (hp : (value a).Prime) (H : Guard f x d) (t : RootTape x d b) :
    fieldRun f x d b a hp t=NativeProbeLiteralProposal.fieldRun f x d b a hp H t := by
  letI : Fact (value a).Prime := ⟨hp⟩
  apply tree_eq

def rootList (a : Choice x) (hp : (value a).Prime) (H : Guard f x d) (t : RootTape x d b) :
    Option (List (Probe f)) :=
  match eq : fieldRun f x d b a hp t with
  | none => none
  | some rs =>
    some (order (rs.pmap (fun r hr=>⟨value a,hp,r,hr⟩)
      (fieldRun_valid f x d b a hp H t ((fieldRun_eq f x d b a hp H t).symm.trans eq))))

theorem rootList_eq (a : Choice x) (hp : (value a).Prime) (H : Guard f x d) (t : RootTape x d b) :
    rootList f x d b a hp H t=NativeProbeLiteralProposal.rootList f x d b a hp H t := by
  have h := fieldRun_eq f x d b a hp H t
  unfold rootList NativeProbeLiteralProposal.rootList
  split <;> split
  · rfl
  · next ha rs hb =>
    exact False.elim (Option.some_ne_none _ (hb.symm.trans (h.symm.trans ha)))
  · next rs ha hb =>
    exact False.elim (Option.some_ne_none _ (ha.symm.trans (h.trans hb)))
  · next ra ha rb hb =>
    have eq : ra=rb := Option.some.inj (ha.symm.trans (h.trans hb))
    subst rb
    rfl

def withPrime (decidePrime : ℕ→Bool) (correct : ∀ n, decidePrime n=true ↔ n.Prime)
    (H : Guard f x d) (t : NativeProbeLiteralProposal.Tape x d b) : Option (Probe f) :=
  if hp : decidePrime (value t.1)=true then do
    let roots ← rootList f x d b t.1 ((correct _).mp hp) H t.2.2
    let i ← index x d b t.2.1
    roots[i.val]?
  else none

theorem withPrime_eq (decidePrime : ℕ→Bool) (correct : ∀ n, decidePrime n=true ↔ n.Prime)
    (H : Guard f x d) (t : NativeProbeLiteralProposal.Tape x d b) :
    withPrime f x d b decidePrime correct H t=actual f x d b H t := by
  unfold withPrime actual
  by_cases hp : (value t.1).Prime
  · simp only [dif_pos hp,dif_pos ((correct _).mpr hp),rootList_eq]
  · simp only [dif_neg hp,dif_neg (fun t=>hp ((correct _).mp t))]

end NativeProbeOperationalRoots
