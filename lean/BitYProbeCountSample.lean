module

public import BitYProbeCountTabs
public import BitProbeDenseNode

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYCost BitYPre
open NativeProbeLazyRoots (Rank ScalarNode ScalarTree)
open NativeProbeOrderedAssembly (seq)
open BitCantorDenseCoefficients (Dense fromFn)
open BitCantorDenseDegree (degree)
open BitProbeDenseTree (coefficients)
open BitProbeDenseNode (sample)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem seq_get {α : Type} {d : ℕ} (c : Fin d → Option α) (f : Fin d → α)
    (h : seq d (S:=fun _ => α) c = some f) (i : Fin d) : c i = some (f i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [seq] at h
    cases lo : c 0 with
    | none => simp [lo] at h
    | some x =>
      cases tail : seq d (S:=fun _ => α) (fun j => c j.succ) with
      | none => simp [lo,tail] at h
      | some t =>
        simp only [lo,tail,Option.some.injEq] at h
        subst f
        cases i using Fin.cases with
        | zero => simpa using lo
        | succ j =>
          simpa only [Fin.cases_succ] using ih (fun j => c j.succ) t tail j

theorem tab_dense {p d : ℕ} (c : Fin d → ZMod p) :
    denseTree (fromFn c) = tab (fun i => residue p (c i)) := by
  induction d with
  | zero => simp only [fromFn,tab,List.ofFn_zero]; rfl
  | succ d ih =>
    simp only [fromFn,tab,List.ofFn_succ,denseTree,packList,List.foldr_cons]
    exact congrArg (T.pair _) (ih (fun i => c i.succ))

def scalarTree {p d : ℕ} (c : Rank d → Option (ZMod p)) :=
  T.pair (maybe (residue p) (c (.inr false))) (.pair (maybe (residue p) (c (.inr true)))
    (tab (fun i : Fin (d-2) => maybe (residue p) (c (.inl i)))))

def nodeTree {p d b : ℕ} (t : ScalarNode p d b) := tab (fun j => scalarTree (t j))
def forestTree {p d b k : ℕ} (t : ScalarTree p d b k) := tab (fun i => nodeTree (t i))

def needed {p d : ℕ} (v : ℕ) (c : Rank d → Option (ZMod p)) (i : Fin (d-2)) :=
  if i.val+2<v then c (.inl i) else some 0

theorem sample_eq {p d : ℕ} [Fact p.Prime] (g : Dense (ZMod p)) (c : Rank d → Option (ZMod p)) :
    maybe denseTree (sample g d c) =
      consSome (maybe (residue p) (c (.inr false))) (consSome (maybe (residue p) (c (.inr true)))
        ((List.ofFn fun i => maybe (residue p) (needed (degree g) c i)).foldr
          consSome (.pair .nil .nil))) := by
  rw [← seq_eq (residue p) (d-2) (needed (degree g) c)]
  unfold sample
  cases lo : c (.inr false) with
  | none => rfl
  | some x =>
    cases hi : c (.inr true) with
    | none => rfl
    | some y =>
      change maybe denseTree ((seq (d-2) (S:=fun _ => ZMod p) (needed (degree g) c)).bind
        (fun t => some (coefficients g d (t,x,y)))) = _
      cases q : seq (d-2) (S:=fun _ => ZMod p) (needed (degree g) c) with
      | none => rfl
      | some t =>
        have eq : (fun i : Fin (d-2) => if i.val+2<degree g then t i else (0:ZMod p)) = t := by
          funext i
          split
          · rfl
          · rename_i neg
            have := seq_get _ _ q i
            simp only [needed,ite_eq_right neg,Option.some.injEq] at this
            exact this
        simp only [Option.bind_some,maybe,coefficients,eq,consSome]
        rw [← tab_dense]
        rfl

variable {S : Type} {e : S → T} {w p d : S → ℕ}

theorem sample_run (hp : ∀ s, Fact (p s).Prime) (g : ∀ s, Dense (ZMod (p s)))
    (c : ∀ s, Rank (d s) → Option (ZMod (p s)))
    (degreeG : Num e w (fun s => degree (g s))) (count : Num e w d) (size : Small w d)
    (samples : Fast e w (fun s => scalarTree (c s))) :
    Fast e w (fun s => maybe denseTree (@sample (p s) (hp s) (g s) (d s) (c s))) := by
  let r := fun s => d s-2
  have small : Small w r := size.mono fun _ => Nat.sub_le _ _
  have base : Fast (rowIn e r) (fun u => w u.1)
      (fun u => .pair (e u.1) (num u.2.val)) := .input
  let id' := fun u : Index r => u.1
  have idx := Num.of_small ((small.pull id').mono (fun u => u.2.isLt.le)) base.right
  unfold scalarTree at samples
  have v := tabGet (Fast.bind id' base.left samples.right.right) (fun u => u.2)
    idx (small.pull id')
  have h := chooseBit (leBit (idx.add (.const 3)) (degreeG.bind id' base.left))
    v (.const (.pair .nil .nil))
  have lookup : Fast (rowIn e r) (fun u => w u.1)
      (fun u => maybe (residue (p u.1)) (needed (degree (g u.1)) (c u.1) u.2)) := by
    refine fastAgree h fun u => ?_
    simp only [needed,id',decide_eq_true_eq]
    by_cases pos : u.2.val+2 < degree (g u.1)
    · rw [ite_eq_left pos,ite_eq_left (show u.2.val+3 ≤ degree (g u.1) from pos)]
    · rw [ite_eq_right pos,ite_eq_right (show ¬u.2.val+3 ≤ degree (g u.1) from pos)]
      rw [maybe,residue_pos (hp u.1).out.pos,ZMod.val_zero,num_zero]
  have tail := foldRows (fun s i => maybe (residue (p s)) (needed (degree (g s)) (c s) i))
    (count.sub (.const 2)) small lookup consSome (.pair .nil .nil) someCons
  exact fastAgree (someCons samples.left (someCons samples.right.left tail)) fun s =>
    (@sample_eq (p s) (d s) (hp s) (g s) (c s)).symm

end BitYProbeCount
#print axioms BitYProbeCount.sample_run
