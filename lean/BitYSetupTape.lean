module

public import BitYSetupFields
public import BitYPreCoeff

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open BitXCode (index)
namespace Field
open BitYFeasible BitYPre
open BitYMetadata (Signed)
open MainParentChildIncidences (tapeForm)
namespace Guard

def tree (xs : List (Option ℤ)) := packList (xs.map (maybe integer))

theorem tree_exact {xs : List (Option ℤ)} {v : T} (h : RL (RO RI) xs v) : v=tree xs := by
  induction xs generalizing v with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨u,w,rfl,hx,hw⟩ := h
    rw [ih hw]
    cases x with
    | none => change u=.nil at hx; subst u; rfl
    | some a => obtain ⟨_,rfl,rfl⟩ := hx; rfl

def read (xs : List (Option ℤ)) (i : ℕ) := xs[i]?.join.getD 0

theorem drop_eq (xs : List (Option ℤ)) (i : ℕ) :
    (T.right^[i] (tree xs)).left = maybe integer xs[i]?.join := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => exact ih []
    | cons a xs => exact ih xs

def missingBody : T := .branch .arg (.literal (.bit false))
  (.branch (.fst .arg) (.literal (.bit true)) (.app .self (.snd .arg)))

theorem missing_count (xs : List (Option ℤ)) (ρ : T) :
    Within missingBody (.pair (tree xs) (.pair missingBody ρ))
      (.bit (decide (none∈xs))) (xs.length*15+4) := by
  induction xs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by decide)
  | cons a xs ih =>
    cases a with
    | none =>
      rw [decide_eq_true (by simp),List.length_cons]
      exact (Within.yes Within.arg (Within.no Within.arg.left .literal)).mono (by omega)
    | some a =>
      simp only [List.mem_cons,reduceCtorEq,false_or,List.length_cons]
      exact (Within.yes Within.arg (Within.yes Within.arg.left
        (Within.app .self Within.arg.right ih))).mono (by omega)

structure Input where
  N : ℕ
  n : ℕ
  Q : ℕ
  r : ℕ
  f : Form (n+2)
  v : T
  xs : List (Option ℤ)
  K : ℕ
  B : ℕ
  pos : 0<N
  cost : ∀ j, Call v (num j.val) (integer (f j)) K
  base : ∀ j, (f j).natAbs.size ≤ B
  tape : ∀ i, (read xs i).natAbs.size ≤ B

def input (s : Input) := T.pair (num s.N) (.pair (num s.n)
  (.pair (num s.Q) (.pair (num s.r) (.pair s.v (tree s.xs)))))
def weight (s : Input) := s.N.size+s.n+s.Q.size+s.r.size+s.xs.length+s.K+s.B
def count (s : Input) := s.n+2+1
def F (s : Input) := tapeForm s.Q s.r s.f s.xs

theorem fast_input : Fast input weight (fun s => .pair (num s.N) (.pair (num s.n)
  (.pair (num s.Q) (.pair (num s.r) (.pair s.v (tree s.xs)))))) := Fast.input

theorem modN : Num input weight Input.N :=
  ⟨Small.scale.mono (by intro s; unfold weight; omega),fast_input.left⟩
theorem small_n : Small weight Input.n := Small.scale.mono (by intro s; unfold weight; omega)
theorem arg_n : Num input weight Input.n := Num.of_small small_n fast_input.right.left
theorem arg_Q : Num input weight Input.Q :=
  ⟨Small.scale.mono (by intro s; unfold weight; omega),fast_input.right.right.left⟩
theorem arg_r : Num input weight Input.r :=
  ⟨Small.scale.mono (by intro s; unfold weight; omega),fast_input.right.right.right.left⟩
theorem small : Small weight count := (small_n.add (.const 2)).add (.const 1)
theorem size : Num input weight count := (arg_n.add (.const 2)).add (.const 1)
theorem missing : Fast input weight (fun s => .bit (decide (none∈s.xs))) := by
  obtain ⟨p,_,hp,e⟩ := fast_input.right.right.right.right.right
  have b : Small weight (fun s => s.xs.length) := Small.scale.mono (by intro s; unfold weight; omega)
  exact ⟨.app (.lam missingBody) p,_,(((Small.const 1).add hp).add
    ((b.mul (.const 15)).add (.const 4))).add (.const 1),fun s c =>
    Within.app .lam (e s c) (missing_count s.xs _)⟩

variable {U : Type} {e : U → T} {i : U → ℕ}
  (r : U → Input) (b : Fast e (fun u => weight (r u)) (fun u => input (r u)))

include b
theorem draw (j : Num e (fun u => weight (r u)) i) (hi : Small (fun u => weight (r u)) i) :
    Signed e (fun u => weight (r u)) (fun u => read (r u).xs (i u)) := by
  refine ⟨Small.scale.mono (fun u => ((r u).tape _).trans (by unfold weight; omega)),?_⟩
  have x := Fast.bind r b fast_input.right.right.right.right.right
  have z := fstFast (dropFast x j hi)
  simp only [drop_eq] at z
  obtain ⟨p,_,hp,a⟩ := z
  refine ⟨.branch p (.literal (integer 0)) (.fst p),_,(hp.add hp).add (.const 2),?_⟩
  intro u c
  have m := a u c
  dsimp only [read] at m ⊢
  cases h : (r u).xs[i u]?.join with
  | none => rw [h] at m; exact (Within.no m .literal).mono (by omega)
  | some t => rw [h] at m; exact (Within.yes m m.left).mono (by omega)

theorem base (j : ∀ u, Fin (count (r u)))
    (idx : Num e (fun u => weight (r u)) (fun u => (j u).val)) :
    Signed e (fun u => weight (r u)) (fun u => (r u).f (j u)) := by
  refine ⟨Small.scale.mono (fun u => ((r u).base _).trans (by unfold weight; omega)),?_⟩
  obtain ⟨p,_,hp,hp'⟩ := Fast.bind r b fast_input.right.right.right.right.left
  obtain ⟨q,_,hq,hq'⟩ := idx.fast
  have k : Small (fun u => weight (r u)) (fun u => (r u).K) :=
    Small.scale.mono (by intro u; unfold weight; omega)
  exact ⟨.app p q,_,((hp.add hq).add k).add (.const 1),
    fun u c => ((r u).cost (j u)).run (hp' u c) (hq' u c)⟩

end Guard
end Field
end
end BitYSetup
#print axioms BitYSetup.Field.Guard.draw
