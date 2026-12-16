module

public import BitYSetupCalls

@[expose] public section

/-! Materialize field coefficients once after an accepted field guard.
The resulting closure reads from a plain vector in the evaluator's
tree language, with a bound independent of the incoming function. -/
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

open BitYFeasible

structure Field where
  n : ℕ
  f : FieldIncidences.Form (n+2)
  source : T
  K : ℕ
  call : ∀ j, Call source (num j.val) (integer (f j)) K

namespace Field

def input (s : Field) := T.pair (num s.n) s.source
def width (s : Field) := s.n+s.K
def table {n : ℕ} (F : FieldIncidences.Form (n+2)) := tab fun j => integer (F j)
def fetch := T.app (.lam nthBody) (.mk .arg .outer)
def fn {n : ℕ} (F : FieldIncidences.Form (n+2)) := T.pair fetch (table F)

theorem fast : Fast input width (fun s => table s.f) := by
  let d := fun s : Field => s.n+2+1
  have a : Small width Field.n := Small.scale.mono (fun s => Nat.le_add_right _ _)
  have b : Small width Field.K := Small.scale.mono (fun s => Nat.le_add_left _ _)
  have v : Fast input width (fun s => .pair (num s.n) s.source) := Fast.input
  have m := Num.of_small a v.left
  apply tabulate (fun s i => integer (s.f i)) ((m.add (.const 2)).add (.const 1))
    ((a.add (.const 2)).add (.const 1))
  refine ⟨.app (.snd (.fst .arg)) (.snd .arg),_,(b.pull (fun u : Index d => u.1)).add (.const 8),?_⟩
  intro u ρ
  exact ((u.1.call u.2).run Within.arg.left.right Within.arg.right).mono (by omega)

def build : T := .lam (BitYSeed.body fast)
def load (n f : T) := T.mk (.literal fetch) (.app build (.mk n f))
def price (n K : ℕ) := (n+K+2)^BitYSeed.exp fast+10

theorem counted {n i j K : ℕ} {f : FieldIncidences.Form (n+2)} {a b t ρ : T}
    (hn : Within a ρ (num n) i) (hf : Within b ρ t j)
    (cost : ∀ l, Call t (num l.val) (integer (f l)) K) :
    Within (load a b) ρ (fn f) (i+j+price n K) := by
  let s : Field := ⟨n,f,t,K,cost⟩
  refine (Within.literal.mk (Within.app .lam (hn.mk hf) (BitYSeed.priced fast s _))).mono ?_
  dsimp only [width,s,price]
  omega

theorem read {n : ℕ} (f : FieldIncidences.Form (n+2)) (j : Fin (n+2+1)) :
    Call (fn f) (num j.val) (integer (f j)) (access (n+3)+20) := by
  have rep {l : List ℤ} : RL RI l (packList (l.map integer)) := by
    induction l with
    | nil => rfl
    | cons a l ih => exact ⟨_,_,rfl,rfl,ih⟩
  have h : RL RI (List.ofFn f) (table f) := by
    simpa only [List.map_ofFn,Function.comp_def,table,tab] using (rep (l:=List.ofFn f))
  obtain ⟨v,e,hv⟩ := nth h j.val (by rw [List.length_ofFn]; exact j.isLt)
  rw [List.getElem_ofFn] at hv
  change v=integer (f j) at hv
  subst v
  have mon : access j.val ≤ access (n+3) := by
    unfold access
    exact Nat.mul_le_mul j.isLt.le (by have := Nat.size_le_size (show j.val≤n+3 from j.isLt.le); omega)
  exact Call.body ((Within.app .lam (Within.arg.mk Within.outer) (e _)).mono (by omega))

theorem value {n : ℕ} (f : FieldIncidences.Form (n+2)) :
    Arrow (RF (n+2+1)) (fun _ => RI) f (fn f) := by
  rintro j _ rfl
  exact ⟨_,(read f j).value,rfl⟩

theorem load_eval {n : ℕ} {f : FieldIncidences.Form (n+2)} {a b t ρ : T}
    (hn : Eval a ρ (num n)) (hf : Eval b ρ t)
    (h : Arrow (RF (n+2+1)) (fun _ => RI) f t) : Eval (load a b) ρ (fn f) := by
  obtain ⟨i,x⟩ := BitXHeap.Tree.counted hn
  obtain ⟨j,y⟩ := BitXHeap.Tree.counted hf
  obtain ⟨K,c⟩ := BitYMetadata.oracle h
  exact (counted (exact_cost x) (exact_cost y) c).value

end Field
end
end BitYSetup
#print axioms BitYSetup.Field.read
#print axioms BitYSetup.Field.counted
