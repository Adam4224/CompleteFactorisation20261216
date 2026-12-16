module

public import BitProbeDenseFactor
public import BitProbeDenseTree

@[expose] public section

/-! A reached node pays for at most two leading coefficients and d−2
optional tail coefficients per attempt. Both depleted scalar reads
and rejected cuts consume the current attempt. -/
namespace BitProbeDenseNode

open BitProbeDenseTree (coefficients trial node)
open BitProbeDenseArithmetic (Word split split_value)
open BitProbeDenseFactor (cut cut_value cut_bound cutCap)
open BitCantorDenseCoefficients (poly)
open NativeProbeSplitCore (Linear step_properties)
open NativeProbeLazyRoots (Rank ScalarNode)
open NativeProbeOrderedAssembly (seq)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000

variable {p : ℕ} [Fact p.Prime]

def Fits (g : Word (p:=p)) (n : ℕ) : Prop := Linear (poly g) ∧ g.length ≤ n

def sample (g : Word (p:=p)) (d : ℕ) (c : Rank d → Option (ZMod p)) :
    Option (Word (p:=p)) := do
  let lo ← c (.inr false)
  let hi ← c (.inr true)
  let tail ← seq (d-2) (fun i : Fin (d-2) =>
    if i.val+2<BitCantorDenseDegree.degree g then c (.inl i) else some 0)
  pure (coefficients g d (tail,(lo,hi)))

theorem sample_length (g : Word (p:=p)) (d : ℕ) (c : Rank d → Option (ZMod p))
    {a : Word (p:=p)} (h : sample g d c = some a) : a.length ≤ d+2 := by
  unfold sample at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨x,_,y,_,z,_,rfl⟩ := h
  simp only [coefficients,BitCantorDenseCoefficients.fromFn,List.length_cons,List.length_ofFn]
  omega

theorem trial_eq (g : Word (p:=p)) (d : ℕ) (c : Rank d → Option (ZMod p)) :
    trial g d c = (sample g d c).map (split g) := by
  simp only [trial,sample,Option.bind_eq_bind,Option.pure_def]
  cases c (.inr false) with
  | none => rfl
  | some x =>
    cases c (.inr true) with
    | none => rfl
    | some y =>
      cases seq (d-2) (fun i : Fin (d-2) =>
        if i.val+2<BitCantorDenseDegree.degree g then c (.inl i) else some (0 : ZMod p)) <;> rfl

def access (d b n : ℕ) := 64*(d+2)*(b+1)*(d+n+2)
def attemptCap (d b n w : ℕ) := access d b n+cutCap n w

def run (g : Word (p:=p)) (d b n : ℕ) : (k : ℕ) → ScalarNode p d k →
    Option (Word (p:=p) × Word (p:=p)) × ℕ
  | 0,_ => (none,1)
  | k+1,t =>
    let fee := access d b n
    match sample g d (t 0) with
    | none => (none,fee)
    | some a =>
      let pair := cut g a
      match pair.1 with
      | some qr => (some qr,fee+pair.2)
      | none =>
        let r := run g d b n k (fun j => t j.succ)
        (r.1,r.2+(fee+pair.2))

theorem value (g : Word (p:=p)) (d b n k : ℕ) (t : ScalarNode p d k) :
    (run g d b n k t).1 = node g d k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,node,trial_eq]
    cases sample g d (t 0) with
    | none => rfl
    | some a =>
      simp only [Option.map_some,cut_value]
      cases split g a with
      | none => exact ih (fun j => t j.succ)
      | some qr => rfl

theorem bound (g : Word (p:=p)) (d b n w k : ℕ) (t : ScalarNode p d k)
    (hg : Fits g n) (hn : d+2 ≤ n) (hw : p.size ≤ w) :
    (run g d b n k t).2 ≤ 1+k*attemptCap d b n w := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_mul k,run]
    cases h : sample g d (t 0) with
    | none =>
      simp only [attemptCap]
      omega
    | some a =>
      have c := cut_bound g a n w hg.1.monic hg.2 ((sample_length _ _ _ h).trans hn) (by omega) hw
      have prev := ih (fun j => t j.succ)
      dsimp only
      cases (cut g a).1 <;> simp only [attemptCap] at * <;> omega

theorem children (g : Word (p:=p)) (d b n k : ℕ) (t : ScalarNode p d k)
    (hg : Fits g n) {q r : Word (p:=p)} (h : (run g d b n k t).1 = some (q,r)) :
    Fits q n ∧ Fits r n := by
  rw [value] at h
  induction k with
  | zero => cases h
  | succ k ih =>
    rw [node,trial_eq] at h
    split at h
    · contradiction
    · exact ih _ h
    · rename_i pair hp
      cases h
      obtain ⟨a,_,eq⟩ := Option.map_eq_some_iff.mp hp
      have lengths := BitProbeDenseLengths.split_length eq
      have mapped := split_value g a
      rw [eq] at mapped
      have pr := step_properties _ _ hg.1 (poly q) (poly r) mapped.symm
      exact ⟨⟨pr.1,lengths.1.trans hg.2⟩,pr.2.1,lengths.2.trans hg.2⟩

end BitProbeDenseNode
