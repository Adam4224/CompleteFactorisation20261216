module

public import BitTapeDFSLimit

@[expose] public section

/-! Observable tape contract. Fixed control and work tapes, canonical
input, clean private tapes on return, every halt sound, almost-sure
termination and a bound for the integral of transition count. -/
noncomputable section
namespace BitTape.DFS
open MeasureTheory Filter Real
open BitZFair (law)
open scoped ENNReal
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

def AnswerTapes (B : Node) (N : ℕ) (y : State (Bool ⊕ (program B).Aux) Cell
    (Control (Bool ⊕ (program B).Aux) Cell (program B).PC)) : Prop :=
  ∃ ps : List ℕ, ps.prod=N ∧ (∀ q ∈ ps, q.Prime) ∧
    y.tapes (.inl false)=load (Compact.bin N) ∧
    y.tapes (.inl true)=load (bits (BitZOutput.write ps)) ∧
    (∀ a, y.tapes (.inr a)=load []) ∧
    BitZOutput.decode (BitZOutput.write ps)=some ps

structure Certified (B : Node) (c : ℝ) : Prop where
  finite : Finite (Bool ⊕ (program B).Aux) ∧ Finite Cell ∧
    Finite (Control (Bool ⊕ (program B).Aux) Cell (program B).PC)
  every : ∀ N p, 1<N → ∀ w y k, (controller B).Halts w (initial B N p) y k → AnswerTapes B N y
  stops : ∀ N p, 1<N → law ((controller B).terminates (initial B N p))=1
  time : ∀ N p, 1<N → (controller B).expected (initial B N p)≠∞ ∧ 1 ≤ mean B p N
  returns : ∀ N p, 1<N → ∀ᵐ w ∂law, ∃ y k,
    (controller B).Halts w (initial B N p) y k ∧ AnswerTapes B N y
  bound : ∀ p, limsup (fun N : ℕ =>
    log (mean B p N) / ((log (N:ℝ))^(1/3:ℝ)*(log (log (N:ℝ)))^(2/3:ℝ))) atTop ≤ c

theorem certify {B : Node} {c : ℝ} (z : 0≤c) (h : Total B ∧ Growth B c) : Certified B c := by
  refine ⟨finite B,?_,fun N p large => (h.1.complete large p).1,?_,?_,limsup_printed h.1 h.2 z⟩
  · intro N p l w y k stop
    obtain ⟨ps,t,f,rfl⟩ := (h.1.complete l p).2.2.2.2 w y k stop
    exact ⟨ps,f.1,f.2,read B N ps t⟩
  · intro N p l
    have u := (h.1.complete l p).2
    exact ⟨u.1,u.2.1⟩
  · intro N p l
    filter_upwards [(h.1.complete l p).2.2.2.1] with w hw
    obtain ⟨ps,t,k,f,r⟩ := hw
    exact ⟨_,k,r,ps,f.1,f.2,read B N ps t⟩

end BitTape.DFS
#print axioms BitTape.DFS.certify
