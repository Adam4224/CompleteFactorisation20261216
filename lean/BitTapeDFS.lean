module

public import BitTapeDFSCost
public import BitTapeDFSUniversal

@[expose] public section

/-! Physical depth-first factorization from one uniform splitter.
The mean bound charges all node calls, the explicit pending stack,
assembly of the repeated-prime output, and all private cleanup. -/
noncomputable section
namespace BitTape.DFS
open MeasureTheory BitZFair
open scoped ENNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

abbrev controller (B : Node) := machine (program B)
abbrev initial (B : Node) (n p : ℕ) := enterAt (program B) (start n) p
abbrev finalState (B : Node) (n : ℕ) (ps : List ℕ) (c : ℕ) :=
  leaveAt (program B) (finish n (serial ps)) c

def Factors (n : ℕ) (ps : List ℕ) := ps.prod=n ∧ ∀p∈ps,p.Prime
def limit (N : ℕ) (e : ℝ≥0∞) := ↑(2*N.size)*bill N e+↑(2*finalOverhead N)

theorem finite (B : Node) :
    Finite (Bool ⊕ (program B).Aux) ∧ Finite Cell ∧
    Finite (Control (Bool ⊕ (program B).Aux) Cell (program B).PC) :=
  ⟨(program B).finite.1,inferInstance,(program B).finite.2⟩

theorem read (B : Node) (n : ℕ) (ps : List ℕ) (c : ℕ) :
    let y := finalState B n ps c
    y.tapes (.inl false) = load (Compact.bin n) ∧
    y.tapes (.inl true) = load (bits (BitZOutput.write ps)) ∧
    (∀ a, y.tapes (.inr a) = load []) ∧
    BitZOutput.decode (BitZOutput.write ps)=some ps :=
  ⟨rfl,rfl,fun _ => rfl,BitZOutput.read_write ps⟩

variable {B : Node} {N : ℕ} {e : ℝ≥0∞}
variable (h : NodeBound B N e) (large : 1<N)
include large
theorem path_cost {w : Stream} {u : ℝ≥0∞} (p : ℕ)
    (a : Path B [N] (Fair.drop p w) u) :
    (controller B).elapsed (initial B N p) w ≤ u + ↑(2*finalOverhead N) ∧
    ∃ ps c k, Factors N ps ∧ (controller B).Halts w (initial B N p) (finalState B N ps c) k := by
  obtain ⟨ps,bs,k,r,c,d⟩ := a
  have g := (Fair.covers_drop p 0 w bs).mp c
  have t := r.paid p w g
  have z := r.correct
  rw [List.prod_singleton] at z
  refine ⟨t.duration.trans ?_,ps,p+bs.length,_,z,t⟩
  rw [Nat.mul_add,Nat.cast_add]
  exact add_le_add d (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (r.output_le large)))

include h
theorem success_ae (p : ℕ) :
    ∀ᵐ w ∂law, ∃ ps c k, Factors N ps ∧
      (controller B).Halts w (initial B N p) (finalState B N ps c) k := by
  obtain ⟨f,_,_,a⟩ := pending_bound h [N] (by intro n hn; simp at hn;subst n;exact ⟨large,le_rfl⟩)
  filter_upwards [Fair.drop_ae a p] with w hw
  exact (path_cost large p hw).2

theorem expected (p : ℕ) :
    (controller B).expected (initial B N p) ≤ limit N e := by
  obtain ⟨f,m,i,a⟩ := pending_bound h [N] (by intro n hn; simp at hn;subst n;exact ⟨large,le_rfl⟩)
  have fd : Measurable (fun w => f (Fair.drop p w)) := m.comp (Fair.measurable_drop p)
  have fi : (∫⁻ w, f (Fair.drop p w) ∂law) ≤ ↑(2*N.size)*bill N e := by
    rw [←lintegral_map m (Fair.measurable_drop p),Fair.drop_law]
    exact i.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by simp only [weight,Weight];omega)) (by positivity))
  calc
    _ ≤ ∫⁻ w, f (Fair.drop p w)+↑(2*finalOverhead N) ∂law := by
      apply lintegral_mono_ae
      filter_upwards [Fair.drop_ae a p] with w hw
      exact (path_cost large p hw).1
    _ ≤ limit N e := by
      rw [lintegral_add_left fd,lintegral_const,measure_univ,mul_one]
      exact add_le_add fi le_rfl

theorem actual {w : Stream} {p k : ℕ} {y} (halt : (controller B).Halts w (initial B N p) y k) :
    ∃ ps c, Factors N ps ∧ y=finalState B N ps c := by
  apply halt.universal
  filter_upwards [success_ae h large p] with v hv
  obtain ⟨ps,c,n,f,t⟩ := hv
  exact ⟨_,n,t,ps,c,f,rfl⟩

theorem terminates (p : ℕ) : law ((controller B).terminates (initial B N p))=1 := by
  have all : ∀ᵐ w ∂law,w ∈ (controller B).terminates (initial B N p) := by
    filter_upwards [success_ae h large p] with w hw
    obtain ⟨ps,c,k,_,t⟩ := hw
    obtain ⟨u,_,hit⟩ := (Machine.halts_iff _ _).mp t
    exact ⟨u,hit.1⟩
  have e' : (controller B).terminates (initial B N p)=ᵐ[law] Set.univ :=
    all.mono fun _ hw => iff_of_true hw trivial
  rw [measure_congr e',measure_univ]

theorem fresh (p : ℕ) {S : Set Stream} (hs : MeasurableSet S) :
    law ((controller B).returnsTail (initial B N p) (fun _ => Set.univ) S)=law S :=
  Machine.fair_suffix _ _ (terminates h large p) hs

end BitTape.DFS
#print axioms BitTape.DFS.expected
#print axioms BitTape.DFS.actual
#print axioms BitTape.DFS.success_ae
#print axioms BitTape.DFS.fresh
