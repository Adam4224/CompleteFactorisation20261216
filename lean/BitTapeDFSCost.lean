module

public import BitTapeDFSNode
public import BitTapeDFSWeight

@[expose] public section

/-! Expected cost of all remaining calls. At the inductive step the
answer, time and cursor partition the fair space. Each branch gets its
own continuation evaluated on the actual unused suffix. -/
noncomputable section
namespace BitTape.DFS
open MeasureTheory BitZFair
open scoped ENNReal
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def bill (N : ℕ) (e : ℝ≥0∞) := e + ↑(2*fee N)
def Path (B : Node) (ns : List ℕ) (w : Stream) (p : ℝ≥0∞) :=
  ∃ ps bs k,Trace B ns ps bs k ∧ Draw.Covers w 0 bs ∧ (↑(2*k):ℝ≥0∞) ≤ p

def Bounded (B : Node) (ns : List ℕ) (u : ℝ≥0∞) :=
  ∃ f : Stream → ℝ≥0∞,Measurable f ∧ (∫⁻ w,f w ∂law) ≤ u ∧ ∀ᵐ w ∂law,Path B ns w (f w)

def NodeBound (B : Node) (N : ℕ) (e : ℝ≥0∞) := ∀ n,1<n → n≤N → RunsNode B n e

variable {B : Node} {N n : ℕ} {ns : List ℕ} {e u : ℝ≥0∞}

theorem append_path {i : History n} {w : Stream} (h : w∈hit B n i) (le : n≤N)
    (tail : Path B (todo i.1.val ns) (Fair.drop i.2.2 w) u) :
    Path B (n::ns) w ((machine B).elapsed (enterAt B (source n) 0) w+↑(2*fee N)+u) := by
  obtain ⟨xs,a,run,c,l,d⟩ := recover B n h
  obtain ⟨ps,ys,b,t,f,p⟩ := tail
  refine ⟨_,_,_,Trace.next i.1.property run t,Draw.covers_append.mpr ⟨c,?_⟩,?_⟩
  · have g := (Fair.covers_drop _ _ _ _).mp f
    simpa only [l,Nat.zero_add,Nat.add_zero] using g
  · have g : 2*fee n ≤ 2*fee N := by unfold fee;have := Nat.size_le_size le;omega
    rw [Nat.mul_add,Nat.mul_add,Nat.cast_add,Nat.cast_add]
    exact add_le_add (add_le_add d (Nat.cast_le.mpr g)) p

theorem prepend (h : RunsNode B n e) (le : n≤N)
    (tail : ∀ o : Answer n, Bounded B (todo o.val ns) u) :
    Bounded B (n::ns) (bill N e+u) := by
  choose f m v t using tail
  have H := Fair.select (disjoint B n) (determined B n)
    (f:=fun i => f i.1) (fun i => m i.1) (fun i => v i.1)
  obtain ⟨g,mg,ig,cg⟩ := H
  let F := (machine B).elapsed (enterAt B (source n) 0)
  have a : Measurable F := Machine.elapsed_measurable _ _
  have b : Measurable (fun w => F w+↑(2*fee N)) := a.add measurable_const
  refine ⟨fun w => F w+↑(2*fee N)+g w,b.add mg,?_,?_⟩
  · rw [lintegral_add_left b,lintegral_add_left a,lintegral_const,measure_univ,mul_one]
    exact add_le_add (add_le_add h.2 le_rfl) ig
  · have all := Fair.select_ae (ι:=History n) (P:=fun i w => Path B (todo i.1.val ns) w (f i.1 w))
      (fun i => t i.1) (fun i => i.2.2)
    filter_upwards [all_hits B n h,all] with w hw choices
    obtain ⟨i,hi⟩ := hw
    obtain ⟨ps,ys,k,r,c,d⟩ := choices i
    exact append_path hi le ⟨ps,ys,k,r,c,d.trans (cg i w hi)⟩

theorem pending_bound (h : NodeBound B N e) (ns : List ℕ) (r : Ready N ns) :
    Bounded B ns (↑(weight ns)*bill N e) := by
  induction ns using WellFounded.induction (measure weight).wf with
  | h ns ih =>
    cases ns with
    | nil =>
      refine ⟨fun _ => 0,measurable_const,by simp,Filter.Eventually.of_forall (fun _ => ?_)⟩
      exact ⟨[],[],0,.nil,trivial,by simp⟩
    | cons n ns =>
      have k := r n (by simp)
      let j := weight (n::ns)-1
      have p : 1 ≤ weight (n::ns) := by
        rw [weight]; unfold Weight;have := two k.1;omega
      have eq : ↑(weight (n::ns))*bill N e = bill N e + ↑j*bill N e := by
        rw [show weight (n::ns)=1+j by unfold j;omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rw [eq]
      apply prepend (h n k.1 k.2) k.2
      intro o
      obtain ⟨re,lt⟩ := descend r o.property
      obtain ⟨g,mg,ig,ok⟩ := ih _ lt re
      exact ⟨g,mg,ig.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show weight (todo o.val ns)≤j by
        unfold j;omega)) (by positivity)),ok⟩

end BitTape.DFS
#print axioms BitTape.DFS.pending_bound
