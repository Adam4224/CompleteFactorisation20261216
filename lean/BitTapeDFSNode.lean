module

public import BitTapeDFSBase
public import BitTapeDFSReverse
public import BitTapeDFSHistory

@[expose] public section

/-! The caller sees only completed node executions and their physical
mean. No measurable space on the machine configurations is required. -/
noncomputable section
namespace BitTape.DFS
open BitTape.Compact (bin)
open MeasureTheory BitZFair
open scoped ENNReal Function
variable {I : Type}

abbrev machine (B : Draw.Block I) := Draw.compile B.rule B.done
abbrev enterAt (B : Draw.Block I) (s : Store I Cell) (p : ℕ) := enter B.start (Block.fill B.Aux s) p
abbrev leaveAt (B : Draw.Block I) (s : Store I Cell) (p : ℕ) := enter B.done (Block.fill B.Aux s) p

def RunsNode (B : Node) (n : ℕ) (e : ℝ≥0∞) :=
  (∀ᵐ w ∂law, ∃ o c k, Correct n o ∧
    (machine B).Halts w (enterAt B (source n) 0) (leaveAt B (result n o) c) k) ∧
  (machine B).expected (enterAt B (source n) 0) ≤ e

abbrev Answer (n : ℕ) := {o : Reply // Correct n o}
abbrev History (n : ℕ) := Answer n × ℕ × ℕ

def hit (B : Node) (n : ℕ) (i : History n) :=
  (machine B).hit (enterAt B (source n) 0) i.2.1 i.2.2 {leaveAt B (result n i.1.val) i.2.2}

def val (x : L) := BitXHeap.value (x.map fun c => decide (c=Cell.bit true))

private theorem val_bin (n : ℕ) : val (bin n) = n := by
  have g : (fun c => decide (c=Cell.bit true)) ∘ Cell.bit = id := by
    funext b; cases b <;> rfl
  rw [val,bin,bits,List.map_map,g,List.map_id,BitXHeap.value_encode (Nat.lt_size_self n)]

private def decode (m : Store Port Cell) : Reply :=
  if (m .left).isEmpty then none else some (val (m .left),val (m .right))

private theorem result_decode (n : ℕ) (o : Answer n) : decode (result n o.val)=o.val := by
  rcases o with ⟨_|⟨a,b⟩,h⟩
  · rfl
  · have ha : 1<a := h.1
    have ne : (bin a).isEmpty=false := by
      have k := Nat.lt_size.mpr (show 2^0≤a by omega)
      rw [←Compact.bin_len] at k
      cases e : bin a with
      | nil => rw [e,List.length_nil] at k;omega
      | cons => rfl
    change (if (bin a).isEmpty then none else some (val (bin a),val (bin b))) = some (a,b)
    simp [ne,val_bin]

variable (B : Node) (n : ℕ)
theorem determined (i : History n) : Fair.Determined i.2.2 (hit B n i) :=
  (machine B).hit_determined _ _ _ _

theorem disjoint : Pairwise (Disjoint on hit B n) := by
  rintro ⟨a,t,q⟩ ⟨b,u,v⟩ ne
  apply Set.disjoint_left.mpr
  intro w x y
  have eq : t=u ∧ q=v := (machine B).hit_unique (enterAt B (source n) 0) x y
  obtain ⟨rfl,rfl⟩ := eq
  have ha : (machine B).after (enterAt B (source n) 0) t w=leaveAt B (result n a.val) q :=
    x.2.2.2
  have hb : (machine B).after (enterAt B (source n) 0) t w=leaveAt B (result n b.val) q :=
    y.2.2.2
  have e := (Draw.enter_injective (ha.symm.trans hb)).1
  have f : result n a.val=result n b.val := funext fun j => congrFun e (.inl j)
  have g : a=b := Subtype.ext ((result_decode n a).symm.trans
    ((congrArg decode f).trans (result_decode n b)))
  subst b
  exact ne rfl

theorem all_hits {e : ℝ≥0∞} (h : RunsNode B n e) :
    ∀ᵐ w ∂law, ∃ i, w ∈ hit B n i := by
  filter_upwards [h.1] with w hw
  obtain ⟨o,c,k,ok,r⟩ := hw
  obtain ⟨t,_,tape⟩ := ((machine B).halts_iff _).mp r
  exact ⟨(⟨o,ok⟩,t,c),tape⟩

theorem recover {i : History n} {w : Stream} (h : w ∈ hit B n i) :
    ∃ bs a, B.Exec (source n) (result n i.1.val) bs a ∧ Draw.Covers w 0 bs ∧
    bs.length=i.2.2 ∧ (↑(2*a):ℝ≥0∞) ≤ (machine B).elapsed (enterAt B (source n) 0) w := by
  have r : (machine B).Halts w (enterAt B (source n) 0)
      (leaveAt B (result n i.1.val) i.2.2) i.2.1 :=
    ((machine B).halts_iff _).mpr ⟨i.2.1,le_rfl,h⟩
  obtain ⟨bs,a,run,c,cnt,le⟩ := Draw.uncompile r
  rw [Nat.zero_add] at cnt
  refine ⟨bs,a,run,c,cnt,?_⟩
  rw [Machine.elapsed_eq _ _ h.1 h.2.1]
  exact Nat.cast_le.mpr le

end BitTape.DFS
#print axioms BitTape.DFS.disjoint
#print axioms BitTape.DFS.recover
