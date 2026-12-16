module

public import BitYPublicDecode
public import BitYFraction
public import BitYPublicTrial

@[expose] public section

/-! The exact histogram population and its floor charge, including
the degenerate empty strip. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost BitYFeasible BitYMetadata
open BitYProbeCount (lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
namespace Floor
open BitPrivateStripFloorPrice (natural signed along prefixMeter)
open EuclideanFloorSum (swaps linear)
variable {S : Type} {e : S → T} {w f g : S → ℕ}
open BitYDigit (divide)
open BitYRatio (positive)
open PhysicalStripFibres (low high)
open PhysicalStripPrefix (ceilDiv start)
variable {h m a c q M V Q r s b z : S → ℕ}
namespace Strip
open BitPrivateBudgetedRank (Strip width floorUnitPrice)
open BitAuxiliaryPaidTrial (count)

abbrev RStrip : Rel Strip := fun x =>
  more (RN x.q) (more (RN x.M) (more (RN x.V) (more (RN x.Q)
    (more (RN x.r) (more (RN x.slope) (fun _ => True))))))

def tree (s : Strip) := T.pair (num s.q) (.pair (num s.M) (.pair (num s.V)
  (.pair (num s.Q) (.pair (num s.r) (num s.slope)))))
def size (s : Strip) := s.q.size+s.M.size+s.V.size+s.Q.size+s.r.size+s.slope.size
theorem arg_q : Num tree size BitPrivateBudgetedRank.Strip.q :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.left⟩
theorem arg_M : Num tree size BitPrivateBudgetedRank.Strip.M :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.left⟩
theorem arg_V : Num tree size BitPrivateBudgetedRank.Strip.V :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.right.left⟩
theorem arg_Q : Num tree size BitPrivateBudgetedRank.Strip.Q :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.right.right.left⟩
theorem arg_r : Num tree size BitPrivateBudgetedRank.Strip.r :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.right.right.right.left⟩
theorem arg_slope : Num tree size BitPrivateBudgetedRank.Strip.slope :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.right.right.right.right⟩

theorem width_fast : Num tree size width :=
  BitYSeed.maximum arg_q.size (BitYSeed.maximum arg_M.size (BitYSeed.maximum arg_V.size
    (BitYSeed.maximum arg_Q.size (BitYSeed.maximum arg_r.size arg_slope.size))))
theorem unit_fast : Num tree size floorUnitPrice :=
  (Num.const 64).mul (((Num.const 16).mul (width_fast.add (.const 1))).power 2)

theorem fast : Fast tree size (fun s => Rank.encode (count s)) := by
  have len := (((Num.const 3).mul arg_V).div (.const 4)).sub (arg_V.div (.const 2))
  have meter := prefix_fast arg_q arg_M arg_V arg_Q arg_r arg_slope len
  have pay := (unit_fast.mul meter.2).add (.const 1)
  have lo := low_fast arg_M arg_V
  have hi := high_fast arg_M arg_V
  apply ((lo.branch hi meter.1 (.const 0)).fast.pair (lo.branch hi pay (.const 1)).fast).output_eq
  intro s
  by_cases h : low s.M s.V ≤ high s.M s.V
  · simp only [BitAuxiliaryPaidTrial.count,h,ite_true]; rfl
  · simp only [BitAuxiliaryPaidTrial.count,h,ite_false]; rfl

def unpack (x : T) :=
  T.mk (Mounted.get 0 x) (.mk (Mounted.get 1 x) (.mk (Mounted.get 2 x)
    (.mk (Mounted.get 3 x) (.mk (Mounted.get 4 x) (Mounted.get 5 x)))))
theorem unpack_ok {s : Strip} {x a ρ : T} {i : ℕ} (rx : RStrip s x) (h : Within a ρ x i) :
    Within (unpack a) ρ (tree s) (6*i+26) := by
  have q := h.fst
  have M := h.snd.fst
  have V := h.snd.snd.fst
  have Q := h.snd.snd.snd.fst
  have r := h.snd.snd.snd.snd.fst
  have z := h.snd.snd.snd.snd.snd.fst
  obtain ⟨a,b,c,d,e,f,_⟩ := rx
  unfold RN at a b c d e f
  rw [a] at q
  rw [b] at M
  rw [c] at V
  rw [d] at Q
  rw [e] at r
  rw [f] at z
  exact (q.mk (M.mk (V.mk (Q.mk (r.mk z))))).mono (by omega)

def core := Classical.choose fast
def exp := Classical.choose (Classical.choose_spec (Classical.choose_spec fast)).1
def price (s : Strip) := (size s+2)^exp + 42
def body := T.app (.lam core) (unpack .arg)
def code := T.lam body

theorem run {s : Strip} {x : T} (h : RStrip s x) (ρ : T) :
    Within body (.pair x (.pair body ρ)) (Rank.encode (count s)) (price s - 2) := by
  have t := Classical.choose_spec (Classical.choose_spec fast)
  have ev : ∀ y, Within core (.pair (tree s) y) (Rank.encode (count s)) ((size s+2)^exp) :=
    fun y => (t.2 s y).mono (Classical.choose_spec t.1 s)
  exact (Within.app .lam (unpack_ok h Within.arg) (ev _)).mono (by unfold price; omega)

theorem counted {s : Strip} {x a ρ : T} {i : ℕ} (rx : RStrip s x) (h : Within a ρ x i) :
    Within (.app code a) ρ (Rank.encode (count s)) (i+price s) :=
  (Within.app .lam h (run rx ρ)).mono (by unfold price; omega)

end Strip
end Floor
end BitYPublic
#print axioms BitYPublic.Floor.Strip.counted
