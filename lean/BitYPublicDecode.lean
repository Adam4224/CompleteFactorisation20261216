module

public import BitYPublicSeek

@[expose] public section

/-! A full charge for the physical prefix inversion with its measured
floor-sum counter. The input rank may be in dyadic padding. -/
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
namespace Rank
open BitPrivateStripDecodePrice (seek decode)
open PhysicalStripPrefix (length)
open PhysicalStripFibres (coord left edge)

theorem len_width (x : Input) : (length x.V).size ≤ size x+2 := by
  have h := Nat.size_le_size (show length x.V ≤ x.V by unfold length; omega)
  unfold size
  omega
def beginAt (x : Input) : State :=
  ⟨x,0,length x.V,(length x.V).size,by simp,len_width x,len_width x⟩

theorem len_fast : Num input size (fun x => length x.V) :=
  (((Num.const 3).mul arg_V).div (.const 4)).sub (arg_V.div (.const 2))
theorem result_fast :
    Num input size (fun x => (answer (beginAt x)).1) ∧
    Num input size (fun x => (answer (beginAt x)).2) := by
  have base : Fast input size (fun x => env (beginAt x)) :=
    Fast.input.pair ((Fast.const (num 0)).pair (len_fast.fast.pair len_fast.size.fast))
  have run := Fast.bind beginAt base search_fast
  exact ⟨⟨(Small.scale.add (.const 2)).mono (fun x => coordinate (beginAt x)),
    run.left⟩,⟨count_width.pull beginAt,run.right⟩⟩

theorem residue_fast (p : Num e w q) (d : Num e w M) (v : Num e w V)
    (f : Num e w Q) (u : Num e w r) (a : Num e w s) (t : Num e w b)
    (k : Num e w h) :
    Num e w (fun i => (PhysicalStripFibres.encode (q i) (s i) (b i)
      (left (q i) (M i) (V i) (Q i) (r i) (s i) (b i)+(h i:ℤ))).1) := by
  have edge' := ((BitYMetadata.cast u).sub ((BitYMetadata.cast f).mul
    (BitYMetadata.cast a))).mul (BitYMetadata.cast t)
  have z := (edge'.sub (BitYMetadata.cast (high_fast d v))).sub (.const 1)
  have b' : Signed e w (fun i => left (q i) (M i) (V i) (Q i) (r i) (s i) (b i)) :=
    ((divide z (f.mul p)).add (.const 1)).eq (by intro i; simp only [left,edge,Nat.cast_mul])
  exact positive (((BitYMetadata.cast a).mul (BitYMetadata.cast t)).add
    ((BitYMetadata.cast p).mul (b'.add (BitYMetadata.cast k))))

def rep (o : Option (ℕ×ℕ) × ℕ) :=
  T.pair (match o.1 with | none => .nil | some z => .pair (encode z) .nil) (num o.2)
def decoded (x : Input) := decode x.q x.M x.V x.Q x.r x.s x.h

theorem decode_fast : Fast input size (fun x => rep (decoded x)) := by
  have full := prefix_fast arg_q arg_M arg_V arg_Q arg_r arg_s len_fast
  have choice := result_fast
  have pre := prefix_fast arg_q arg_M arg_V arg_Q arg_r arg_s choice.1
  have b := (start_fast arg_V).add choice.1
  have z := residue_fast arg_q arg_M arg_V arg_Q arg_r arg_s b (arg_h.sub pre.1)
  have yes := ((z.fast.pair b.fast).pair (.const T.nil)).pair
    (((full.2.add choice.2).add pre.2).add (.const 1)).fast
  have no := (Fast.const T.nil).pair (full.2.add (.const 1)).fast
  apply Fast.split (test full.1 arg_h)
  · refine (no.pull Subtype.val).output_eq ?_
    intro x
    have neg := of_decide_eq_true x.property
    unfold decoded decode
    dsimp only
    rw [ite_eq_right (not_lt.mpr neg)]
    rfl
  · refine (yes.pull Subtype.val).output_eq ?_
    intro x
    have pos := lt_of_not_ge (of_decide_eq_false x.property)
    unfold decoded decode
    dsimp only
    rw [ite_eq_left pos]
    rfl

theorem decode_rep (o : Option (ℕ×ℕ) × ℕ) : RP (RO RPair) RN o (rep o) := by
  rcases o with ⟨_|⟨x,y⟩,c⟩
  · exact ⟨_,_,rfl,rfl,rfl⟩
  · exact ⟨_,_,rfl,⟨_,rfl,_,_,rfl,rfl,rfl⟩,rfl⟩

end Rank
end Floor
end BitYPublic
#print axioms BitYPublic.Floor.Rank.decode_fast
