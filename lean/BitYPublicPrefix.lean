module

public import BitYPublicFloor
public import BitYRatio
public import BitYDigitSigned

@[expose] public section

/-! The signed correction, fibre difference and excluded multiples
are evaluated on the same exact integer arithmetic. -/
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

theorem natural_fast (u : Num e w h) (v : Num e w m) (x : Num e w a) (y : Num e w c) :
    Num e w (fun i => (natural (h i) (m i) (a i) (c i)).1) ∧
    Num e w (fun i => (natural (h i) (m i) (a i) (c i)).2) := by
  let W (i : S) := (h i).size+(m i).size+(a i).size+(c i).size
  let p (i : S) : Arg := ⟨h i,m i,a i,c i,W i,by unfold W; omega,by unfold W; omega,
    by unfold W; omega,by unfold W; omega⟩
  have width : Small w W := ((u.width.add v.width).add x.width).add y.width
  have t : Fast e w (fun i => output (p i)) :=
    fast.adapt p width (u.fast.pair (v.fast.pair (x.fast.pair y.fast)))
  exact ⟨⟨(size_left.pull p).rescale width,t.left⟩,⟨(size_right.pull p).rescale width,t.right⟩⟩

theorem remainder {x : S → ℤ} (u : Signed e w x) (v : Num e w m) :
    Num e w (fun i => (x i%(m i:ℤ)).toNat) := by
  apply positive
  apply (u.sub ((BitYMetadata.cast v).mul (divide u v))).eq
  intro i
  have := Int.emod_add_mul_ediv (x i) (m i : ℤ)
  omega

theorem signed_fast {a c : S → ℤ} (u : Num e w h) (v : Num e w m)
    (x : Signed e w a) (y : Signed e w c) :
    Signed e w (fun i => (signed (h i) (m i) (a i) (c i)).1) ∧
    Num e w (fun i => (signed (h i) (m i) (a i) (c i)).2) := by
  have t := BitYMetadata.cast ((u.mul (u.sub (.const 1))).div (.const 2))
  have adjust := ((divide x v).mul t).add ((divide y v).mul (BitYMetadata.cast u))
  have g := natural_fast u v (remainder x v) (remainder y v)
  exact ⟨adjust.add (BitYMetadata.cast g.1),g.2.add (.const 1)⟩

theorem low_fast (d : Num e w M) (v : Num e w V) : Num e w (fun i => low (M i) (V i)) :=
  ((d.mul v).add (.const 15)).div (.const 16)
theorem high_fast (d : Num e w M) (v : Num e w V) : Num e w (fun i => high (M i) (V i)) :=
  (d.mul v).div (.const 8)

theorem along_fast (p : Num e w q) (d : Num e w M) (v : Num e w V)
    (f : Num e w Q) (u : Num e w r) (a : Num e w s) (l : Num e w h)
    (y : Num e w b) (t : Num e w z) :
    Signed e w (fun i => (along (q i) (M i) (V i) (Q i) (r i) (s i) (h i) (b i) (z i)).1) ∧
    Num e w (fun i => (along (q i) (M i) (V i) (Q i) (r i) (s i) (h i) (b i) (z i)).2) := by
  have g := (BitYMetadata.cast u).sub ((BitYMetadata.cast f).mul (BitYMetadata.cast a))
  have k := g.mul (BitYMetadata.cast y)
  have j := g.mul (BitYMetadata.cast t)
  have lower := signed_fast l (f.mul p) j (k.sub (BitYMetadata.cast (low_fast d v)))
  have upper := signed_fast l (f.mul p) j ((k.sub (BitYMetadata.cast (high_fast d v))).sub (.const 1))
  exact ⟨lower.1.sub upper.1,(lower.2.add upper.2).add (.const 1)⟩

theorem start_fast (v : Num e w V) : Num e w (fun i => start (V i)) :=
  (v.div (.const 2)).add (.const 1)
theorem ceil_fast (x : Num e w h) (p : Num e w q) : Num e w (fun i => ceilDiv (h i) (q i)) :=
  ((x.add p).sub (.const 1)).div p

theorem prefix_fast (p : Num e w q) (d : Num e w M) (v : Num e w V)
    (f : Num e w Q) (u : Num e w r) (a : Num e w s) (l : Num e w h) :
    Num e w (fun i => (prefixMeter (q i) (M i) (V i) (Q i) (r i) (s i) (h i)).1) ∧
    Num e w (fun i => (prefixMeter (q i) (M i) (V i) (Q i) (r i) (s i) (h i)).2) := by
  have b := start_fast v
  have c := ceil_fast b p
  have all := along_fast p d v f u a l b (.const 1)
  have off := along_fast p d v f u a ((ceil_fast (b.add l) p).sub c) (p.mul c) p
  exact ⟨positive (all.1.sub off.1),(all.2.add off.2).add (.const 1)⟩

end Floor
end BitYPublic
#print axioms BitYPublic.Floor.prefix_fast
