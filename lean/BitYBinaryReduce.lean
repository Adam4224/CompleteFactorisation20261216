module

public import BitYBinary

@[expose] public section

namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSparseCode BitYSeed
open SparseBitPolynomial (Word)
open BitSparseScalarSlotTrace
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {S : Type} {e : S → T} {w k n : S → ℕ} {a f : S → Word}

theorem Vec.reduce (modulus : Vec e w f) (x : Vec e w a)
    (width : Bounded e w k) (steps : Bounded e w n)
    (ok : ∀ s, (f s).length ≤ k s+1) :
    Vec e w (fun s => SparseBitPolynomial.reduce (f s) (k s) (n s) (a s)) := by
  refine ⟨width.small.mono (fun s => SparseBitPolynomial.reduce_length _ _ _ _),?_⟩
  obtain ⟨p,_,hp,vp⟩ := modulus.fast
  obtain ⟨q,_,hq,vq⟩ := width.num.fast
  obtain ⟨r,_,hr,vr⟩ := steps.num.fast
  obtain ⟨u,_,hu,vu⟩ := x.fast
  let m := fun s => max (k s+n s) (a s).length
  have sz : Small w m := (width.small.add steps.small).max x.len
  have run : Small w (fun s => (reduceRun (f s) (k s) (n s) (a s)).2) :=
    ((steps.small.add (.const 1)).mul ((Small.const 7).mul (sz.add (.const 1)))).mono fun s =>
      (reduce_slots _ _ _ _).trans
        (SparseBitCharges.reduce_slots _ _ _ _ _ (ok s) (le_max_left _ _) (le_max_right _ _))
  have t := ticks ((width.small.add steps.small).max run)
  have fee := (run.add (.const 1)).mul ((Small.const 40).mul t)
  refine ⟨.fst (reduceCode p q r u),_,(((((hp.add hq).add hr).add hu).add fee).add
    (.const 5)).add (.const 1),?_⟩
  intro s c
  have z := project (reduce_word (repr _) (repr _) (le_max_left _ _) (le_max_right _ _)
    (vp s c) (vq s c) (vr s c) (vu s c))
  rw [reduce_value] at z
  exact z

end BitYBinary
