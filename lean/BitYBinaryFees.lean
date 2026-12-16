module

public import BitYBinaryGcd
public import BitYSparseZero

@[expose] public section

namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSparseCode BitYSeed
open SparseBitPolynomial (Word)
open BitSparseScalarSlotTrace
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {S : Type} {e : S → T} {w k n : S → ℕ} {a f : S → Word}

theorem Vec.reduceFee (modulus : Vec e w f) (x : Vec e w a)
    (width : Bounded e w k) (steps : Bounded e w n)
    (ok : ∀ s, (f s).length ≤ k s+1) :
    Num e w (fun s => (reduceRun (f s) (k s) (n s) (a s)).2) := by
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
  apply Num.of_small run
  refine ⟨.snd (reduceCode p q r u),_,(((((hp.add hq).add hr).add hu).add fee).add
    (.const 5)).add (.const 1),?_⟩
  intro s c
  obtain ⟨_,z,_⟩ := reduce_word (repr _) (repr _) (le_max_left _ _) (le_max_right _ _)
    (vp s c) (vq s c) (vr s c) (vu s c)
  exact z.right

theorem Vec.mulFee (x : Vec e w a) :
    Num e w (fun s => (mulRun (a s) (a s)).2) := by
  obtain ⟨p,_,hp,f⟩ := x.fast
  have h : Small w (fun s => (mulRun (a s) (a s)).2) :=
    ((Small.const 1).add (x.len.mul ((x.len.add ((Small.const 3).mul x.len)).add (.const 2)))).mono
      fun s => (mul_slots _ _).trans (SparseBitCharges.mul_slots _ _)
  have fee := (h.add (.const 1)).mul ((Small.const 16).mul (ticks h))
  apply Num.of_small h
  refine ⟨.snd (walk BitYSparseCode.mulBody p p),_,(((hp.add hp).add fee).add (.const 3)).add (.const 1),?_⟩
  intro s c
  obtain ⟨_,u,_⟩ := mul_word (repr _) (repr _) le_rfl (f s c) (f s c)
  exact u.right

theorem Vec.zeroFee (x : Vec e w a) : Num e w (fun s => (isZeroRun (a s)).2) := by
  obtain ⟨p,_,hp,f⟩ := x.fast
  have h := (x.len.add (.const 1)).mono (fun s => is_zero_slots (a s))
  have fee := (h.add (.const 1)).mul ((Small.const 3).mul (ticks h))
  apply Num.of_small h
  refine ⟨.snd (.app (.lam zeroBody) p),_,(hp.add fee).add (.const 3),?_⟩
  intro s c
  exact (Within.app .lam (f s c) (zero_body (repr _) le_rfl _)).right.mono (by unfold steps; omega)

theorem minimum (x : Num e w n) (y : Num e w k) : Num e w (fun s => min (n s) (k s)) :=
  (x.branch y x y).eq (fun _ => by split <;> omega)

theorem Vec.remFee (x : Vec e w a) (y : Vec e w f) :
    Num e w (fun s => (BitSparseSeedClock.rem (a s) (f s)).2) := by
  have k := y.depth.sub (.const 1)
  have u := y.take (k.add (.const 1))
  have z := u.reduceFee x k (x.length.sub k.num) (fun s => by simp)
  have d := y.length.num.add (.const 1)
  have t := minimum (k.num.add (.const 1)) y.length.num
  have q := (((d.add t).add (x.length.num.add (.const 1))).add z).add (.const 1)
  apply (y.depth.num.branch (.const 0) (d.add (.const 1)) q).eq
  intro s
  simp only [depth_eq,BitSparseSeedClock.rem,BitSparseSeedClock.degree_run,take_run]
  cases SparseBitGcd.degree? (f s) <;> simp

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.Vec.remFee
