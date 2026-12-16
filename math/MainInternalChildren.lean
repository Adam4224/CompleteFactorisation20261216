module

public import MainInternalNumerical
public import MainActualRecursiveTree

@[expose] public section

/-! Astra 6.2. Every unresolved prime in the verified quotient norm of a
clean internal point gives a marked good child on the identical tape,
or is already a proper input factor. -/
noncomputable section
namespace MainInternalChildren
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainActualDescentDepth OriginalMainRootedResidual OriginalMainLocalCount
open MainParentChildExchange MainParentChildIncidences MainReciprocalChildSum FifthIncomingPublic
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 2900000

theorem denominatorGap : ∀ᶠ N : ℕ in atTop,∀ e,baseBits N≤e → e≤firstBits N →
    2^step N e≤ internalWidth N e/2 := by
  filter_upwards [half,FifthNumericalDebit.bitsTop.eventually_ge_atTop 100] with N shrink base
  intro e low high
  have a:=shrink e low high
  have b : baseBits N≤step N e := le_max_left _ _
  have t : step N e+1≤boxBits e (baseBits N) := by unfold boxBits; omega
  have pw:=Nat.pow_le_pow_right (by decide : 0<2) t
  change 2^step N e≤2^boxBits e (baseBits N)/2
  rw [pow_succ] at pw
  omega

theorem point : ∀ᶠ N : ℕ in atTop,∀(e n p : ℕ) (A : BaseFamily N n) (s : ZMod p),
    baseBits N≤e → e≤firstBits N → 0<N → ¬N.Prime →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),xs.length=n+2 →
    marked Q r (fieldForm A Q r) s xs →
    let θ:=printedTheta N e
    let V:=internalWidth N e
    let S:=carrier (y N) (M N) V Q r
    let Y:=2^step N e
    let F:=tapeForm Q r (fieldForm A Q r) xs
    ∀(bad : MainActualRecursiveMass.Mask) (v : ℕ×ℕ),
      v∈DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
        (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>bad q.val) Q r xs) →
      ∀q : ℕ,q.Prime → 2^baseBits N<q → q≤Y → q∣FieldIncidences.norm F v/p →
      (1<q ∧ q<N ∧ q∣N) ∨
      let t : ZMod q:=(v.1:ZMod q)*(v.2:ZMod q)⁻¹
      marked Q r (fieldForm A Q r) t xs ∧ ¬bad q Q r t xs := by
  filter_upwards [denominatorGap,widthHeight] with N gap height
  intro e n p A s lo hi pos nonprime Q hQ r hr xs len mark θ V S Y F bad v hv q qp base cap divides
  by_cases factor : q∣N
  · have ne : q≠N := fun eq=>nonprime (eq ▸ qp)
    exact Or.inl ⟨qp.one_lt,lt_of_le_of_ne (Nat.le_of_dvd pos factor) ne,factor⟩
  right
  letI : Fact q.Prime:=⟨qp⟩
  let t : ZMod q := (v.1:ZMod q)*(v.2:ZMod q)⁻¹
  have tval : FieldIncidences.slope q v=t.val := rfl
  have qY : Y≤V/2:=gap e lo hi
  have qQ : q<Q := (cap.trans (qY.trans (Nat.div_le_self _ _))).trans_lt
    ((height e lo hi).trans_lt (fieldPrimeData hQ).2.1)
  have qJ : q∈childPrimes N e θ:=mem_filter.mpr ⟨mem_Ioc.mpr ⟨base,cap⟩,qp⟩
  simp only [DescendantRecurrence.clean,mem_filter] at hv
  have vc:=hv.1
  simp only [FieldIncidences.candidates,FieldIncidences.parents,mem_filter] at vc
  have vs:=vc.1.1
  simp only [S,carrier,mem_filter,mem_product] at vs
  have den:=denominatorData vs.1.2
  have bq:=primeCoprime qp den.1 ((cap.trans qY).trans_lt den.2.1)
  have atC : FieldIncidences.atChild F p q t.val v:=⟨bq.symm,tval,divides⟩
  have occ : 0<FieldIncidences.X F S Y p s.val q t.val:=card_pos.mpr ⟨v,mem_filter.mpr ⟨hv.1,atC⟩⟩
  have anchor : FieldIncidences.evaluation (fieldForm A Q r) (r,Q)=(N:ℤ) := by
    rw [fieldForm_at A hQ hr]; exact (A Q hQ r hr).evaluation
  have markedChild:=completeChildMark (fieldForm A Q r) S Y s t xs len mark
    (primeCoprime qp (fieldPrimeData hQ).1 qQ).symm factor anchor occ
  have kept:=hv.2 q qJ t.val (mem_range.mpr (ZMod.val_lt t)) atC
  simp only [childBadNat,dif_pos qJ,ZMod.natCast_zmod_val] at kept
  exact ⟨markedChild,kept⟩
end MainInternalChildren
#print axioms MainInternalChildren.point
