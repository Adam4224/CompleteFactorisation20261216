module

public import LateInternalPhysicalDebit
public import LateInternalProfile

@[expose] public section

/-! Astra 6.2. Every above-terminal prime divisor of an actual clean
rounded internal candidate has a good child root on that same tape. -/
noncomputable section
namespace LateInternalPhysicalLink

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open MainParentChildIncidences FifthIncomingPublic
open MainPrivateGenusLimit (Rough)
open LateInternalPhysicalDebit LateInternalPhysicalIncidence LateInternalPhysicalExchange
open scoped Classical BigOperators Topology

set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

theorem denominatorGap {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀e,eligible k N e →
    2^cut k N e≤width k N e/2 := by
  filter_upwards [reserveReady late] with N ready
  intro e ok
  have le := Nat.pow_le_pow_right (by decide : 0<2) (widthGap late ready.1 ok.1 ready.2.1)
  change 2^(cut k N e+1)≤width k N e at le
  rw [pow_succ] at le
  omega

theorem point {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,
    Rough N → ∀e,eligible k N e → ∀(n p : ℕ) {B₂ : Polynomial (ZMod 2)}
    (A : BaseFamily N n (M N) B₂) (_large : 64≤N.size) (bad : Bad k N)
    (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀(xs : List (Option ℤ)),xs.length=n+2 → ∀s : ZMod p,marked Q r (A.form Q r) s xs →
    ∀v∈clean e bad (A.form Q r) Q r xs p s,
    ∀q : ℕ,q.Prime → 2^lower k N<q →
      q∣FieldIncidences.norm (tapeForm Q r (A.form Q r) xs) v/p →
      ∃ child : Child k N e,child.val=q ∧
        let t : ZMod child.val:= (v.1:ZMod child.val)*(v.2:ZMod child.val)⁻¹
        marked Q r (A.form Q r) t xs ∧ ¬bad child.incoming Q r t xs := by
  filter_upwards [denominatorGap late,LateInternalProfile.actual late,
    NativeLateMainRootTape.legalRoot late,NativeLateMainAccepted.singleIndex late 1 zero_lt_one]
    with N gap depths roots cap
  intro rough e ok n p B₂ A large bad Q r hQ hr xs len s mark v hv q qp qb divides
  let f := A.form Q r
  let F := tapeForm Q r f xs
  let V := width k N e
  let S := carrier (y N) (M N) V Q r
  let Y := 2^cut k N e
  letI : Fact q.Prime := ⟨qp⟩
  letI : NeZero q := ⟨qp.ne_zero⟩
  have hv' : v∈DescendantRecurrence.clean F S Y p s.val (children k N e) (badNat e bad Q r xs) := hv
  obtain ⟨vc,good⟩ := mem_filter.mp hv'
  have pv := (mem_filter.mp (mem_filter.mp vc).1).2
  have qY : q≤Y := Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp pv.2.2 q qp divides)
  have qE : q≤2^upper k N :=
    qY.trans (Nat.pow_le_pow_right (by decide) ((depths e ok).1.trans ok.2))
  have qL : q∈pool k N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨qb,qE⟩,qp⟩
  have qC : q∈children k N e := mem_filter.mpr ⟨qL,qY⟩
  let label : Child k N e := ⟨q,qC⟩
  let t : ZMod q := (v.1:ZMod q)*(v.2:ZMod q)⁻¹
  refine ⟨label,rfl,?_⟩
  have vs : v∈S := (mem_filter.mp (mem_filter.mp vc).1).1
  have den := denominatorData (mem_product.mp (mem_filter.mp vs).1).2
  have bq := primeCoprime qp den.1 ((qY.trans (gap e ok)).trans_lt den.2.1)
  have atC : FieldIncidences.atChild F p q t.val v := ⟨bq.symm,rfl,divides⟩
  have occ : 0<FieldIncidences.X F S Y p s.val q t.val := card_pos.mpr ⟨v,mem_filter.mpr ⟨vc,atC⟩⟩
  have qQ : q<Q := by
    have a := (roots label.incoming).2.2.1
    change q≤3*M N/4 at a
    exact a.trans_lt (fieldPrimeData hQ).2.1
  have notN : ¬q∣N := rough _ qp (cap label.incoming large).1
  have anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ) :=
    (A.valid Q hQ r hr).2.2.2.1
  have child := @MainParentChildExchange.completeChildMark n p q Q r N _ f S Y
    s t xs len mark (primeCoprime qp (fieldPrimeData hQ).1 qQ).symm notN anchor occ
  have kept := good q qC t.val (mem_range.mpr (ZMod.val_lt t)) atC
  simp only [badNat,dif_pos qC,ZMod.natCast_zmod_val] at kept
  exact ⟨child,kept⟩

end LateInternalPhysicalLink
