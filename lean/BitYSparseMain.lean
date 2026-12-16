module

public import BitYSparsePrivateFrame
public import LateInternalReturnedCoordinates

@[expose] public section

/-! On every reached main field, all main commitments fit the word
budget through the top route and the scheduled binary depth. -/
namespace BitYSparse
open Filter IntegerInputScales
open NativeLateMainSchedule (levelBits width sourceWidth)
open FifthIncomingNormalization (M)
open FifthIncoming (fieldPrimes offsets)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open BitPrivateNumberSchedule (top schedule)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def mainBits (N : ℕ) := 4*N.size+8
def mainWord (N : ℕ) := budget N (mainBits N) (N.size.size+1)

theorem all_widths {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ,
      (width k N (levelBits k N j)).size ≤ mainBits N ∧ levelBits k N j+1 ≤ mainBits N := by
  filter_upwards [LateInternalReturnedCoordinates.rawWidth late] with N raw
  have aux (i : ℕ) :
      FifthWindowCase.boxBits (levelBits k N (i+1)) (NativeLateMainSchedule.baseBits k N) ≤ 2*N.size :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (raw i)
  intro j
  unfold width NativeLateMainSchedule.widthBits mainBits
  rw [Nat.size_pow]
  cases j with
  | zero =>
    have h := aux 0
    rw [levelBits]
    have top : FifthWindowCase.topBits N ≤ N.size :=
      (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    unfold FifthWindowCase.boxBits at h ⊢
    omega
  | succ j =>
    have h := aux j
    unfold FifthWindowCase.boxBits at h ⊢
    omega

theorem private_price {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {n m : ℕ} (D : Data k N n m)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers),
    PrivateBound D rh grh a (mainWord N) := by
  filter_upwards [all_widths late,FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 16]
    with N widths big
  intro inst n m D rh grh a
  let Q := D.z.val.1.1
  let r := D.z.val.1.2
  have geom : Q∈fieldPrimes (M N) ∧ r∈offsets (M N) :=
    Finset.mem_product.mp (Finset.mem_sigma.mp D.z.property).1
  have room (j : ℕ) : Width (M N) (width k N (levelBits k N j)) Q r (mainBits N) :=
    ⟨geom.1,geom.2,le_trans big (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))), (widths j).1⟩
  have pos := Nat.pos_of_ne_zero (NeZero.ne N)
  have internal : MainWidths N Q r (mainBits N) (schedule k N) := by
    rw [BitPrivateNumberSchedule.schedule_eq pos]
    exact fun j=>⟨room (j+1),(widths (j+1)).2,rfl⟩
  have source (i : Fin 5) : Width (top k N i).fieldSize (top k N i).width Q r (mainBits N) := by
    rw [BitPrivateNumberSchedule.top_eq pos]
    exact room (MainRoutedSchedule.route i)
  have guard : 3*N.size<mainBits N := by unfold mainBits; omega
  intro p prime _ x y word hit
  unfold privateTrial BitPrivateSinglePrime.single BitPrivateSinglePrime.source at hit
  dsimp only at hit
  have ok := top_frame rh grh BitCantorBudgetedTrial.execute N Q r p (top k N (BitPrivateSinglePrime.slot N p))
    (FifthSourcePairCase.fixed n Q r (D.main.base.c Q r) (D.main.base.e Q r)) D.z.val.2
    (a none).bad (fun q s => BitPrivateRecursiveInput.launch rh grh BitCantorBudgetedTrial.execute N Q r
      (schedule k N) (MainParentChildIncidences.tapeForm Q r
        (FifthSourcePairCase.fixed n Q r (D.main.base.c Q r) (D.main.base.e Q r)) D.z.val.2)
      (a none).bad N.size.size (MainRoutedSchedule.route (BitPrivateSinglePrime.slot N p)) q s)
    (mainBits N) N.size.size prime.pos (source _) guard
    (fun q s=>launch _ _ _ _ _ _ _ _ _ _ internal guard _ _ q s)
  have h := Yields.map (Q:=Short (mainWord N)) (f:=Prod.snd) ok (fun _ h=>h)
  exact h (.row word) x y hit

namespace Small
variable {f g : ℕ→ℕ}

theorem pairs (h : Small f) : Small (fun N=>pairBits (f N)) :=
  ((h.add (const 1)).add (h.add (const 1))).add (const 1)

theorem factors (h : Small f) : Small (fun N=>factorsBits (f N)) :=
  (h.mul (h.pairs.add (const 1))).add (const 1)

theorem atom (h : Small f) : Small (fun N=>atomBits (f N)) :=
  (h.pairs.add ((h.factors.add ((h.pairs.add h.factors).add (const 1))).add (const 1))).add (const 1)

theorem localFee (h : Small f) : Small (fun N=>atomBits (f N)+f N+10) :=
  (h.atom.add h).add (const 10)

theorem main : Small mainWord := by
  have multiplier : Small LateInternalOverhead.multiplier := LateInternalOverhead.multiplierRate
  have pow : Small (fun N=>(N.size+2)^N.size.size) := by
    refine multiplier.mono (Filter.Eventually.of_forall fun N=>Nat.pow_le_pow_left ?_ _)
    nlinarith
  have b : Small mainBits := ((const 4).mul size).add (const 8)
  unfold mainWord budget
  simp only [pow_succ]
  exact (pow.mul (size.add (const 2))).mul b.localFee

end Small
end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.private_price
set_option linter.hashCommand false in
#print axioms BitYSparse.Small.main
