module

public import BitYSourceSingle
public import BitYSparseMain

@[expose] public section

/-! The geometric estimate applies to the same two forms as the
launch program. The extra four levels allow all five starting routes
in the statement uniform over recursive stack frames. -/
namespace BitYSource.Allowance
open BitXCode BitYCost
open BitYBackend (Rate Cost)
open BitPrivateRecursiveInput (Schedule)
open BitPrivateNumberSchedule (schedule frame level top)
open LateInternalChargedWork (poly)
open LateInternalOverhead (multiplier)
open BitYSource.Rank.Region (overhead scale innerCount outerCount)
open BitYSource.Climb (amount step move toll)
open BitYSource.Start (setup)
open Filter
open IntegerInputScales (H)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
noncomputable section

variable {N k h j M W D : ℕ}

open NativeLateMainSchedule (levelBits width)
open FifthIncoming (fieldPrimes offsets)
open BitYSparse (mainBits mainWord budget Width MainWidths)
open BitCantorBudgetedTrial (execute)

def short (N : ℕ) := budget N (mainBits N) (N.size.size+5)

structure Geometry (k N Q r : ℕ) : Prop where
  internal : MainWidths N Q r (mainBits N) (schedule k N)
  outer : ∀ i, Width (top k N i).fieldSize (top k N i).width Q r (mainBits N)
  room : 3*N.size < mainBits N

theorem geometry {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, 0<N → ∀ {Q r : ℕ}, Q∈fieldPrimes (FifthIncomingNormalization.M N) →
      r∈offsets (FifthIncomingNormalization.M N) → Geometry k N Q r := by
  filter_upwards [BitYSparse.all_widths late,
    FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 16] with N widths big
  intro pos Q r hq hr
  have room (j : ℕ) : Width (FifthIncomingNormalization.M N)
      (width k N (levelBits k N j)) Q r (mainBits N) :=
    ⟨hq,hr,le_trans big (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))), (widths j).1⟩
  constructor
  · rw [BitPrivateNumberSchedule.schedule_eq pos]
    exact fun j=>⟨room (j+1),(widths (j+1)).2,rfl⟩
  · intro i
    rw [BitPrivateNumberSchedule.top_eq pos]
    exact room (MainRoutedSchedule.route i)
  · unfold mainBits; omega

theorem short_rate {X : ℕ→Type} : Rate 0 (fun N (_:X N)=>short N) := by
  have eq (N : ℕ) : short N=mainWord N*(N.size+2)^4 := by
    unfold short mainWord budget
    rw [show N.size.size+5=N.size.size+1+4 by omega,pow_add]
    ring
  simp only [eq]
  exact (Rate.small BitYSparse.Small.main).left ((Rate.bits.add (.c 2)).pow 4)

theorem thin (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : Rank.Region N) (geom : Geometry k N a.Q a.r) (h j : ℕ) (len : h+j≤N.size.size+5) :
    Climb.Thin (Climb.recursor rh grh a (schedule k N) h j) (short N) := by
  intro p prime _ t bits w r hit
  have ok := BitYSparse.recurse rh grh execute N a.Q a.r (schedule k N) a.F a.bad
    (mainBits N) geom.internal geom.room h j p t prime.pos
  have y := ok (.row w) bits r hit
  exact (BitFlagScan.length_le BitFlagScan.atom w).trans
    (Nat.le_trans y (BitYSparse.budget_mono N (mainBits N) (by omega : h≤N.size.size+5)))

theorem word {Q r n : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (geom : Geometry k N Q r) :
    WordLimit (single rh grh N Q r (top k N) (schedule k N) f xs bad) (mainWord N) := by
  intro p prime _ x y w hit
  unfold single BitPrivateSinglePrime.single BitPrivateSinglePrime.source at hit
  dsimp only at hit
  have ok := BitYSparse.top_frame rh grh execute N Q r p (top k N (BitPrivateSinglePrime.slot N p))
    f xs bad (fun q s=>BitPrivateRecursiveInput.launch rh grh execute N Q r (schedule k N)
      (MainParentChildIncidences.tapeForm Q r f xs) bad N.size.size
      (MainRoutedSchedule.route (BitPrivateSinglePrime.slot N p)) q s)
    (mainBits N) N.size.size prime.pos (geom.outer _) geom.room
    (fun q s=>BitYSparse.launch _ _ _ _ _ _ _ _ _ _ geom.internal geom.room _ _ q s)
  have h := BitYSparse.Yields.map (Q:=BitYSparse.Short (mainWord N)) (f:=Prod.snd) ok (fun _ h=>h)
  exact h (.row w) x y hit

end
end BitYSource.Allowance
set_option linter.hashCommand false in
#print axioms BitYSource.Allowance.word
