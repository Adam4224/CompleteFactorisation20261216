module

public import BitYFlagRetry
public import BitYFlagTrialWidth
public import BitYFlagLaunchRate
public import BitYPublicTransaction
import all BitPublicPivotCursor

@[expose] public section

/-! The sole remaining transaction hypothesis is at the actually decoded
point, in its installed environment. The tree cost for reaching it and
the source debit for invoking its children have independent proofs. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitYFlagTrial (width once_width ReachedVisits)
open FifthIncoming (fieldPrimes offsets)
open BitYFlagPublic (Visit)
open BitYFlagPhysical (auxPrice)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
variable {C : Context} {R : Frame} {m : Mode} {child : Child C.N} {u g : T}
  {W K L H N : ℕ}

noncomputable def Kernel (C : Context) (L : ℕ) :=
  ∀ R ∈ C.S.first :: C.S.tail, ∀ t, RFrame R t →
    ∀ (m : Mode), 0 < m.prime → m.prime ≤ R.parent → ∀ u (h : RMode m u),
    ∀ (child : Child C.N) g H, ChildCalls True child g H → Mounted.Present C R child →
    ∀ bits ρ xs rank tail, (read (strip C R m) xs).2=some (rank,tail) →
      (args C R m child rank.val u g h).Point
        (resumeEnv C R m rank.val u g (.pair (input C t u g bits) ρ)) tail L H

noncomputable def span (k N K L : ℕ) :=
  8*Go.width k N + N.size + N.size + K + L + width k N
noncomputable def priceAt (k N K L : ℕ) :=
  let z := span k N K L
  setup (Go.width k N) + retryCost (prefixLimit z) (rankLimit z) (width k N)

theorem shaped (same : C.S=mount k C.N) (fee : C.fee=0) (tick : C.tick=0)
    (hq : C.Q∈fieldPrimes C.S.height) (hr : C.r∈offsets C.S.height)
    (heights : (mount k C.N).height≤C.N ∧ (mount k C.N).base≤C.N ∧
      ∀ x : BitYPivot.Level k C.N,x.val.width≤C.N ∧ x.val.child≤C.N ∧
        x.val.parent.size≤BitYSparse.auxBits k C.N)
    (degree : C.n ≤ C.N.size)
    (coef : ∀ l : Fin (C.n+1), Call C.v (num l.val) (integer (C.F l)) K)
    (field : ∀ l, (C.F l).natAbs.size ≤ C.N.size)
    (kernel : Kernel C L) :
    ReachedVisits entry C (priceAt k C.N K L) := by
  intro R mem t rt m hp le u hu child g H hc present bits ρ
  have member : R∈BitYPivot.levels k C.N := by rw [BitYPivot.levels,←same]; exact mem
  let W := Go.width k C.N
  have p : m.prime.size≤W :=
    ((Nat.size_le_size le).trans (heights.2.2 ⟨R,member⟩).2.2).trans (Nat.le_add_left _ _)
  have v : R.width.size≤W :=
    (Nat.size_le_size (heights.2.2 ⟨R,member⟩).1).trans (Nat.le_add_right _ _)
  have h : C.S.height.size≤W := by
    rw [same]
    exact (Nat.size_le_size heights.1).trans (Nat.le_add_right _ _)
  have init := launch C rt hu hp g bits ρ
  refine ⟨_,init.mono ((enough hq hr hp p v h).trans (Nat.le_add_right _ _)),?_⟩
  intro xs
  let s := strip C R m
  have q := (BitYFlagPhysical.ranges hq hr).1.trans h
  have r := (BitYFlagPhysical.ranges hq hr).2.trans h
  have d : digits s ≤ 2*W :=
    (BitAuxiliaryPaidTrial.count_digits m _ _ _ _ hp hq hr).trans (Nat.mul_le_mul_left 2 v)
  have hsize : Floor.Strip.size s ≤ 6*W := by
    have z := (BitYPre.residue_width hp (LateAuxiliaryFloorRank.residue C.Q C.r m)).trans p
    dsimp only [s,Floor.Strip.size,strip]
    omega
  have z := once_width C same fee tick hq hr mem hp le present xs
  let M := span k C.N K L
  have lim : Floor.Strip.size s+digits s ≤ M := by
    dsimp only [M,span,W] at *
    omega
  have enoughRank (rank : Fin (2^digits s)) (tail : List Bool)
      (_ : (read s xs).2=some (rank,tail)) :
      let a := args C R m child rank.val u g hu
      (a.answer tail).1.size≤width k C.N → a.work C.N.size K L tail≤rankLimit M := by
    intro a room
    have rankBound : rank.val.size ≤ digits s := Nat.size_le.mpr rank.isLt
    apply (Nat.le_add_right _ 30).trans
    apply rank_limit_of_answer a tail
    change Floor.Strip.size s+rank.val.size+C.n+C.N.size+K+L+(a.answer tail).1.size≤M
    dsimp only [M,span,W] at *
    omega
  obtain ⟨y,pay⟩ := retry hu coef field z (kernel R mem t rt m hp le u hu child g H hc present
    bits ρ xs) enoughRank
  refine ⟨y,pay.mono (Nat.add_le_add_right ?_ _)⟩
  refine le_trans ?_ (Nat.le_add_left (retryCost (prefixLimit M) (rankLimit M) (width k C.N)) (setup W))
  have payPrefix := prefix_limit s lim
  change retryCost (prefixCost s) (rankLimit M) _ ≤ retryCost (prefixLimit M) (rankLimit M) _
  unfold retryCost
  omega

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.shaped
