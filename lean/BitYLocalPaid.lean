module

public import BitYLocalAll
public import BitYLocalPrime
public import BitYLocalBinary
public import BitYFilterPaid
public import BitYPrivateClassBudgetRate

@[expose] public section

/-! Complete visit and selector receipts for the prime-power
tables on the guarded private route. This supplies TableCosts,
including the physical filter, without a separate local-root
timing hypothesis. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}
open BitYResume (Request)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)

def localFee (W b n : ℕ) :=
  OddPrime.fee W b n+Two.build W+unitCost W+180

def localQuery (W : ℕ) := OddPrime.query W+Two.query W

theorem single_work (odd : Odd N) (hp : p.Prime) (hp' : p.size ≤ W)
    (he : e ≤ W) (hpw : (p^e).size ≤ W) (hd : (disc N).natAbs.size ≤ W)
    (b n : ℕ) : Work (disc N) p e b n (localQuery W) (localFee W b n) := by
  intro bits ρ
  let v := oneEnv (disc N) p e b n bits ρ
  have a := idx 6 (num p) (env:=v) rfl
  have q := OddPrime.eq_test (relax hp') a (Within.literal (y:=num 2))
  rw [OddPrime.shape]
  by_cases h : p=2
  · subst p
    rw [decide_eq_true (Eq.refl 2)] at q
    obtain ⟨x,y,hx,hb⟩ := Two.go odd he hpw hd b n bits ρ
    exact ⟨x,y,(choose_yes OddPrime.program q hx).mono (by unfold localFee; omega),
      hb.mono (by unfold localQuery; omega)⟩
  · let : Fact p.Prime := ⟨hp⟩
    rw [decide_eq_false h] at q
    obtain ⟨x,y,hx,hb⟩ := OddPrime.run hp' he hpw hd b n bits ρ
    exact ⟨x,y,(choose_no OddPrime.binary q hx).mono (by unfold localFee; omega),
      hb.mono (by unfold localQuery; omega)⟩

def width (N : ℕ) := room N+N.size+4
def selectFee (N : ℕ) := localQuery (width N)
def setupFee (N : ℕ) (L : Limits) :=
  Build.cost (localFee (width N) L.blocks L.trials) (room N)+100

theorem prepare_paid (odd : Odd N) (L : Limits) :
    Prep N L (BitYPick.bounded N (selectFee N)) (setupFee N L) := by
  have hd : (disc N).natAbs.size ≤ 2+N.size := by
    unfold disc
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,show (3:ℤ).natAbs=3 by decide]
    exact BitYArithmetic.size_mul 3 N
  apply Build.full
  intro f hp he hu
  apply single_work odd f.prime <;> unfold width <;> omega

theorem width_rate {X : ℕ → Type} : Rate (X:=X) 0 (fun N _ => width N) := by
  have r := BitYCarried.span_rate (BitYPrivate.class_scale_rate (X:=X))
  exact (r.add Rate.bits).add (Rate.c 4)

theorem selectFee_rate {X : ℕ → Type} : Rate (X:=X) 0 (fun N _ => selectFee N) :=
  (OddPrime.query_rate width_rate).add (Two.query_rate width_rate)

theorem price_rate {X : ℕ → Type} (k : ℕ) :
    Rate (X:=X) 0 (fun N _ => setupFee N (drawLimits N (raw k N))) := by
  have c := Rate.c (X:=X)
  have r := BitYCarried.span_rate (BitYPrivate.class_scale_rate (X:=X))
  have w := width_rate (X:=X)
  have o := OddPrime.fee_rate w (BitYPrivate.raw_draw_block_rate k) (BitYPrivate.raw_draw_trial_rate k)
  have h := (((o.add (Two.build_rate w)).add (unit_rate w)).add (c 180)).add (c 1400)
  exact ((r.left h).add (c 500)).add (c 100)

theorem tableCosts (k : ℕ) : BitYLast.Private.TableCosts k := by
  refine ⟨_,_,_,price_rate (X:=Request k) k,selectFee_rate (X:=Request k),
    BitYFilter.price_rate (X:=Request k),Filter.Eventually.of_forall ?_⟩
  intro N q
  exact ⟨prepare_paid q.odd _,BitYFilter.paid N⟩

theorem localCosts (k : ℕ) : BitYLast.Private.LocalCosts k :=
  BitYLast.Private.selection (tableCosts k)
end BitYLocal

#print axioms BitYLocal.prepare_paid
#print axioms BitYLocal.tableCosts
#print axioms BitYLocal.localCosts
