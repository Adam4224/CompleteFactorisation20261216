module

public import BitYSparseLog

@[expose] public section

/-! Accounting on one actually reached sparse call. The only local
volume estimates needed from the two descent routines concern the
single committed word of each completed call. -/
namespace BitYSparse
open LateOpenedProbePayoff (Data)
open ReachedEveryProbeTable (caps)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm pivot needed)
open BitAuxiliaryNumberSchedule (mount)
open BitPublicSparseReserve (pack)
open NativePhysicalPrepared (Returned)
open BitFlagScan (scan)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 21000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))
  (form : SourceForm D)

def Entered (log : Returned (Raw (k:=k) (N:=N))) (ws : PivotData D) (tail : List Bool) : Prop :=
  ∃ pos bits shared obs kept scalars middle,
    BitPrivatePaidPublic.capture D a rh grh pos bits =
      (some (shared,.returned obs kept .rows scalars),middle) ∧
    readSlotsWith k N kept=some log ∧
    (pivot D rh grh 0 (mount k N) a form (needed (k:=k) (N:=N) (mount k N) log) middle).2 =
      some (.row ws,tail)

def PrivateBound (w : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ N → ∀ x y word,
    privateTrial D rh grh a p x=some (.row word,y) → wordBits word ≤ w

def AuxiliaryBound (w : ℕ) : Prop :=
  ∀ p : ℕ, 0<p → ∀ i x y word,
    (fieldTrial D rh grh a form p x).2=some (.row (i,word),y) → wordBits word ≤ w+p.size

def peakBound (b w : ℕ) := field_bits b + (w+rowBits b w+5)+3

theorem profile (log : Returned (Raw (k:=k) (N:=N))) (ws : PivotData D) (tail : List Bool)
    (seen : Entered D rh grh a form log ws tail)
    (w : ℕ) (privateOk : PrivateBound D rh grh a w) (aux : AuxiliaryBound D rh grh a form w)
    (fields : ∀ i,(BitFlagScan.field (ReachedEveryProbeTable.family D out) i).bits ≤ field_bits N.size) :
    let rows := numericalRows k N log
    let pivots := pack D ws
    let F := BitPublicResidentField.family D out a known
    rows.length+pivots.length ≤ (caps D out).rows*(1+rowBits N.size w) ∧
      (scan F rows pivots).1 ≤ peakBound N.size w := by
  intro rows pivots F
  obtain ⟨pos,bits,shared,obs,kept,scalars,middle,hit,read,reply⟩ := seen
  obtain ⟨bound,origin⟩ := captured D out rh grh a known pos bits (congrArg Prod.fst hit) log read
  let v := rowBits N.size w
  have vol (x) (hx : x∈log) : volume x.2≤v := origin_price (origin x hx) privateOk
  obtain ⟨pvt,each⟩ := pivot_log D rh grh a form log middle tail ws reply v vol
  have casted : rows.length=log.length ∧ ∀ x∈rows,volume x.2≤v :=
    cast_rows (BitPrivateInitializedSlot.raw_eq pos k).symm log v vol
  constructor
  · change rows.length+(pack D ws).length ≤ _*(1+v)
    rw [casted.1,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add bound (pvt.trans (Nat.mul_le_mul_right v bound))
  · unfold F
    rw [resident_eq D out a known rh grh]
    have floor : 3≤peakBound N.size w := Nat.le_add_left _ _
    apply max_le
    · apply peak_le _ _ _ floor
      intro x hx
      have h := casted.2 x hx
      have f := fields none
      change (BitFlagScan.field _ none).bits+volume x.2+1 ≤ field_bits N.size+(w+v+5)+3
      omega
    · apply peak_le _ _ _ floor
      intro z hz
      obtain ⟨one,pos',label,i,x,y,source⟩ := each z hz
      have ha := aux z.1.1 pos' i x y z.2.2 source
      have f := fields (some z.2.1)
      have h : volume [(z.1,z.2.2)] ≤ wordBits z.2.2+5 := by
        rw [show z.1=(z.1.1,1) by exact Prod.ext rfl one]
        exact pivot_price
      change (BitFlagScan.field _ (some z.2.1)).bits+volume [(z.1,z.2.2)]+1 ≤ field_bits N.size+(w+v+5)+3
      omega

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.profile
