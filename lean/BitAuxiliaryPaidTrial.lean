module

public import BitAuxiliaryPaidPoint
public import BitAuxiliaryPaidReport
public import BitPrivateBoundedFront
public import BitPrivateInternalInput
public import BitSparsePacketReadClock

@[expose] public section

/-! Astra 6.2. The auxiliary trial pays its floor sums, binary prefix,
report walks and the children entered by its numerical gate. -/
namespace BitAuxiliaryPaidTrial

open BitAuxiliaryPaidDrive (Pay cursor ret bind map map_value bind_value billedCandidate)
open BitAuxiliaryPaidPoint (extra extra_value point point_value point_paid)
open BitAuxiliaryPaidReport (report report_value reportAllowance report_bound descend descend_value)
open BitPrivateBudgetedRank (Strip floorUnitPrice)
open BitPrivateStripFloorPrice (prefixMeter prefix_value prefix_bound)
open BitPrivateStripDecodePrice (decode decode_value decode_bound debitLimit)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedFrame (Mode)
open LateAuxiliaryFloorRank (residue)

set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

def prefixPay (s : Strip) (n : ℕ) : Pay (Fin (2^n)) := fun w=>
  let r := BitSparsePacketReadClock.word n w
  ((BitPrivateBudgetedRank.width s+1)^2*r.2,
    r.1.map fun (z,tail)=>(⟨KalaiExactCoin.value n z,KalaiExactCoin.value_lt n z⟩,tail))

theorem prefixPay_value (s : Strip) (n : ℕ) : cursor (prefixPay s n)=SmallFactorStreamedTrials.digitInput n := by
  funext w
  simp only [cursor,prefixPay,BitSparsePacketReadClock.word_value,SmallFactorStreamedTrials.digitInput,
    SmallFactorStreamedTrials.transform,SmallFactorStreamedTrials.thenRead]
  cases KalaiExactCoin.readWord n w with
  | none => rfl
  | some z => cases z; rfl

def count (s : Strip) : ℕ×ℕ :=
  if PhysicalStripFibres.low s.M s.V ≤ PhysicalStripFibres.high s.M s.V then
    let f := prefixMeter s.q s.M s.V s.Q s.r s.slope (PhysicalStripPrefix.length s.V)
    (f.1,(floorUnitPrice s)*f.2+1)
  else (0,1)

theorem count_value (s : Strip) : (count s).1=BitAuxiliaryTrialCursor.population s.q s.M s.V s.Q s.r s.slope := by
  by_cases fit : PhysicalStripFibres.low s.M s.V≤PhysicalStripFibres.high s.M s.V
  · simp only [count,BitAuxiliaryTrialCursor.population,if_pos fit,prefix_value]
    rfl
  · simp only [count,BitAuxiliaryTrialCursor.population,if_neg fit]

def countAllowance (s : Strip) : ℕ := floorUnitPrice s*(8*(s.Q*s.q).size+11)+1

theorem count_bound (s : Strip) : (count s).2≤countAllowance s := by
  unfold count countAllowance
  split
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (prefix_bound _ _ _ _ _ _ _)) _
  · exact Nat.le_add_left _ _

def divide (q x : ℕ) : ℕ := if x%q=0 then x/q else 0

theorem divide_value (q x : ℕ) : divide q x=(if q∣x then x/q else 0) := by
  simp only [divide,Nat.dvd_iff_mod_eq_zero]

def rationalArg (q Q r : ℕ) (v : ℕ×ℕ) : ℕ := divide q (r*v.2-Q*v.1)

theorem rationalArg_value (q Q r : ℕ) (v : ℕ×ℕ) :
    rationalArg q Q r v=AuxiliaryExecutedArguments.rational q Q r v := by
  exact divide_value q (r*v.2-Q*v.1)

def algebraicArg {n : ℕ} (q : ℕ) (F : FieldIncidences.Form n) (v : ℕ×ℕ) : ℕ :=
  divide q (BitPrivateInternalInput.norm F v)

theorem algebraicArg_value {n : ℕ} (q : ℕ) (F : FieldIncidences.Form n) (v : ℕ×ℕ) :
    algebraicArg q F v=AuxiliaryExecutedArguments.algebraic q F v := by
  simp only [algebraicArg,divide_value,BitPrivateInternalInput.norm_eq,AuxiliaryExecutedArguments.algebraic]

def atRank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee N y Y : ℕ) (s : Strip)
    (m : Mode) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) (rank : ℕ) : Pay (Result N Unit) :=
  let d := decode s.q s.M s.V s.Q s.r s.slope rank
  extra (floorUnitPrice s*d.2) <|
    match d.1 with
    | none => ret (BitAuxiliaryTrialCursor.failed N)
    | some v =>
      let a := rationalArg m.tag s.Q s.r v
      let b := algebraicArg m.parent F v
      point fee N m.prime y Y a b v (report rh grh fee N y a) (report rh grh fee N Y b)
        (descend y (N.size+1) bad child v)

theorem atRank_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee N M V y Y : ℕ) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) (rank : ℕ) :
    cursor (atRank rh grh fee N y Y ⟨m.prime,M,V,Q,r,(residue Q r m).val⟩ m F bad child rank)=
      BitAuxiliaryTrialCursor.atNumbers rh grh N M V y Y m Q r F bad (fun q z=>cursor (child q z)) rank := by
  unfold atRank BitAuxiliaryTrialCursor.atNumbers
  simp only [decode_value,extra_value]
  cases PhysicalStripRank.decode m.prime M V Q r (residue Q r m).val rank with
  | none => rfl
  | some v =>
    change cursor (point fee N m.prime y Y _ _ v _ _ _)=_
    simp only [point_value,report_value,descend_value,rationalArg_value,algebraicArg_value,BitAuxiliaryTrialCursor.point]

def trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee N M V y Y : ℕ)
    (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) : Pay (Result N Unit) :=
  let s : Strip := ⟨m.prime,M,V,Q,r,(residue Q r m).val⟩
  let c := count s
  extra c.2 (bind (prefixPay s (c.1-1).size)
    (fun rank=>atRank rh grh fee N y Y s m F bad child rank.val))

theorem trial_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee N M V y Y : ℕ) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) :
    cursor (trial rh grh fee N M V y Y m Q r F bad child)=
      BitAuxiliaryTrialCursor.trialNumbers rh grh N M V y Y m Q r F bad (fun q z=>cursor (child q z)) := by
  simp only [trial,extra_value,bind_value,prefixPay_value,atRank_value,BitAuxiliaryTrialCursor.trialNumbers]
  rw [count_value]

def rankAllowance (s : Strip) : ℕ := floorUnitPrice s*debitLimit s.q s.V s.Q

def localAllowance (fee N y Y : ℕ) (s : Strip) : ℕ :=
  countAllowance s+(BitPrivateBudgetedRank.width s+1)^2*(2*s.V.size)+rankAllowance s+
    (3*fee+(fee+reportAllowance N y)+(fee+reportAllowance N Y))

theorem count_digits (m : Mode) (M V Q r : ℕ) (qp : 0<m.prime)
    (hq : Q∈FifthIncoming.fieldPrimes M) (hr : r∈FifthIncoming.offsets M) :
    ((count ⟨m.prime,M,V,Q,r,(residue Q r m).val⟩).1-1).size≤2*V.size := by
  let s : Strip := ⟨m.prime,M,V,Q,r,(residue Q r m).val⟩
  change ((count s).1-1).size≤2*V.size
  by_cases h : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V
  · have good := BitPrivateBoundedFront.cap (residue Q r m) qp hq hr h
    simpa only [count,s,if_pos h,BitPrivateBoundedFront.digits,BitPrivateBoundedFront.capacity] using good
  · simp only [count,s,if_neg h,Nat.zero_sub,Nat.size_zero,Nat.zero_le]

theorem atRank_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee N y Y K : ℕ)
    (s : Strip) (m : Mode) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) (rank : ℕ) (bits : List Bool)
    (kids : ∀q x w,(child q x w).1≤K) :
    let ran := atRank rh grh fee N y Y s m F bad child rank bits
    ran.1 ≤ rankAllowance s+(3*fee+(fee+reportAllowance N y)+(fee+reportAllowance N Y))+
      billedCandidate ran.2*((N.size+1)*K) := by
  let d := decode s.q s.M s.V s.Q s.r s.slope rank
  have cost : floorUnitPrice s*d.2≤rankAllowance s := Nat.mul_le_mul_left _ (decode_bound _ _ _ _ _ _ _)
  unfold atRank
  dsimp only
  change (extra (floorUnitPrice s*d.2) (match d.1 with
    | none=>ret (BitAuxiliaryTrialCursor.failed N)
    | some v=>
      let a := rationalArg m.tag s.Q s.r v
      let b := algebraicArg m.parent F v
      point fee N m.prime y Y a b v (report rh grh fee N y a) (report rh grh fee N Y b)
        (descend y (N.size+1) bad child v)) bits).1≤_
  cases h : d.1 with
  | none =>
    simp only [h,extra,ret,Nat.add_zero]
    exact cost.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  | some v =>
    let a := rationalArg m.tag s.Q s.r v
    let b := algebraicArg m.parent F v
    let branch := point fee N m.prime y Y a b v (report rh grh fee N y a)
      (report rh grh fee N Y b) (descend y (N.size+1) bad child v) bits
    have mapped (r : FifthPrintedGateWiring.Report) (w : List Bool) :
        (descend y (N.size+1) bad child v r w).1≤(N.size+1)*K :=
      BitAuxiliaryPaidReport.children_bound (fun q=>child q (FifthSourceIncidence.pointSlope q v)) K (N.size+1)
        (BitPrivateChildrenInput.childList y bad r.factors) (fun q=>kids q (FifthSourceIncidence.pointSlope q v)) w
    have p := point_paid fee N m.prime y Y a b (fee+reportAllowance N y)
      (fee+reportAllowance N Y) ((N.size+1)*K) v (report rh grh fee N y a)
      (report rh grh fee N Y b) (descend y (N.size+1) bad child v) bits
      (report_bound rh grh fee N y a) (report_bound rh grh fee N Y b)
      mapped
    simp only [h,extra]
    change floorUnitPrice s*d.2+branch.1≤rankAllowance s+
      (3*fee+(fee+reportAllowance N y)+(fee+reportAllowance N Y))+
      billedCandidate branch.2*((N.size+1)*K)
    change branch.1≤3*fee+(fee+reportAllowance N y)+(fee+reportAllowance N Y)+
      billedCandidate branch.2*((N.size+1)*K) at p
    omega

theorem trial_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee N M V y Y K : ℕ)
    (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) (bits : List Bool)
    (kids : ∀q x w,(child q x w).1≤K) (qp : 0<m.prime)
    (hq : Q∈FifthIncoming.fieldPrimes M) (hr : r∈FifthIncoming.offsets M) :
    let ran := trial rh grh fee N M V y Y m Q r F bad child bits
    ran.1≤localAllowance fee N y Y ⟨m.prime,M,V,Q,r,(residue Q r m).val⟩+
      billedCandidate ran.2*((N.size+1)*K) := by
  let s : Strip := ⟨m.prime,M,V,Q,r,(residue Q r m).val⟩
  let c := count s
  let w := (c.1-1).size
  have countPay : c.2≤countAllowance s := count_bound s
  have maxWidth : w≤2*V.size := count_digits m M V Q r qp hq hr
  have readPay : (prefixPay s w bits).1≤(BitPrivateBudgetedRank.width s+1)^2*(2*V.size) :=
    Nat.mul_le_mul_left _ ((BitSparsePacketReadClock.word_slots w bits).trans maxWidth)
  change (extra c.2 (bind (prefixPay s w) (fun rank=>atRank rh grh fee N y Y s m F bad child rank.val)) bits).1≤
    localAllowance fee N y Y s+
      billedCandidate (extra c.2 (bind (prefixPay s w) (fun rank=>atRank rh grh fee N y Y s m F bad child rank.val)) bits).2*((N.size+1)*K)
  simp only [extra,BitAuxiliaryPaidDrive.bind]
  generalize prefixPay s w bits = read at readPay ⊢
  obtain ⟨reading,result⟩ := read
  cases result with
  | none =>
    change c.2+reading≤localAllowance fee N y Y s+1*((N.size+1)*K)
    apply le_trans (Nat.add_le_add countPay readPay)
    unfold localAllowance
    exact (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  | some hit =>
    obtain ⟨rank,tail⟩ := hit
    have run := atRank_bound rh grh fee N y Y K s m F bad child rank.val tail kids
    let next := atRank rh grh fee N y Y s m F bad child rank.val tail
    have readExact : reading≤(BitPrivateBudgetedRank.width s+1)^2*(2*s.V.size) := readPay
    change c.2+(reading+next.1)≤localAllowance fee N y Y s+billedCandidate next.2*((N.size+1)*K)
    change next.1≤rankAllowance s+(3*fee+(fee+reportAllowance N y)+(fee+reportAllowance N Y))+
      billedCandidate next.2*((N.size+1)*K) at run
    unfold localAllowance
    omega

end BitAuxiliaryPaidTrial

set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidTrial.trial_value
set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidTrial.trial_bound
