module

public import BitAuxiliaryPaidTrial
public import BitAuxiliaryMountedSource

@[expose] public section

/-! Astra 6.2. The reached auxiliary tree uses one mounted integer
schedule, with child budgets multiplied by candidate quotas only. -/
namespace BitAuxiliaryPaidMounted

open BitAuxiliaryPaidDrive (Pay cursor ret map map_value bill bill_value bill_ceiling)
open BitAuxiliaryPaidPoint (extra extra_value)
open BitAuxiliaryPaidTrial (trial trial_value trial_bound localAllowance)
open BitAuxiliaryNumberSchedule (Schedule Frame)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open AuxiliaryExecutedCounters (Calls)
open AuxiliaryExecutedFrame (Mode restore)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open ReachedAuxiliarySource (inPrimeInterval interval_iff)
open LateAuxiliaryFloorRank (residue)

set_option maxHeartbeats 9000000
set_option maxRecDepth 25000

def frame (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (R : Frame) (m : Mode) (Q r : ℕ) {n : ℕ}
    (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) : Pay (Calls×Outcome N Word) :=
  extra tick <| map (bill tick (trial rh grh fee N S.height R.width S.base R.child m Q r F bad child)
    (rawFromInverse S.inverse N) (algebraicCap N S.inverse) (candidateCap N))
    (fun z=>(z.1,restore m z.2))

theorem frame_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (R : Frame) (m : Mode) (Q r : ℕ) {n : ℕ}
    (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) :
    cursor (frame rh grh fee tick N S R m Q r F bad child)=
      BitAuxiliaryMountedSource.frameNumbers rh grh N S R m Q r F bad (fun q s=>cursor (child q s)) := by
  simp only [frame,extra_value,map_value,bill_value,trial_value,BitAuxiliaryMountedSource.frameNumbers]

def next {N : ℕ} (tick : ℕ) (S : Schedule) (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word))
    (q : ℕ) (s : ZMod q) : Pay (Outcome N Word) :=
  extra tick (if inPrimeInterval S.base S.first.child q=true then child q s else ret .failed)

theorem next_value {N : ℕ} (tick : ℕ) (S : Schedule) (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word))
    (q : ℕ) (s : ZMod q) : cursor (next tick S child q s)=
      BitAuxiliaryMountedSource.withNumbers S (fun a b=>cursor (child a b)) q s := by
  unfold next BitAuxiliaryMountedSource.withNumbers
  split <;> rfl

def internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) :
    List Frame→(q : ℕ)→ZMod q→Pay (Outcome N Word)
  | [],_,_=>ret .failed
  | R::rs,q,s=>extra tick <|
    if q≤R.parent then
      if q≤R.child then internal rh grh fee tick N S Q r F bad rs q s
      else map (frame rh grh fee tick N S R (.internal q s) Q r F bad
        (next tick S (internal rh grh fee tick N S Q r F bad rs))) Prod.snd
    else ret .failed

theorem internal_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (rows : List Frame) (q : ℕ) (s : ZMod q) :
    cursor (internal rh grh fee tick N S Q r F bad rows q s)=
      BitAuxiliaryMountedSource.internal rh grh N S Q r F bad rows q s := by
  induction rows generalizing q with
  | nil => rfl
  | cons R rs ih =>
    unfold internal BitAuxiliaryMountedSource.internal
    by_cases h : q≤R.parent
    · simp only [if_pos h]
      by_cases small : q≤R.child
      · simpa only [if_pos small,extra_value] using ih q s
      · simp only [if_neg small]
        simp only [extra_value,map_value,frame_value,next_value,ih]
    · simp only [if_neg h]
      rfl

def source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (Q r p : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) :
    Pay (Outcome N Word) := extra tick <|
  if inPrimeInterval S.base S.first.parent p=true then
    map (frame rh grh fee tick N S S.first (.source p) Q r F bad
      (next tick S (internal rh grh fee tick N S Q r F bad S.tail))) Prod.snd
  else ret .failed

theorem source_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (Q r p : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) :
    cursor (source rh grh fee tick N S Q r p F bad)=
      BitAuxiliaryMountedSource.sourceWith rh grh N S Q r p F bad := by
  unfold source BitAuxiliaryMountedSource.sourceWith
  split
  · simp only [extra_value,map_value,frame_value,next_value,internal_value]
  · rfl

def frameAllowance (tick N : ℕ) (S : Schedule) (own K : ℕ) : ℕ :=
  tick+rawFromInverse S.inverse N*(own+tick)+candidateCap N*((N.size+1)*K)

def childAllowance (tick N : ℕ) (S : Schedule) (price : Frame→ℕ) : List Frame→ℕ
  | []=>0
  | R::rs=>
    let sub := childAllowance tick N S price rs
    tick+sub+frameAllowance tick N S (price R) (tick+sub)

theorem frame_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (R : Frame) (m : Mode) (Q r : ℕ) {n : ℕ}
    (F : FieldIncidences.Form n) (bad : ℤ) (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word))
    (own K : ℕ) (bits : List Bool)
    (qp : 0<m.prime) (hq : Q∈FifthIncoming.fieldPrimes S.height) (hr : r∈FifthIncoming.offsets S.height)
    (quotes : localAllowance fee N S.base R.child ⟨m.prime,S.height,R.width,Q,r,(residue Q r m).val⟩≤own)
    (kids : ∀q s w,(child q s w).1≤K) :
    (frame rh grh fee tick N S R m Q r F bad child bits).1≤frameAllowance tick N S own K := by
  let once := trial rh grh fee N S.height R.width S.base R.child m Q r F bad child
  have localBill (w : List Bool) : (once w).1≤own+BitAuxiliaryPaidDrive.billedCandidate (once w).2*((N.size+1)*K) :=
    (trial_bound rh grh fee N S.height R.width S.base R.child K m Q r F bad child w kids qp hq hr).trans
      (Nat.add_le_add_right quotes _)
  have loop := bill_ceiling tick own ((N.size+1)*K) once localBill
    (rawFromInverse S.inverse N) (algebraicCap N S.inverse) (candidateCap N) bits
  change tick+(bill tick once (rawFromInverse S.inverse N) (algebraicCap N S.inverse) (candidateCap N) bits).1≤_
  unfold frameAllowance
  simpa only [Nat.add_assoc] using Nat.add_le_add_left loop tick

theorem next_bound {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tick : ℕ) (S : Schedule)
    (child : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) (K q : ℕ) (s : ZMod q) (bits : List Bool)
    (kids : ∀p t w,0<p→(child p t w).1≤K) : (next tick S child q s bits).1≤tick+K := by
  unfold next
  split
  next good => exact Nat.add_le_add_left (kids q s bits ((interval_iff rh grh _ _ _).mp good).1.pos) tick
  next _ => exact Nat.add_le_add_left (Nat.zero_le _) tick

def Covers (fee N : ℕ) (S : Schedule) (Q r : ℕ) (price : Frame→ℕ) (rows : List Frame) : Prop :=
  ∀ R∈rows, ∀ m : Mode, 0<m.prime→m.prime≤R.parent→
    localAllowance fee N S.base R.child ⟨m.prime,S.height,R.width,Q,r,(residue Q r m).val⟩≤price R

theorem internal_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (price : Frame→ℕ) (rows : List Frame)
    (hq : Q∈FifthIncoming.fieldPrimes S.height) (hr : r∈FifthIncoming.offsets S.height)
    (cover : Covers fee N S Q r price rows) (q : ℕ) (s : ZMod q) (bits : List Bool) (qp : 0<q) :
    (internal rh grh fee tick N S Q r F bad rows q s bits).1≤childAllowance tick N S price rows := by
  induction rows generalizing q bits with
  | nil => exact Nat.zero_le _
  | cons R rs ih =>
    have sub : Covers fee N S Q r price rs := fun T hit=>cover T (List.mem_cons_of_mem R hit)
    let K := childAllowance tick N S price rs
    unfold internal childAllowance
    by_cases h : q≤R.parent
    · simp only [if_pos h]
      by_cases small : q≤R.child
      · simp only [if_pos small]
        exact (Nat.add_le_add_left (ih sub q s bits qp) tick).trans (Nat.le_add_right _ _)
      · simp only [if_neg small]
        have kids (p : ℕ) (t : ZMod p) (w : List Bool) :
            (next tick S (internal rh grh fee tick N S Q r F bad rs) p t w).1≤tick+K :=
          next_bound rh grh tick S _ K p t w (fun a b c pos=>ih sub a b c pos)
        have run := frame_bound rh grh fee tick N S R (.internal q s) Q r F bad _ (price R)
          (tick+K) bits qp hq hr (cover R (List.mem_cons_self (a := R) (l := rs)) _ qp h) kids
        exact (Nat.add_le_add_left run tick).trans (by dsimp only [K]; omega)
    · simp only [if_neg h]
      exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)

def sourceAllowance (tick N : ℕ) (S : Schedule) (price : Frame→ℕ) : ℕ :=
  tick+frameAllowance tick N S (price S.first) (tick+childAllowance tick N S price S.tail)

theorem source_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (Q r p : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (price : Frame→ℕ) (bits : List Bool)
    (hq : Q∈FifthIncoming.fieldPrimes S.height) (hr : r∈FifthIncoming.offsets S.height)
    (cover : Covers fee N S Q r price (S.first::S.tail)) :
    (source rh grh fee tick N S Q r p F bad bits).1≤sourceAllowance tick N S price := by
  unfold source sourceAllowance
  split
  next good =>
    have facts := (interval_iff rh grh _ _ _).mp good
    let K := childAllowance tick N S price S.tail
    have kids (q : ℕ) (s : ZMod q) (w : List Bool) :
        (next tick S (internal rh grh fee tick N S Q r F bad S.tail) q s w).1≤tick+K :=
      next_bound rh grh tick S _ K q s w (fun a b t pos=>
        internal_bound rh grh fee tick N S Q r F bad price S.tail hq hr
          (fun R hit=>cover R (List.mem_cons_of_mem _ hit)) a b t pos)
    exact Nat.add_le_add_left (frame_bound rh grh fee tick N S S.first (.source p) Q r F bad _
      (price S.first) (tick+K) bits facts.1.pos hq hr
      (cover S.first (List.mem_cons_self (a := S.first) (l := S.tail)) _ facts.1.pos facts.2.2) kids) tick
  next _ => exact Nat.le_add_right _ _

end BitAuxiliaryPaidMounted

set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidMounted.source_value
set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidMounted.source_bound
