module

public import BitPublicSeedPrice

@[expose] public section

/-! Astra 6.2. The validated binary branch uses the bounded precision
loop and one final exact comparison of coefficient words. -/
namespace BitPublicBranchPrice

open LiteralPublicOrder LiteralPublicRootLift
open BitArchiveProductCost (mass)
open BitPublicOrderClock (width Fits fit_mass addRun add_value addTicks scaleRun scale_value
  multiplyRun multiply_bound multiplyTicks multiply_value)
open BitPublicLiftClock BitPublicLiftPrice BitPublicSeedPrice

set_option maxHeartbeats 9500000
set_option maxRecDepth 24000

def branchWidth (W : ℕ) : ℕ := 2*W+3

def branchPrice (A : ℕ) (low : Word) (W t : ℕ) : ℕ :=
  let d := low.length
  let R := branchWidth W
  multiplyTicks A d (mass low).size W W (1+mass low).size+subPrice A d W+mapPrice A d (W+1) 4+
    ((A+1)+t*(stepPrice A low W+(A+1)))+mapPrice A d (W+1) (W+1)+
    scalePrice A d R+addPrice A d R

theorem branch_bounds (A : ℕ) (low p target : Word) (a y b U W t : ℕ)
    (pos : 0<low.length) (dFit : low.length.size≤U) (cFit : WordBound low.length U target)
    (stateRoom : BitPublicLiftBounds.stateBudget low p≤W) (constRoom : 2*U+shiftWidth low+2≤W)
    (time : t≤LiteralPublicSquare.rounds low p) :
    let w := PublicSquareSeedCounter.digits low.length a
    let v := PublicSquareSeedCounter.digits low.length y
    let z := PublicSquareSeedCounter.digits low.length b
    WordBound low.length (branchWidth W) (branch low target t w v z) ∧
      (branchRun A low target t w v z).2≤branchPrice A low W t := by
  let d := low.length
  let w := PublicSquareSeedCounter.digits d a
  let v := PublicSquareSeedCounter.digits d y
  let z := PublicSquareSeedCounter.digits d b
  let ww := multiply low w w
  let delta := sub target ww
  let c := constant low target w
  let state := iterate low w c t (2,v,z)
  let root := coefficientMod state.1 state.2.1
  let twiceRoot := scale 2 root
  let R := branchWidth W
  have wFit : WordBound d U w := (coded_word d a).more dFit
  have wwBound : WordBound d (2*U+shiftWidth low) ww :=
    (times pos wFit wFit).more (by change U+U+shiftWidth low≤_; omega)
  have base : U≤2*U+shiftWidth low := by omega
  have deltaFit : WordBound d (2*U+shiftWidth low+1) delta :=
    (minus cFit wwBound).more (Nat.add_le_add_right (max_le base le_rfl) _)
  have cBound : WordBound d W c := (constant_fit low target w U pos dFit cFit wFit).more constRoom
  have Ule : U≤W := by omega
  have square := multiply_bound A low w w pos W W (mass low).size wFit.len wFit.len
    (wFit.bits.trans Ule) (wFit.bits.trans Ule) le_rfl
  have difference := subtraction_price A d W target ww (cFit.more Ule) (wwBound.more (by omega))
  have quarter := maps_price A 4 (·/4) delta d W 4 (deltaFit.more (by omega)) (by decide)
  have lift := seeded_iterate_bound A low p w c y b W t pos stateRoom (wFit.more Ule) cBound time
  have widthState := BitPublicLiftBounds.state_width low p w c y b pos t time
  have lengthState := BitPublicLiftBounds.state_length low w c pos t (2,v,z)
    (PublicSquareSeedCounter.digits_length _ _) (PublicSquareSeedCounter.digits_length _ _)
  have qFit : state.1.natAbs.size≤W := widthState.1.trans stateRoom
  have qWord : width state.1≤W+1 := Nat.add_le_add_right qFit _
  have yFit : WordBound d W state.2.1 := ⟨lengthState.1.le,widthState.2.1.trans stateRoom⟩
  have centered := maps_price A state.1 (HenselCertificate.center state.1) state.2.1 d W (W+1) yFit qWord
  have rootFit : WordBound d (2*W) root :=
    (centered_fit yFit (BitPublicLiftBounds.positive_modulus low w c v z t) qFit).more (by
      change d.size+W≤2*W
      have room : d.size≤W := dFit.trans Ule
      omega)
  have twiceFit : WordBound d (2*W+2) twiceRoot := twice rootFit
  have B : W≤R := by change W≤2*W+3; omega
  have doubling := scaling_price A d R 2 root (by decide) (rootFit.more (by change 2*W≤2*W+3; omega))
  have final := addition_price A d R w twiceRoot (wFit.more (Ule.trans B))
    (twiceFit.more (by change 2*W+2≤2*W+3; omega))
  constructor
  · change WordBound d R (add w twiceRoot)
    exact (plus wFit twiceFit).more
      (Nat.add_le_add_right (max_le (show U≤2*W+2 by omega) le_rfl) _)
  · simp only [branchRun,multiply_value,sub_value,quotient_value,iterate_value,center_value,scale_value]
    change (multiplyRun A low w w).2+(subRun A target ww).2+(mapRun A (4:ℤ) (·/4) delta).2+
      (iterateRun A low w c t (2,v,z)).2+
      (mapRun A state.1 (HenselCertificate.center state.1) state.2.1).2+
      (scaleRun A 2 root).2+(addRun A w twiceRoot).2≤_
    change _≤multiplyTicks A d (mass low).size W W (1+mass low).size+subPrice A d W+
      mapPrice A d (W+1) 4+((A+1)+t*(stepPrice A low W+(A+1)))+
      mapPrice A d (W+1) (W+1)+scalePrice A d R+addPrice A d R
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add square difference) quarter) lift) centered) doubling) final

def comparisonPrice (A d u v : ℕ) : ℕ :=
  (A+1)+d*(16*(A+1)*(u+v+3))

theorem comparison_bound (A d u v : ℕ) (p q : Word) (hp : WordBound d u p) (hq : WordBound d v q) :
    compareTicks A p q≤comparisonPrice A d u v := by
  have bound (p q : Word) (h : Fits p (u+1)) (g : Fits q (v+1)) :
      compareTicks A p q≤comparisonPrice A p.length u v := by
    induction p generalizing q with
    | nil => cases q <;> simp only [compareTicks,List.length_nil,comparisonPrice,zero_mul,add_zero,le_refl]
    | cons a p ih =>
      cases q with
      | nil => exact Nat.le_add_right _ _
      | cons b q =>
        have before : width a≤u+1 := h a (List.mem_cons_self)
        have after : width b≤v+1 := g b (List.mem_cons_self)
        have head : addTicks A a b≤16*(A+1)*(u+v+3) :=
          Nat.mul_le_mul_left _ (by omega)
        have tail := ih q (fun x mem=>h x (List.mem_cons_of_mem _ mem))
          (fun x mem=>g x (List.mem_cons_of_mem _ mem))
        simp only [compareTicks,List.length_cons,Nat.succ_eq_add_one,comparisonPrice,Nat.add_mul,one_mul]
        exact (Nat.add_le_add head tail).trans_eq (by unfold comparisonPrice; ring)
  exact (bound p q (fit_mass p hp.bits) (fit_mass q hq.bits)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.len) _)

def seedPrice (A : ℕ) (low : Word) (U W t : ℕ) : ℕ :=
  let d := low.length
  let R := branchWidth W
  checkPrice A low U+branchPrice A low W t+multiplyTicks A d (mass low).size R R (1+mass low).size+
    comparisonPrice A d (2*R+shiftWidth low) U+(A+1)

theorem seed_bound (A : ℕ) (low p target : Word) (a y b U W t : ℕ)
    (pos : 0<low.length) (dFit : low.length.size≤U) (two : 2≤U)
    (cFit : WordBound low.length U target)
    (stateRoom : BitPublicLiftBounds.stateBudget low p≤W) (constRoom : 2*U+shiftWidth low+2≤W)
    (time : t≤LiteralPublicSquare.rounds low p) :
    let w := PublicSquareSeedCounter.digits low.length a
    let v := PublicSquareSeedCounter.digits low.length y
    let z := PublicSquareSeedCounter.digits low.length b
    (seedRun A low target t w v z).2≤seedPrice A low U W t := by
  let d := low.length
  let w := PublicSquareSeedCounter.digits d a
  let v := PublicSquareSeedCounter.digits d y
  let z := PublicSquareSeedCounter.digits d b
  let R := branchWidth W
  let root := branch low target t w v z
  have guards := check_bound A low target w v z U pos dFit two cFit
    ((coded_word d a).more dFit) ((coded_word d y).more dFit) ((coded_word d b).more dFit)
  have key := branch_bounds A low p target a y b U W t pos dFit cFit stateRoom constRoom time
  have fit : WordBound d R root := key.1
  have square := multiply_bound A low root root pos R R (mass low).size fit.len fit.len fit.bits fit.bits le_rfl
  have shape : WordBound d (2*R+shiftWidth low) (multiply low root root) :=
    (times pos fit fit).more (by change R+R+shiftWidth low≤_; omega)
  have cmp := comparison_bound A d (2*R+shiftWidth low) U (multiply low root root) target shape cFit
  change (seedRun A low target t w v z).2≤seedPrice A low U W t
  simp only [seedRun,branch_value,multiply_value]
  by_cases guard : (checkRun A low target w v z).1=true
  · simp only [if_pos guard]
    change (checkRun A low target w v z).2+(branchRun A low target t w v z).2+
      (multiplyRun A low root root).2+compareTicks A (multiply low root root) target+(A+1)≤_
    have next : (branchRun A low target t w v z).2≤branchPrice A low W t := key.2
    unfold seedPrice
    change _≤checkPrice A low U+branchPrice A low W t+
      multiplyTicks A d (mass low).size R R (1+mass low).size+
      comparisonPrice A d (2*R+shiftWidth low) U+(A+1)
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add guards next) square) cmp) _
  · simp only [if_neg guard]
    exact (Nat.add_le_add_right guards _).trans (Nat.add_le_add_right
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) _)

end BitPublicBranchPrice

set_option linter.hashCommand false in
#print axioms BitPublicBranchPrice.branch_bounds
set_option linter.hashCommand false in
#print axioms BitPublicBranchPrice.seed_bound
