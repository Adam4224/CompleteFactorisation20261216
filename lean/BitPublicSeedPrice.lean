module

public import Batteries.Tactic.OpenPrivate
public import BitPublicLiftPrice
import all BitArchiveProductCost
import all BitPublicLiftPrice

@[expose] public section

/-! Astra 6.2. Uniform price of the reached binary seed guards, lift,
and exact square validation. -/
namespace BitPublicSeedPrice

open LiteralPublicOrder LiteralPublicRootLift
open BitArchiveProductCost (mass)
open BitPublicOrderClock (width Fits fit_mass multiplyRun multiply_bound multiplyTicks multiply_value
  add_value scale_value addRun scaleRun)
open BitPublicLiftClock
open BitPublicLiftPrice
open private division_cost from BitPublicLiftPrice
open private initial_mass from BitArchiveProductCost

set_option maxHeartbeats 11000000
set_option maxRecDepth 24000

def shiftWidth (low : Word) : ℕ := 2*low.length*(1+mass low).size+1

theorem coded_word (d a : ℕ) : WordBound d d.size (PublicSquareSeedCounter.digits d a) :=
  ⟨(PublicSquareSeedCounter.digits_length _ _).le,Nat.size_le_size (BitPublicLiftBounds.digit_mass d a)⟩

theorem divide_price (A d u v : ℕ) (q : ℤ) (p : Word) (hp : WordBound d u p) (hq : width q≤v) :
    (dividesRun A q p).2≤mapPrice A d (u+1) v := by
  have each (p : Word) (fit : Fits p (u+1)) :
      (dividesRun A q p).2≤mapPrice A p.length (u+1) v := by
    induction p with
    | nil => simp only [dividesRun,List.length_nil,mapPrice,zero_mul,add_zero,le_refl]
    | cons a p ih =>
      have head := division_cost A (u+1) v a q (fit a (List.mem_cons_self)) hq
      have tail := ih (fun x mem=>fit x (List.mem_cons_of_mem _ mem))
      by_cases h : q∣a
      · simp only [dividesRun,if_pos h,List.length_cons,mapPrice,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
        exact (Nat.add_le_add head tail).trans_eq (by unfold mapPrice; ring)
      · simp only [dividesRun,if_neg h,List.length_cons,mapPrice,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
        exact head.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  exact (each p (fit_mass p hp.bits)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.len) _)

theorem div4_fit {d u : ℕ} {p : Word} (h : WordBound d u p) :
    WordBound d (max u d.size+1) (coefficientDiv 4 p) := by
  exact ⟨by simpa only [coefficientDiv,List.length_map] using h.len,
    (BitPublicLiftBounds.fourth_width p).trans
      (Nat.add_le_add_right (max_le_max h.bits (Nat.size_le_size h.len)) _)⟩

theorem centered_fit {d u Q : ℕ} {p : Word} {q : ℤ} (h : WordBound d u p)
    (pos : 0<q) (fits : q.natAbs.size≤Q) : WordBound d (d.size+Q) (coefficientMod q p) :=
  ⟨by simpa only [coefficientMod,List.length_map] using h.len,
   (BitPublicLiftBounds.center_width q pos p).trans (Nat.add_le_add (Nat.size_le_size h.len) fits)⟩

def constant (low target w : Word) : Word :=
  coefficientDiv 4 (sub target (multiply low w w))

theorem constant_fit (low target w : Word) (U : ℕ) (pos : 0<low.length)
    (dFit : low.length.size≤U) (targetFit : WordBound low.length U target) (wFit : WordBound low.length U w) :
    WordBound low.length (2*U+shiftWidth low+2) (constant low target w) := by
  have square : WordBound low.length (2*U+shiftWidth low) (multiply low w w) :=
    (times pos wFit wFit).more (by unfold shiftWidth; omega)
  have delta := (minus targetFit square).more
    (Nat.add_le_add_right (max_le (show U≤2*U+shiftWidth low by omega) le_rfl) 1)
  apply (div4_fit delta).more
  exact Nat.add_le_add_right (max_le le_rfl (dFit.trans (by omega))) 1

def checkWidth (low : Word) (U : ℕ) : ℕ := 2*U+shiftWidth low+4
def checkPrice (A : ℕ) (low : Word) (U : ℕ) : ℕ :=
  let d := low.length
  let L := checkWidth low U
  4*multiplyTicks A d (mass low).size L L (1+mass low).size+
    4*subPrice A d L+4*mapPrice A d (L+1) 4+16*(A+1)*(d+1)

theorem check_bound (A : ℕ) (low target w y b : Word) (U : ℕ) (pos : 0<low.length)
    (dFit : low.length.size≤U) (two : 2≤U) (hc : WordBound low.length U target)
    (hw : WordBound low.length U w) (hy : WordBound low.length U y) (hb : WordBound low.length U b) :
    (checkRun A low target w y b).2≤checkPrice A low U := by
  let d := low.length
  let S := 2*U+shiftWidth low
  let L := checkWidth low U
  let ww := multiply low w w
  let delta := sub target ww
  let c := constant low target w
  let yy := multiply low y y
  let wy := multiply low w y
  let diff := sub c yy
  let f := sub diff wy
  let wb := multiply low w b
  let g := sub (initial d 1) wb
  have room : U≤S := by change U≤2*U+shiftWidth low; omega
  have product (x z : Word) (ha : WordBound d U x) (hz : WordBound d U z) :
      WordBound d S (multiply low x z) :=
    (times pos ha hz).more (by change U+U+shiftWidth low≤S; dsimp only [S]; omega)
  have wwFit := product w w hw hw
  have yyFit := product y y hy hy
  have wyFit := product w y hw hy
  have wbFit := product w b hw hb
  have deltaFit : WordBound d (S+1) delta :=
    (minus hc wwFit).more (Nat.add_le_add_right (max_le room le_rfl) _)
  have cFit : WordBound d (S+2) c := constant_fit low target w U pos dFit hc hw
  have diffFit : WordBound d (S+3) diff :=
    (minus cFit yyFit).more (Nat.add_le_add_right (max_le le_rfl (by omega)) _)
  have fFit : WordBound d (S+4) f :=
    (minus diffFit wyFit).more (Nat.add_le_add_right (max_le le_rfl (by omega)) _)
  have initialFit : WordBound d 1 (initial d 1) := by
    exact ⟨(initial_length _ _).le, (Nat.size_le_size (initial_mass d 1)).trans_eq rfl⟩
  have gFit : WordBound d (S+1) g :=
    (minus initialFit wbFit).more (Nat.add_le_add_right (max_le (by omega) le_rfl) _)
  have cap : S+4=L := rfl
  have mul (x z : Word) (hx : WordBound d U x) (hz : WordBound d U z) :
      (multiplyRun A low x z).2≤multiplyTicks A d (mass low).size L L (1+mass low).size := by
    have ul : U≤L := by omega
    exact multiply_bound A low x z pos L L (mass low).size hx.len hz.len
      (hx.bits.trans ul) (hz.bits.trans ul) le_rfl
  have a1 := mul w w hw hw
  have a2 := subtraction_price A d L target ww (hc.more (by omega)) (wwFit.more (by omega))
  have a3 := maps_price A 4 (·/4) delta d L 4 (deltaFit.more (by omega)) (by decide)
  have a4 := divide_price A d L 4 4 delta (deltaFit.more (by omega)) (by decide)
  have a5 := mul y y hy hy
  have a6 := mul w y hw hy
  have a7 := subtraction_price A d L c yy (cFit.more (by omega)) (yyFit.more (by omega))
  have a8 := subtraction_price A d L diff wy (diffFit.more (by omega)) (wyFit.more (by omega))
  have a9 := divide_price A d L 4 2 f (fFit.more cap.le) (by decide)
  have a10 := mul w b hw hb
  have a11 := subtraction_price A d L (initial d 1) wb (initialFit.more (by omega)) (wbFit.more (by omega))
  have a12 := divide_price A d L 4 2 g (gFit.more (by omega)) (by decide)
  simp only [checkRun,multiply_value,sub_value,quotient_value]
  change (multiplyRun A low w w).2+(subRun A target ww).2+(mapRun A 4 (·/4) delta).2+
    (dividesRun A 4 delta).2+(multiplyRun A low y y).2+(multiplyRun A low w y).2+
    (subRun A c yy).2+(subRun A diff wy).2+(dividesRun A 2 f).2+(multiplyRun A low w b).2+
    (subRun A (initial d 1) wb).2+(dividesRun A 2 g).2+16*(A+1)*(d+1)≤_
  change _≤4*multiplyTicks A d (mass low).size L L (1+mass low).size+
    4*subPrice A d L+4*mapPrice A d (L+1) 4+16*(A+1)*(d+1)
  omega

end BitPublicSeedPrice

set_option linter.hashCommand false in
#print axioms BitPublicSeedPrice.check_bound
