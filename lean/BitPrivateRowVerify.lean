module

public import ReachedNativeSourceSlot
public import NativeEulerJacobi

@[expose] public section

/-! Astra 6.2. Decide the literal private row check by finite arithmetic
on the carried records. The modular inverse is the reference total inverse. -/
namespace BitPrivateRowVerify
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open MainPrivateScreenScan (Counts bumpRow)
open MainPrivateStoppedDriver (SlotReply)
open PrivateWordProduct (Records)
open NativeEulerJacobi (binaryPower binary_power)
set_option maxHeartbeats 600000
set_option maxRecDepth 4500

def atom (N Q r : ℕ) (a : Atom) : ZMod N :=
  (a.point.1:ZMod N)-(a.point.2:ZMod N)*
    (((r:ℤ):ZMod N)*((Q:ℤ):ZMod N)⁻¹)

theorem atom_eq (N Q r : ℕ) (a : Atom) : atom N Q r a=FifthRationalLedger.evalAtom N Q r a := rfl

def unitTest {N : ℕ} (x : ZMod N) : Bool := decide (x.val.Coprime N)

theorem unit_test {N : ℕ} (x : ZMod N) : unitTest x=true ↔ IsUnit x := by
  rw [unitTest,decide_eq_true_eq]
  cases N with
  | zero =>
    change (show ℤ from x).natAbs.Coprime 0 ↔ IsUnit (show ℤ from x)
    rw [Nat.coprime_zero_right,Int.isUnit_iff_natAbs_eq]
  | succ n =>
    letI : NeZero (n+1) := ⟨Nat.succ_ne_zero n⟩
    rw [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]

def unitsTest (N Q r : ℕ) (rows : Records) : Bool :=
  rows.all (fun w=>w.2.all (fun a=>unitTest (atom N Q r a)))

theorem units_test (N Q r : ℕ) (rows : Records) :
    unitsTest N Q r rows=true ↔ PrivateWordProduct.units N Q r rows := by
  simp only [unitsTest,List.all_eq_true,unit_test,atom_eq,PrivateWordProduct.units]

def factorResidue (N : ℕ) : SmallPart.Factors→ZMod N
  | [] => 1
  | (p,e)::fs => binaryPower (p:ZMod N) e*factorResidue N fs

theorem factor_residue (N : ℕ) (fs : SmallPart.Factors) :
    factorResidue N fs=(SmallPart.value fs:ZMod N) := by
  induction fs with
  | nil => simp only [factorResidue,SmallPart.value,Nat.cast_one]
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    simp only [factorResidue,SmallPart.value,binary_power,ih,Nat.cast_mul,Nat.cast_pow]

def correction (N Q : ℕ) (a : Atom) : ZMod N := -(Q:ZMod N)*(factorResidue N a.rational)⁻¹

theorem correction_eq (N Q : ℕ) (a : Atom) :
    correction N Q a=FifthRationalLedger.evalCorrection N Q a := by
  rw [correction,factor_residue,FifthRationalLedger.evalCorrection]

def rowValue (N Q r : ℕ) (rows : Records) : ZMod N :=
  (rows.map fun w=>binaryPower
    ((w.2.map (correction N Q)).prod*(w.2.map (atom N Q r)).prod) w.1.2).prod

theorem row_value (N Q r : ℕ) (rows : Records) : rowValue N Q r rows=PrivateWordProduct.value N Q r rows := by
  have corrections : correction N Q = FifthRationalLedger.evalCorrection N Q := funext (correction_eq N Q)
  have atoms : atom N Q r = FifthRationalLedger.evalAtom N Q r := funext (atom_eq N Q r)
  simp only [rowValue,PrivateWordProduct.value,FifthRationalLedger.rationalValue,
    FifthRationalLedger.fieldValue,binary_power,corrections,atoms]

def passes (N Q r a : ℕ) (fs : SmallPart.Factors) (rows : Records) : Bool :=
  if rows.map Prod.fst=fs then
    if unitsTest N Q r rows then decide (rowValue N Q r rows=(a:ZMod N)) else false
  else false

theorem passes_iff (N Q r a : ℕ) (fs : SmallPart.Factors) (rows : Records) :
    passes N Q r a fs rows=true ↔
      rows.map Prod.fst=fs ∧ PrivateWordProduct.units N Q r rows ∧
        PrivateWordProduct.value N Q r rows=(a:ZMod N) := by
  by_cases labels : rows.map Prod.fst=fs
  · by_cases unit : unitsTest N Q r rows=true
    · have h := (units_test N Q r rows).mp unit
      simp [passes,labels,unit,h,row_value]
    · have h : ¬ PrivateWordProduct.units N Q r rows := fun yes => unit ((units_test N Q r rows).mpr yes)
      simp [passes,labels,unit,h]
  · simp [passes,labels]

def verify (N Q r a : ℕ) (fs : SmallPart.Factors) (counts : Counts) : Outcome N Records→SlotReply N Records
  | .failed => .discarded counts
  | .factor d proper => .halted (.factor ⟨d,proper⟩)
  | .row rows => if passes N Q r a fs rows then .retained (bumpRow counts) rows else .discarded counts

theorem verify_eq (N Q r a : ℕ) (fs : SmallPart.Factors) (counts : Counts) (out : Outcome N Records) :
    verify N Q r a fs counts out=ReachedNativeSourceSlot.verify N Q r a fs counts out := by
  cases out with
  | failed => rfl
  | factor d proper => rfl
  | row rows =>
    classical
    by_cases good : passes N Q r a fs rows=true
    · have valid := (passes_iff N Q r a fs rows).mp good
      simp only [verify,ReachedNativeSourceSlot.verify,PrivateCheckedPhysicalRow.defect,
        if_pos good]
      exact (if_neg (not_not_intro valid)).symm
    · have invalid := fun yes => good ((passes_iff N Q r a fs rows).mpr yes)
      simp only [verify,ReachedNativeSourceSlot.verify,PrivateCheckedPhysicalRow.defect,
        if_neg good]
      exact (if_pos invalid).symm

end BitPrivateRowVerify

set_option linter.hashCommand false in
#print axioms BitPrivateRowVerify.verify_eq
