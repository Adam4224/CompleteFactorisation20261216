module

public import BitTapeOrderAddMath
public import BitPublicLiftClock

@[expose] public section

/-! The positive-divisor Euclidean correction acts only on a negative
nonzero truncating remainder. -/
namespace BitTape.Order.Trunc
open BitTape.Order.Add (ofMag mag_signed abs_mag)

def quotient (a d : ℤ) := ofMag (Rect.Signed.sign a) (a.natAbs/d.natAbs)
def remainder (a d : ℤ) := ofMag (Rect.Signed.sign a) (a.natAbs%d.natAbs)

theorem abs_eq {d : ℤ} (pos : 0<d) : (d.natAbs:ℤ)=d := by omega

theorem abs_pos {d : ℤ} (pos : 0<d) : 0<d.natAbs := by omega

theorem remainder_width {a d : ℤ} (pos : 0<d) : (remainder a d).natAbs.size≤d.natAbs.size := by
  rw [remainder,abs_mag]
  exact Nat.size_le_size (Nat.mod_lt _ (abs_pos pos)).le

theorem quotient_width (a d : ℤ) : (quotient a d).natAbs.size≤a.natAbs.size := by
  rw [quotient,abs_mag]
  exact Nat.size_le_size (Nat.div_le_self _ _)

theorem euclid {a d : ℤ} (pos : 0<d) :
    a/d = (if remainder a d<0 then quotient a d-1 else quotient a d) ∧
    a%d = (if remainder a d<0 then d+remainder a d else remainder a d) := by
  let r := remainder a d
  let q := quotient a d
  have dv : (d.natAbs:ℤ)=d := abs_eq pos
  have rel : r+d*q=a := by
    have raw : ((a.natAbs%d.natAbs:ℕ):ℤ)+(d.natAbs:ℤ)*((a.natAbs/d.natAbs:ℕ):ℤ)=(a.natAbs:ℤ) := by
      exact_mod_cast Nat.mod_add_div a.natAbs d.natAbs
    rw [dv] at raw
    have h := mag_signed a
    cases e : Rect.Signed.sign a <;> simp only [r,q,quotient,remainder,ofMag,e,ite_true,ite_false,
      Bool.false_eq_true] at h ⊢
    · exact raw.trans h
    · linear_combination -raw + h
  have bound : r.natAbs<d.natAbs := by
    change (ofMag (Rect.Signed.sign a) (a.natAbs%d.natAbs)).natAbs<d.natAbs
    rw [abs_mag]
    exact Nat.mod_lt _ (abs_pos pos)
  have walls : -d<r ∧ r<d := by omega
  apply (Int.ediv_emod_unique pos).mpr
  change (if r<0 then d+r else r)+d*(if r<0 then q-1 else q)=a ∧
    0≤(if r<0 then d+r else r) ∧ (if r<0 then d+r else r)<d
  by_cases neg : r<0
  · rw [ite_eq_left neg,ite_eq_left neg]
    constructor
    · linear_combination rel
    · omega
  · simp only [neg,ite_false]
    exact ⟨rel,by omega, walls.2⟩

theorem divides {a d : ℤ} (pos : 0<d) :
    d∣a ↔ remainder a d=0 := by
  have z := (euclid (a:=a) pos).2
  rw [Int.dvd_iff_emod_eq_zero,z]
  have h : (remainder a d).natAbs<d.natAbs := by
    rw [remainder,abs_mag]
    exact Nat.mod_lt _ (abs_pos pos)
  by_cases neg : remainder a d<0 <;> simp [neg] <;> omega

end BitTape.Order.Trunc
