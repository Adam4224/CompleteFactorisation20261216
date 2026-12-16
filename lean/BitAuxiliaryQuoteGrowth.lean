module

public import BitAuxiliaryQuotation
public import AuxiliaryPrintedWork

@[expose] public section

/-! Astra 6.2. The source quotation has a single raw quota with bounded
multiplicity from its list of generated frames. -/
namespace BitAuxiliaryQuotation

open BitAuxiliaryNumberSchedule (Schedule Frame)
open BitAuxiliaryPaidMounted (frameAllowance childAllowance sourceAllowance)
open RoutedSourceTransaction (candidateCap)

set_option maxHeartbeats 6500000

def fan (N : ℕ) : ℕ := candidateCap N*(N.size+1)

def unit (tick N : ℕ) (S : Schedule) (localTop : ℕ) : ℕ :=
  tick+frameAllowance tick N S localTop tick

theorem frame_affine (tick N : ℕ) (S : Schedule) (q child : ℕ) :
    frameAllowance tick N S q (tick+child)=frameAllowance tick N S q tick+fan N*child := by
  unfold frameAllowance fan
  ring

theorem child_grow (tick N : ℕ) (S : Schedule) (price : Frame→ℕ) (localTop : ℕ) (rows : List Frame)
    (all : ∀R∈rows,price R≤localTop) :
    childAllowance tick N S price rows≤unit tick N S localTop*(2+fan N)^rows.length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons R rs ih =>
    let w := unit tick N S localTop
    let z := (2+fan N)^rs.length
    have rest : childAllowance tick N S price rs≤w*z := ih (fun T h=>all T (List.mem_cons_of_mem _ h))
    have more : frameAllowance tick N S (price R) tick≤frameAllowance tick N S localTop tick := by
      unfold frameAllowance
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (all R (List.mem_cons_self (a := R) (l := rs))) tick)) tick) _
    have zp : 1≤z := Nat.succ_le_of_lt (Nat.pow_pos (Nat.add_pos_left (by decide : 0<(2:ℕ)) _))
    have wle : w≤w*z := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left w zp
    rw [childAllowance,List.length_cons]
    rw [frame_affine]
    calc
      _ ≤ w+(1+fan N)*(w*z) := by
        calc
          _ = (tick+frameAllowance tick N S (price R) tick)+(1+fan N)*childAllowance tick N S price rs := by ring
          _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left more tick) (Nat.mul_le_mul_left _ rest)
      _ ≤ w*z+(1+fan N)*(w*z) := Nat.add_le_add_right wle _
      _ = w*(2+fan N)^(rs.length+1) := by dsimp only [z]; rw [pow_succ]; ring

theorem source_grow (tick N : ℕ) (S : Schedule) (price : Frame→ℕ) (localTop : ℕ)
    (all : ∀R∈S.first::S.tail,price R≤localTop) :
    sourceAllowance tick N S price≤unit tick N S localTop*(2+fan N)^(S.tail.length+1) := by
  let w := unit tick N S localTop
  let z := (2+fan N)^S.tail.length
  have rest : childAllowance tick N S price S.tail≤w*z :=
    child_grow tick N S price localTop S.tail (fun R h=>all R (List.mem_cons_of_mem _ h))
  have front : frameAllowance tick N S (price S.first) tick≤frameAllowance tick N S localTop tick := by
    unfold frameAllowance
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (all S.first (List.mem_cons_self (a := S.first) (l := S.tail))) tick)) tick) _
  have zp : 1≤z := Nat.succ_le_of_lt (Nat.pow_pos (Nat.add_pos_left (by decide : 0<(2:ℕ)) _))
  have wle : w≤w*z := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left w zp
  unfold sourceAllowance
  rw [frame_affine]
  calc
    _ ≤ w+fan N*(w*z) := by
      rw [←Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add_left front tick) (Nat.mul_le_mul_left _ rest)
    _ ≤ w*z+fan N*(w*z) := Nat.add_le_add_right wle _
    _ ≤ w*z+(1+fan N)*(w*z) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _
    _ = w*(2+fan N)^(S.tail.length+1) := by dsimp only [z]; rw [pow_succ]; ring

theorem fan_poly (N : ℕ) : fan N≤128*(2*N.size+7)*(N.size+1) := by
  unfold fan candidateCap
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (AuxiliaryPrintedWork.repeatsUpper N))

private theorem rows_fuel (k fuel : ℕ) (p : ℚ) : (BitAuxiliaryNumberSchedule.rows k fuel p).length≤fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ f ih =>
    unfold BitAuxiliaryNumberSchedule.rows
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem depth (k N : ℕ) : (BitAuxiliaryNumberSchedule.mount k N).tail.length+1≤(k+1)^2 := by
  have length := rows_fuel k ((k+1)^2-1) (BitAuxiliaryNumberSchedule.sourceChild k)
  simp only [BitAuxiliaryNumberSchedule.mount,List.length_map]
  have pos : 0<(k+1)^2 := Nat.pow_pos (by omega)
  omega

end BitAuxiliaryQuotation

set_option linter.hashCommand false in
#print axioms BitAuxiliaryQuotation.source_grow
