module

public import GuardedEllipticArithmetic
public import NativePrimeInstructionClock

@[expose] public section

/-! Astra 6.2. The reached zero, gcd, and inverse operations at the actual modulus. -/
namespace BitScreenArithmetic
open GuardedCantorArithmetic GuardedEllipticArithmetic
set_option maxHeartbeats 190000
set_option maxRecDepth 1800

open NativePrimeInstructionClock (gcdMeter gcd_value gcd_count)

def xgcdMeter (r : ℕ) (s t : ℤ) (r' : ℕ) (s' t' : ℤ) : (ℕ×ℤ×ℤ)×ℕ :=
  (Nat.xgcdAux r s t r' s' t',(gcdMeter r r').2)

theorem xgcdMeter_exact (r : ℕ) (s t : ℤ) (r' : ℕ) (s' t' : ℤ) :
    xgcdMeter r s t r' s' t'=(Nat.xgcdAux r s t r' s' t',(gcdMeter r r').2) := rfl

theorem xgcdMeter_zero (s t : ℤ) (r' : ℕ) (s' t' : ℤ) :
    xgcdMeter 0 s t r' s' t'=((r',s',t'),1) := by
  have work : (gcdMeter 0 r').2=1 := by rw [gcdMeter,dif_pos rfl]
  rw [xgcdMeter,Nat.xgcd_zero_left,work]

/-- The actual extended Euclidean update and the charge descend through
the same pair of natural remainders. -/
theorem xgcdMeter_step {r : ℕ} (nz : 0<r) (s t : ℤ) (r' : ℕ) (s' t' : ℤ) :
    xgcdMeter r s t r' s' t'=
      let q := r'/r
      let next := xgcdMeter (r'%r) (s'-(q:ℤ)*s) (t'-(q:ℤ)*t) r s t
      (next.1,next.2+1) := by
  have work : (gcdMeter r r').2=(gcdMeter (r'%r) r).2+1 := by
    rw [gcdMeter,dif_neg nz.ne']
  change (Nat.xgcdAux r s t r' s' t',(gcdMeter r r').2)=
    (Nat.xgcdAux (r'%r) (s'-(↑(r'/r):ℤ)*s) (t'-(↑(r'/r):ℤ)*t) r s t,
      (gcdMeter (r'%r) r).2+1)
  rw [Nat.xgcdAux_rec nz,work]
  rfl

def guardMeter {n : ℕ} (x : ZMod n) : GenusTwoCompositeDraw.Guard×ℕ :=
  if x=0 then (.zero,1) else
    let g := gcdMeter x.val n
    (if g.1=1 then .unit else .factor g.1, g.2+1)

theorem guard_value {n : ℕ} (x : ZMod n) : (guardMeter x).1=GenusTwoCompositeDraw.test x := by
  simp only [guardMeter,GenusTwoCompositeDraw.test,gcd_value]
  split <;> rfl

private theorem residue_size {n : ℕ} (pos : 0<n) (x : ZMod n) : x.val.size≤n.size := by
  letI : NeZero n := ⟨pos.ne'⟩
  exact Nat.size_le_size (ZMod.val_lt x).le

private theorem residue_gcd_count {n : ℕ} (pos : 0<n) (x : ZMod n) :
    (gcdMeter x.val n).2+1≤2*n.size+3 :=
  Nat.add_le_add_right ((gcd_count x.val n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (residue_size pos x)) 2)) 1

theorem guard_count {n : ℕ} (pos : 0<n) (x : ZMod n) : (guardMeter x).2≤2*n.size+3 := by
  unfold guardMeter
  split
  · exact (by decide : 1≤3).trans (Nat.le_add_left 3 _)
  · exact residue_gcd_count pos x

def inverseMeter {n : ℕ} (x : ZMod n) : ZMod n×ℕ :=
  let g := xgcdMeter x.val 1 0 n 0 1
  ((g.1.2.1:ZMod n),g.2+1)

theorem inverse_value {n : ℕ} (pos : 0<n) (x : ZMod n) : (inverseMeter x).1=x⁻¹ := by
  cases n with
  | zero => omega
  | succ n =>
    change ((xgcdMeter x.val 1 0 (n+1) 0 1).1.2.1 : ZMod (n+1))=
      (Nat.gcdA x.val (n+1) : ZMod (n+1))
    rw [xgcdMeter_exact,Nat.xgcdAux_val,Nat.xgcd_val]

theorem inverse_count {n : ℕ} (pos : 0<n) (x : ZMod n) : (inverseMeter x).2≤2*n.size+3 := by
  exact residue_gcd_count pos x

/-- Each signed Bézout update adds at most the quotient width to the
current magnitude exponent. Iterating uses the same bounded Euclidean
node count as the inverse meter. A schoolbook division and coefficient
update therefore need only polynomial-width words. -/
theorem coefficient_width_step (q b w : ℕ) (s t : ℤ)
    (quotient : q<2^b) (hs : s.natAbs≤2^w) (ht : t.natAbs≤2^w) :
    (s-(q:ℤ)*t).natAbs≤2^(w+b) := by
  have add := Int.natAbs_sub_le s ((q:ℤ)*t)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at add
  have bnd := Nat.add_le_add hs (Nat.mul_le_mul_left q ht)
  calc
    _ ≤ _ := add.trans bnd
    _ = 2^w*(q+1) := by ring
    _ ≤ 2^w*2^b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt quotient)
    _ = _ := (pow_add _ _ _).symm

end BitScreenArithmetic
