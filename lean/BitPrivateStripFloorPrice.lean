module

public import PhysicalStripPrefix

@[expose] public section

/-! Execute each of the four floor sums of the actual prefix. A debit unit
is one bounded sequence of padded integer operations. Signed extraction
and prefix setup have their own units. -/
namespace BitPrivateStripFloorPrice

set_option maxHeartbeats 1000000

def natural (h m a c : ℕ) : ℕ × ℕ :=
  if hm : m = 0 then (0,1) else
    let b := a%m
    let d := c%m
    let y := b*h+d
    let co := EuclideanFloorSum.linear h m a c
    if b = 0 then (co,1) else
      let next := natural (y/m) b m (y%m)
      (co+next.1,next.2+1)
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hm)

theorem natural_eq (h m a c : ℕ) :
    natural h m a c = (EuclideanFloorSum.eval h m a c, EuclideanFloorSum.swaps m a+1) := by
  induction m using Nat.strong_induction_on generalizing h a c with
  | ind m ih =>
    rw [natural, EuclideanFloorSum.eval, EuclideanFloorSum.swaps]
    by_cases mz : m = 0
    · simp only [dif_pos mz, if_pos mz, Nat.zero_add]
    · simp only [dif_neg mz, if_neg mz]
      by_cases bz : a%m = 0
      · simp only [if_pos bz, Nat.zero_add]
      · simp only [if_neg bz, ih _ (Nat.mod_lt a (Nat.pos_of_ne_zero mz))]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def signed (h m : ℕ) (a c : ℤ) : ℤ × ℕ :=
  let correction := (a/(m:ℤ))*((h*(h-1)/2:ℕ):ℤ)+(c/(m:ℤ))*(h:ℤ)
  let normalized := natural h m (a%(m:ℤ)).toNat (c%(m:ℤ)).toNat
  (correction+(normalized.1:ℤ),normalized.2+1)

theorem signed_value (h m : ℕ) (a c : ℤ) :
    (signed h m a c).1 = SignedEuclideanFloorSum.eval h m a c := by
  simp only [signed,natural_eq,SignedEuclideanFloorSum.eval]

theorem signed_bound (h m : ℕ) (a c : ℤ) : (signed h m a c).2 ≤ 2*m.size+2 := by
  have w := EuclideanFloorSum.logarithmic m (a%(m:ℤ)).toNat
  simp only [signed,natural_eq]
  omega

def along (q M V Q r s h b z : ℕ) : ℤ × ℕ :=
  let a : ℤ := (r:ℤ)-(Q:ℤ)*(s:ℤ)
  let u := a*(b:ℤ)
  let l := signed h (Q*q) (a*(z:ℤ)) (u-PhysicalStripFibres.low M V)
  let r := signed h (Q*q) (a*(z:ℤ)) (u-PhysicalStripFibres.high M V-1)
  (l.1-r.1, l.2+r.2+1)

theorem along_value (q M V Q r s h b z : ℕ) :
    (along q M V Q r s h b z).1 = PhysicalStripPrefix.along q M V Q r s h b z := by
  simp only [along, signed_value, PhysicalStripPrefix.along]

theorem along_bound (q M V Q r s h b z : ℕ) :
    (along q M V Q r s h b z).2 ≤ 4*(Q*q).size+5 := by
  unfold along
  dsimp only
  have w1 := signed_bound h (Q*q) (((r:ℤ)-(Q:ℤ)*(s:ℤ))*(z:ℤ))
    (((r:ℤ)-(Q:ℤ)*(s:ℤ))*(b:ℤ)-PhysicalStripFibres.low M V)
  have w2 := signed_bound h (Q*q) (((r:ℤ)-(Q:ℤ)*(s:ℤ))*(z:ℤ))
    (((r:ℤ)-(Q:ℤ)*(s:ℤ))*(b:ℤ)-PhysicalStripFibres.high M V-1)
  omega

def prefixMeter (q M V Q r s h : ℕ) : ℕ × ℕ :=
  let b := PhysicalStripPrefix.start V
  let c := PhysicalStripPrefix.ceilDiv b q
  let all := along q M V Q r s h b 1
  let off := along q M V Q r s (PhysicalStripPrefix.ceilDiv (b+h) q-c) (q*c) q
  ((all.1-off.1).toNat, all.2+off.2+1)

theorem prefix_value (q M V Q r s h : ℕ) :
    (prefixMeter q M V Q r s h).1 = PhysicalStripPrefix.count q M V Q r s h := by
  simp only [prefixMeter, along_value, PhysicalStripPrefix.count]

theorem prefix_bound (q M V Q r s h : ℕ) :
    (prefixMeter q M V Q r s h).2 ≤ 8*(Q*q).size+11 := by
  unfold prefixMeter
  dsimp only
  have w1 := along_bound q M V Q r s h (PhysicalStripPrefix.start V) 1
  have w2 := along_bound q M V Q r s
    (PhysicalStripPrefix.ceilDiv (PhysicalStripPrefix.start V+h) q-
      PhysicalStripPrefix.ceilDiv (PhysicalStripPrefix.start V) q)
    (q*PhysicalStripPrefix.ceilDiv (PhysicalStripPrefix.start V) q) q
  omega

end BitPrivateStripFloorPrice

set_option linter.hashCommand false in
#print axioms BitPrivateStripFloorPrice.prefix_value
set_option linter.hashCommand false in
#print axioms BitPrivateStripFloorPrice.prefix_bound
