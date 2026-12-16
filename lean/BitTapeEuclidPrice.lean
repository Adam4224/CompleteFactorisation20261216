module

public import BitTapeEuclidCoeff
public import BitTapeDivideCore

@[expose] public section

/-! The iteration bound is linear in the current quotient length
plus one. It includes testing the new remainder and both loop edges. -/
namespace BitTape.Euclid
open SparseRecoveryCodec (Code PolyTape degree? natDegree plus times)
open SparseRecoveryEuclid (trim Row first second)
open SparseRecoveryDivision (divide)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Degree (tally peak)
open BitTape.Field (word poly literal)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 12288
variable {k : ℕ}

open BitSparseRecovery (fits plus_length times_length trim_le)
open SparseRecoveryCodec (interpret)
open SparseRecoveryDivision (steps quotient_length)
open SparseRecoveryEuclid (interpret_update)
open Polynomial (degree_eq_natDegree degree_zero natDegree_zero)

theorem trim_idem (a : PolyTape k) : trim (trim a) = trim a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a x ih =>
    cases e : SparseRecoveryCodec.isZeroCode x <;> simp [Degree.trim_snoc,e,ih]

def unitPrice (k w : ℕ) := 100000*(w+1)*(k+1)^4

def stepPrice (k m : ℕ) (x y : ERow k) (q r u : PolyTape k) :=
  3+1+Divide.price k x.rem.length y.rem.length q.length +
    1+afterPrice k x y q r u + 1+testPrice k m (trim r).length

theorem price_bound {m w : ℕ} (small : m≤w) {x y : ERow k} (fx : fits w w x)
    (fy : fits w w y) (q r u : PolyTape k)
    (hq : q.length ≤ w) (hr : r.length ≤ w) (hu : u.length ≤ 2*w) :
    stepPrice k m x y q r u + 2 ≤ (q.length+1)*unitPrice k w := by
  rcases fx with ⟨hx,_,ha⟩
  rcases fy with ⟨hy,_,hb⟩
  have ht := (trim_le r).trans hr
  have hsum : x.den.length+q.length+y.den.length+1 ≤ w+w+w+1 := by omega
  unfold stepPrice afterPrice rotatePrice
  simp only [Field.poly_length]
  unfold PolyUpdate.price Divide.price Divide.per testPrice cleanPrice
  calc
    _ ≤ 3+1+(q.length+1)*((w+w+1)*(20000*(k+1)^4)) +
        1+(3000*(q.length+1)*(w+w+w+1)*(k+1)^3 + 1 +
          (w*(k+1)+w*(k+1)+4*(w*(k+1))+4*(w*(k+1))+21 +
           1 + 20*(w+1)*(k+2) + 1 + 20*(2*w+1)*(k+2))) +
        1+(20*(w+1)*(k+2)+2*w) + 2 := by gcongr
    _ ≤ _ := by unfold unitPrice; ring_nf; omega

variable (s : Seed k)

theorem width {w : ℕ} {x y : ERow k} (fx : fits w w x) (fy : fits w w y)
    (nz : interpret s y.rem ≠ 0) :
    let f := seedWord s
    let q := (divide f x.rem y.rem).1
    let r := (divide f x.rem y.rem).2
    q.length ≤ w ∧ r.length ≤ w ∧ (plus x.den (times f q y.den)).length ≤ 2*w := by
  intro f q r
  have hq : q.length ≤ w := by
    unfold q divide
    cases degree? y.rem with
    | none => simp
    | some d =>
      simp only [quotient_length,steps]
      cases e : degree? x.rem with
      | none => exact Nat.zero_le _
      | some z => exact (Nat.sub_le _ _).trans ((Degree.degree_lt e).trans_le fx.1)
  have hr : r.length ≤ w := (BitSparseRecovery.divide_rem_le s x.rem y.rem nz).trans fy.1
  refine ⟨hq,hr,?_⟩
  rw [plus_length]
  have := times_length f q y.den
  have := fx.2.2
  have := fy.2.2
  omega

theorem divisor {m : ℕ} (mp : 0<m) {x y : ERow k} (go : ¬natDegree y.rem < m)
    (ord : (interpret s y.rem).degree < (interpret s x.rem).degree) :
    interpret s y.rem ≠ 0 ∧ ∃ d,degree? y.rem = some d ∧ d ≤ x.rem.length := by
  have nz : interpret s y.rem ≠ 0 := by
    intro h
    have t := SparseRecoveryCodec.natDegree_value s y.rem
    rw [h,natDegree_zero] at t
    omega
  have de := SparseRecoveryCodec.degree_value s y.rem
  rw [degree_eq_natDegree nz] at de ord
  exact ⟨nz,_,de,(WithBot.coe_lt_coe.mp (ord.trans (SparseRecoveryCodec.interpret_degree s x.rem))).le⟩

theorem descent (pos : 0<k) (x y : ERow k) (nz : interpret s y.rem ≠ 0) :
    (interpret s (next (seedWord s) x y).rem).degree < (interpret s y.rem).degree := by
  have h : interpret s (next (seedWord s) x y).rem = interpret s x.rem % interpret s y.rem :=
    congrArg SparseForwardEuclid.Row.rem (interpret_update s pos x y)
  rw [h]
  exact EuclideanDomain.mod_lt _ nz

end BitTape.Euclid
#print axioms BitTape.Euclid.price_bound
#print axioms BitTape.Euclid.divisor
