module

public import KalaiFactoredBits
public import PhysicalRationalPrimeClock
public import NativeExactPrimeTest

@[expose] public section

/-! Astra 6.2. The Kalai factor-and-retain cursor runs the same exact
bounded prime test as the fair-bit public setup. On every tape the
retained factors and the unconsumed suffix agree with the checked
private class sampler. -/
namespace KalaiNativePrimeClock
open KalaiFactoredBits NativePrimeInstructionClock
open PhysicalRationalPrimeClock (perCandidate)
set_option maxHeartbeats 1600000

structure Trial where
  factors : Option (List ℕ)
  remaining : List Bool
  primeCharge : ℕ

def project (r : Trial) : Option (List ℕ)×List Bool := (r.factors,r.remaining)

def run (C M blocks : ℕ) : ℕ→ℕ→ℕ→List Bool→Trial
  | 0,_,_,bits => ⟨none,bits,0⟩
  | t+1,a,m,bits =>
    if a≤M then
      let r := readIndex m blocks bits
      match r.value with
      | none => ⟨none,r.remaining,0⟩
      | some k =>
        if k=0 then ⟨some [],r.remaining,0⟩
        else
          let j := k+1
          let verdict := meteredTest C j
          let price := verdict.2*(8*(j.size+1)+C.size)^2
          if verdict.1 then
            if a*j≤M then
              let next := run C M blocks t (a*j) j r.remaining
              ⟨next.factors.map (List.cons j),next.remaining,price+next.primeCharge⟩
            else ⟨none,r.remaining,price⟩
          else
            let next := run C M blocks t a j r.remaining
            ⟨next.factors,next.remaining,price+next.primeCharge⟩
    else ⟨none,bits,0⟩

theorem run_eq {C : ℕ} (correct : ∀ p,NativeEulerJacobi.test C p=true ↔ p.Prime)
    (M blocks t a m : ℕ) (bits : List Bool) :
    project (run C M blocks t a m bits)=executeTape M blocks t a m bits := by
  induction t generalizing a m bits with
  | zero => rfl
  | succ t ih =>
    by_cases ca : a≤M
    · rw [run,executeTape,if_pos ca,if_pos ca]
      cases e : (readIndex m blocks bits).value with
      | none => simp only [e]; rfl
      | some k =>
        by_cases k0 : k=0
        · simp only [e,k0,if_true]; rfl
        · simp only [e,if_neg k0,test_value,correct]
          by_cases pr : (k+1).Prime
          · simp only [if_pos pr]
            by_cases cap : a*(k+1)≤M
            · simp only [if_pos cap]
              have nx := ih (a*(k+1)) (k+1) (readIndex m blocks bits).remaining
              have en := congrArg Prod.fst nx
              have tail := congrArg Prod.snd nx
              exact Prod.ext (congrArg (Option.map (List.cons (k+1))) en) tail
            · simp only [if_neg cap]; rfl
          · simp only [if_neg pr]
            exact ih a (k+1) (readIndex m blocks bits).remaining
    · rw [run,executeTape,if_neg ca,if_neg ca]
      rfl

theorem run_bound (C M blocks t a m U : ℕ) (hM : m≤U) (bits : List Bool) :
    (run C M blocks t a m bits).primeCharge≤t*perCandidate C U := by
  induction t generalizing a m bits with
  | zero => simp [run]
  | succ t ih =>
    by_cases ca : a≤M
    · rw [run,if_pos ca]
      cases e : (readIndex m blocks bits).value with
      | none => simp only [e]; exact Nat.zero_le _
      | some k =>
        by_cases k0 : k=0
        · simp only [e,if_pos k0]; exact Nat.zero_le _
        · simp only [e,if_neg k0]
          have lt := readIndex_lt m blocks bits e
          have kl : k+1≤U := (Nat.succ_le_iff.mpr lt).trans hM
          have charge : bitClock C (k+1)≤perCandidate C U :=
            (bitClock_bound C (k+1)).trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size kl) _) _))
          have boundEq : (t+1)*perCandidate C U=perCandidate C U+t*perCandidate C U := by ring
          rw [boundEq]
          split
          · split
            · exact Nat.add_le_add charge (ih _ _ kl _)
            · exact charge.trans (Nat.le_add_right _ _)
          · exact Nat.add_le_add charge (ih _ _ kl _)
    · rw [run,if_neg ca]
      exact Nat.zero_le _

def retain (C M blocks t : ℕ) (bits : List Bool) : Trial :=
  let r := run C M blocks t 1 M bits
  match r.factors with
  | none => r
  | some fs =>
    let coin := KalaiExactCoin.execute fs.prod M blocks r.remaining
    ⟨if coin.value=some true then some fs else none,coin.remaining,r.primeCharge⟩

theorem retained_eq {C : ℕ} (correct : ∀ p,NativeEulerJacobi.test C p=true ↔ p.Prime)
    (M blocks t : ℕ) (bits : List Bool) :
    project (retain C M blocks t bits)=retainTape M blocks t bits := by
  unfold retain retainTape
  have e := run_eq correct M blocks t 1 M bits
  rw [←e]
  dsimp only [project]
  cases h : (run C M blocks t 1 M bits).factors <;> simp [h]

theorem retained_bound (C M blocks t : ℕ) (bits : List Bool) :
    (retain C M blocks t bits).primeCharge≤t*perCandidate C M := by
  have bound := run_bound C M blocks t 1 M M le_rfl bits
  unfold retain
  dsimp only
  split <;> exact bound

theorem exact_retained (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ C : ℕ,0<C ∧ ∀ M blocks t bits,project (retain C M blocks t bits)=retainTape M blocks t bits := by
  obtain ⟨C,cp,h⟩ := NativeExactPrimeTest.existsClock rh grh
  exact ⟨C,cp,retained_eq h⟩

end KalaiNativePrimeClock
