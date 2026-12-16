module

public import BitZControl

@[expose] public section

/-! Sequential trial division uses equal-width words and X's binary
long-division verifier. A hit stops the scan immediately. -/
namespace BitZTrial
open BitXHeap
open PersistentTrialDivision (Progress scan step test result)
open BitZControl (power power_value)
local infixr:65 " ;; " => Traffic.seq
set_option maxHeartbeats 2400000

def probe (v : ℕ) : Traffic := check v ;; verifier v v

def loop (x count d : Word) : Option Word × Traffic :=
  if _h : isZero count then (none,check x.length)
  else if verify x d then (some d,probe x.length)
  else
    let t := loop x (dec count) (inc d)
    (t.1,probe x.length ;; t.2)
termination_by value count
decreasing_by exact dec_lt _ _h

def answer : Progress → Option ℕ
  | .searching _ => none
  | .found d => some d

theorem probe_bound (v : ℕ) :
    (probe v).draws = 0 ∧ (probe v).price 32 v ≤ (v+2)*(8*sweepMax 32 v) := by
  simp only [probe,Traffic.draws,verifier,check_draws,Nat.mul_zero,Nat.add_zero,
    true_and,Traffic.price]
  rw [Nat.succ_mul (v+1) (8*sweepMax 32 v)]
  exact (Nat.add_comm _ _).le.trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (check_le _ _)) (check_le _ _))

theorem check_eq {N d v : ℕ} (x : N < 2^v) (y : d < 2^v) :
    verify (encode v N) (encode v d) = test N d := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff _ _ (by simp),value_encode x,value_encode y,PersistentTrialDivision.test_ok]
  rfl

theorem correct {N d v n : ℕ} (x : N < 2^v) (room : d+n < 2^v) :
    let a := loop (encode v N) (encode v n) (encode v d)
    a.1.map value = answer (scan N n (.searching d)) ∧
      a.2.draws = 0 ∧ a.2.price 32 v ≤ (n+1)*((v+2)*(8*sweepMax 32 v)) := by
  have base := probe_bound v
  induction n generalizing d with
  | zero =>
    have zero := (zero_encode (by omega : 0 < 2^v)).mpr rfl
    rw [loop,dite_eq_left zero,encode_length]
    refine ⟨rfl,check_draws _,?_⟩
    simp only [Nat.zero_add,Nat.one_mul]
    exact (check_le _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  | succ n ih =>
    have enough : n+1 < 2^v := by omega
    have nz := mt (zero_encode enough).mp (Nat.succ_ne_zero n)
    rw [loop,dite_eq_right nz,check_eq x (by omega),encode_length,scan,PersistentTrialDivision.step]
    cases hit : test N d with
    | true =>
      simp only [ite_true,PersistentTrialDivision.hold,answer,Option.map_some,
        value_encode (by omega : d < 2^v)]
      exact ⟨True.intro,base.1,base.2.trans (Nat.le_mul_of_pos_left _ (by omega))⟩
    | false =>
      obtain ⟨ans,quiet,cost⟩ := ih (d:=d+1) (by omega)
      simp only [Bool.false_eq_true,ite_false,dec_encode enough,inc_encode (by omega : d+1 < 2^v),
        Traffic.draws,Traffic.price]
      refine ⟨ans,by rw [base.1,quiet],?_⟩
      rw [Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add cost base.2

end BitZTrial
