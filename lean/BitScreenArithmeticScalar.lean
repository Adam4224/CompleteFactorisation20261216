module

public import BitScreenArithmeticAffine
public import GuardedEllipticStreaming

@[expose] public section

/-! Astra 6.2. Binary scalar arithmetic and repeated prime stages. -/
namespace BitScreenArithmetic
open GuardedCantorArithmetic GuardedEllipticArithmetic
set_option maxHeartbeats 420000
set_option maxRecDepth 3200

def bindMeter {A B : Type*} (first : Result A×ℕ) (next : A→Result B×ℕ) : Result B×ℕ :=
  match first.1 with
  | .invalid => (.invalid,first.2)
  | .factor d => (.factor d,first.2)
  | .ok a => let last := next a; (last.1,first.2+last.2)

theorem bind_value {A B : Type*} (first : Result A×ℕ) (next : A→Result B×ℕ) :
    (bindMeter first next).1=first.1.bind (fun a=>(next a).1) := by
  obtain ⟨result, cost⟩ := first
  cases result <;> rfl

theorem bind_count {A B : Type*} (first : Result A×ℕ) (next : A→Result B×ℕ)
    (cap : ℕ) (bounded : ∀a,(next a).2≤cap) : (bindMeter first next).2≤first.2+cap := by
  unfold bindMeter
  cases first.1 with
  | invalid => exact Nat.le_add_right _ _
  | factor d => exact Nat.le_add_right _ _
  | ok a => exact Nat.add_le_add_left (bounded a) _

def multiplyMeter {n : ℕ} (A : ZMod n) (P : RawPoint (ZMod n)) (k : ℕ) : Result (RawPoint (ZMod n))×ℕ :=
  if zero : k=0 then (.ok .infinity,1) else
    let recursed := multiplyMeter A P k.div2
    let final := bindMeter recursed (fun half => bindMeter (addMeter A half half) fun twice =>
      if k.bodd then addMeter A twice P else (.ok twice,0))
    (final.1,final.2+2)
termination_by k
decreasing_by exact Nat.binaryRec_decreasing ‹k≠0›

theorem multiply_value {n : ℕ} (pos : 0<n) (A : ZMod n) (P : RawPoint (ZMod n)) (k : ℕ) :
    (multiplyMeter A P k).1=GuardedEllipticStages.multiply A P k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [multiplyMeter,GuardedEllipticStages.multiply]
    by_cases zero : k=0
    · simp only [dif_pos zero,if_pos zero]
    · simp only [dif_neg zero,if_neg zero,bind_value,ih k.div2 (Nat.binaryRec_decreasing zero),add_value pos]
      cases k.bodd <;> simp only [Bool.false_eq_true,if_false,if_true,add_value pos]

private theorem size_step {k : ℕ} (zero : k≠0) : k.size=k.div2.size+1 := by
  have bit := Nat.bit_bodd_div2 k
  have size := Nat.size_bit (b:=k.bodd) (n:=k.div2) (bit.symm ▸ zero)
  rwa [bit] at size

theorem multiply_count {n : ℕ} (pos : 0<n) (A : ZMod n) (P : RawPoint (ZMod n)) (k : ℕ) :
    (multiplyMeter A P k).2≤1+(12*n.size+84)*k.size := by
  let unit := 6*n.size+41
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [multiplyMeter]
    by_cases zero : k=0
    · simp only [dite_eq_left zero]
      subst k
      simp
    · simp only [dif_neg zero]
      have recursed := ih k.div2 (Nat.binaryRec_decreasing zero)
      have twice (half : RawPoint (ZMod n)) :
          (bindMeter (addMeter A half half) (fun Q=>if k.bodd then addMeter A Q P else (.ok Q,0))).2≤
            unit+unit := (bind_count _ _ unit (by
              intro Q
              cases k.bodd
              · exact Nat.zero_le _
              · exact add_count pos A Q P)).trans (Nat.add_le_add_right (add_count pos A half half) _)
      have paid := bind_count (multiplyMeter A P k.div2) _ (unit+unit) twice
      rw [size_step zero,Nat.mul_add,Nat.mul_one]
      dsimp only [unit] at paid
      omega

def runPrimeMeter {n : ℕ} (A : ZMod n) (r : ℕ) : ℕ→RawPoint (ZMod n)→Result (RawPoint (ZMod n))×ℕ
  | 0,P => (.ok P,1)
  | e+1,P =>
    let next := bindMeter (multiplyMeter A P r) (runPrimeMeter A r e)
    (next.1,next.2+1)

theorem prime_value {n : ℕ} (pos : 0<n) (A : ZMod n) (r e : ℕ) (P : RawPoint (ZMod n)) :
    (runPrimeMeter A r e P).1=GuardedEllipticStreaming.runPrime A r e P := by
  induction e generalizing P with
  | zero => rfl
  | succ e ih =>
    simp only [runPrimeMeter,GuardedEllipticStreaming.runPrime,bind_value,multiply_value pos]
    cases GuardedEllipticStages.multiply A P r <;> simp only [Result.bind, ih]

theorem prime_count {n : ℕ} (pos : 0<n) (A : ZMod n) (r e : ℕ) (P : RawPoint (ZMod n)) :
    (runPrimeMeter A r e P).2≤1+e*(2+(12*n.size+84)*r.size) := by
  induction e generalizing P with
  | zero => simp only [runPrimeMeter,Nat.zero_mul,add_zero,le_rfl]
  | succ e ih =>
    have paid := bind_count (multiplyMeter A P r) (runPrimeMeter A r e) _ ih
    have mul := multiply_count pos A P r
    rw [runPrimeMeter,Nat.succ_mul]
    dsimp only
    omega

def logMeter (r M : ℕ) : ℕ×ℕ :=
  if h : r≤M ∧ 1<r then
    let p := logMeter r (M/r)
    (p.1+1,p.2+1)
  else (0,1)
termination_by M
decreasing_by exact Nat.div_lt_self ((Nat.zero_lt_one.trans h.2).trans_le h.1) h.2

theorem log_exact (r M : ℕ) : logMeter r M=(Nat.log r M,Nat.log r M+1) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rw [logMeter]
    by_cases ok : r≤M ∧ 1<r
    · have logPos := Nat.log_pos ok.2 ok.1
      have logStep : Nat.log r (M / r) + 1 = Nat.log r M := by
        rw [Nat.log_div_base]
        omega
      simp only [dite_eq_left ok,
        ih _ (Nat.div_lt_self ((Nat.zero_lt_one.trans ok.2).trans_le ok.1) ok.2), logStep]
    · have logZero : Nat.log r M = 0 := Nat.log_eq_zero_iff.mpr (by omega)
      simp only [dite_eq_right ok, logZero, Nat.zero_add]

private theorem addition_floor (r : ℕ) : r.size≤GuardedEllipticStreaming.additionBudget r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rw [GuardedEllipticStreaming.additionBudget]
    by_cases zero : r=0
    · simp [zero]
    · rw [if_neg zero,size_step zero]
      have smaller := ih _ (Nat.binaryRec_decreasing zero)
      omega

theorem prime_log_count {n r : ℕ} (pos : 0<n) (prime : r.Prime) (A : ZMod n)
    (y : ℕ) (P : RawPoint (ZMod n)) :
    let M := GuardedEllipticStages.upper y
    let e := logMeter r M
    e.2+(runPrimeMeter A r e.1 P).2≤4*M.size*(12*n.size+87)+2 := by
  dsimp only
  rw [log_exact]
  let M := GuardedEllipticStages.upper y
  let e := Nat.log r M
  let c := 12*n.size+84
  change (e+1)+(runPrimeMeter A r e P).2≤4*M.size*(c+3)+2
  have work := prime_count pos A r e P
  have plus := Nat.le_mul_of_pos_right e (Nat.size_pos.mpr prime.pos)
  have region : e*r.size≤4*M.size := (Nat.mul_le_mul_left _ (addition_floor r)).trans
    (GuardedEllipticStreaming.perPrimeAdditionBudget y r prime)
  calc
    _ ≤ (e+1)+(1+e*(2+c*r.size)) := Nat.add_le_add_left work _
    _ = 3*e+(e*r.size)*c+2 := by ring
    _ ≤ 3*(e*r.size)+(e*r.size)*c+2 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ plus) _) _
    _ = (e*r.size)*(c+3)+2 := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ region) _

end BitScreenArithmetic
