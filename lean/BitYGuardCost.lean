module

public import BitYGuardConvert
public import BitYBackendRate
public import BitYFixedOps
public import BitYPreAuto
public import BitYArithmeticEuclid

@[expose] public section

/-! Operational costs for the actual shared class conversion and guard.
The compiled guard runs Euclid twice, once to store the candidate and
once inside the emitted decidable coprimality test. -/
namespace BitYGuarded
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000

variable {a n i j : ℕ} {x y ρ : T}

theorem gcd (p : Within x ρ (num a) i) (q : Within y ρ (num n) j) :
    Within ((gcdCode.app x).app y) ρ (num (a.gcd n)) (i+j+BitYArithmetic.gcdCost a n) := by
  obtain ⟨_,s,u⟩ := p
  obtain ⟨_,t,v⟩ := q
  exact Within.mono (BitYArithmetic.gcd_counted u v) (by omega)

def checkCost (a n : ℕ) := 2*BitYArithmetic.gcdCost a n+500

theorem coprime (p : Within x ρ (num a) i) (q : Within y ρ (num n) j) :
    Within ((YPrograms.code.Nat.instDecidableCoprime.app x).app y) ρ
      (.bit (decide (a.gcd n=1))) (i+j+BitYArithmetic.gcdCost a n+300) := by
  let e := put [num a,num n] YPrograms.code.Nat.instDecidableCoprime ρ
  have h := BitYPre.eq_apply (gcd (idx 1 (num a) (env:=e) rfl)
    (idx 0 (num n) (env:=e) rfl)) (Within.literal (y:=num 1))
  exact (Within.app (.app .lam p .lam) q (.app (.app .lam h .lam) .literal Within.outer.left)).mono
    (by rw [show Nat.size 1=1 by decide]; omega)

def result (a n : ℕ) : T :=
  if a.gcd n=1 then .nil else .pair (num (a.gcd n)) .nil

theorem guard_apply (q : Within y ρ (num n) j) (p : Within x ρ (num a) i) :
    Within ((YPrograms.code.PrivateChronological.guard.app y).app x) ρ
      (result a n) (j+i+checkCost a n) := by
  let e := put [num n,num a] YPrograms.code.PrivateChronological.guard ρ
  let body := YPrograms.code.PrivateChronological.guard.right.right.right.left.right
  let d := push (num (a.gcd n)) body e
  have h := gcd (idx 0 (num a) (env:=e) rfl) (idx 1 (num n) (env:=e) rfl)
  have c := coprime (idx 1 (num a) (env:=d) rfl) (idx 2 (num n) (env:=d) rfl)
  by_cases eq : a.gcd n=1
  · rw [decide_eq_true eq] at c
    rw [result,ite_eq_left eq]
    exact (Within.app (.app .lam q .lam) p (.app .lam h (c.yes .literal))).mono
      (by unfold checkCost; omega)
  · rw [decide_eq_false eq] at c
    rw [result,ite_eq_right eq]
    exact (Within.app (.app .lam q .lam) p (.app .lam h
      (c.no (.app .lam .arg (Within.arg.mk .literal))))).mono (by unfold checkCost; omega)

def allCost (n : ℕ) :=
  let w := n.size+3
  discFee n + (2*((w+w+1)*BitYArithmetic.gcdStepCost w+20)+500) + 1500

theorem uniform (t : KalaiClassLaw.Reduced n) :
    discFee n + checkCost t.a n + 1500 ≤ allCost n := by
  have h : t.a ≤ 4*n := by
    have p : t.a^2 ≤ 4*n := t.leading_square_bound
    nlinarith [Nat.zero_le t.a]
  have b : t.a.size ≤ n.size+3 := by
    have f := (Nat.size_le_size h).trans (BitYArithmetic.size_mul 4 n)
    rw [show Nat.size 4=3 by decide] at f
    omega
  have w : max t.a.size n.size ≤ n.size+3 := by omega
  unfold allCost checkCost BitYArithmetic.gcdCost BitYArithmetic.gcdStepCost
  dsimp only
  gcongr
  omega

theorem cost_rate {X : ℕ→Type} :
    BitYBackend.Rate (X:=X) 0 (fun N _=>allCost N) := by
  have c := BitYBackend.Rate.c (X:=X)
  have b := BitYBackend.Rate.bits (X:=X)
  have w := b.add (c 3)
  have d := ((c 200).left b).add (c 600)
  have t := (w.left (((c 159).left w).add (c 192))).add (c 48)
  have h := (((w.add w).add (c 1)).left t).add (c 20)
  exact (d.add (((c 2).left h).add (c 500))).add (c 1500)

end
end BitYGuarded
#print axioms BitYGuarded.guard_apply
#print axioms BitYGuarded.cost_rate
