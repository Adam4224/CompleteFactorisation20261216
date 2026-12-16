module

public import BitYFlagAccept
public import BitYSparseReports
public import BitYBackendRate

@[expose] public section

/-! Verification cost on the exact factor list returned by a report.
The product bound controls the successive powers and suffix products. -/
noncomputable section
namespace BitYFlagAccept
open BitXCode BitYCost BitYPre BitYPrivate
open BitYArithmetic (primeCode primePrice prime_counted powCost)
open BitPrivatePointInput (acceptTest labels)
open SmallPart (Factors value)
open BitXCode (index)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

open BitYSparse (FactorRoom)
open BitYBackend (Rate Cost)
open BitYArithmetic (powStepCost primePrice_bound)

def multiplier := 1000000 * (NativeLiteralPrimeTest.constant + NativeLiteralPrimeTest.constant.size + 1)
def unit (b : ℕ) :=
  multiplier*(b+1)^8 + 38*b + (b*powStepCost (b+1)+18) + b*(64*b+60)+400

def limit (b : ℕ) := 10+b*unit b+76*b+360+6

theorem work_le {b : ℕ} {fs : Factors} (ok : FactorRoom b fs) :
    work fs ≤ 10+fs.length*unit b := by
  induction fs with
  | nil => simp [work]
  | cons pe tail ih =>
    obtain ⟨p,e⟩ := pe
    have lab := ok.label List.mem_cons_self
    have a : p.size≤b := lab.1
    have x : e.size≤b := (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=e))).trans lab.2.1
    have valid := ok.1 _ List.mem_cons_self
    have lp : 0<p^e := Nat.pow_pos valid.1.pos
    have cert : ∀ z∈tail,z.1.Prime ∧ 0<z.2 := fun z hz=>ok.1 z (List.mem_cons_of_mem _ hz)
    have pos : 0<value tail :=
      lt_of_lt_of_le (by positivity : 0<2^tail.length) (PrivateFactorSearchLoop.lengthPrice tail cert)
    have product : p^e*value tail<2^b := ok.2
    have tailWidth := (Nat.le_mul_of_pos_left (value tail) lp).trans_lt product
    have y : (value tail).size≤b := Nat.size_le.mpr tailWidth
    have z : (p^e).size≤b := Nat.size_le.mpr ((Nat.le_mul_of_pos_right _ pos).trans_lt product)
    have below := ih ⟨cert,tailWidth⟩
    have prime : primePrice p.size≤multiplier*(b+1)^8 :=
      (primePrice_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right a 1) 8))
    have depth : max 1 (p^e).size≤b+1 := max_le (by omega) (by omega)
    have pow : powCost p e≤b*powStepCost (b+1)+18 := by
      unfold powCost powStepCost
      gcongr
    have mul : (p^e).size*(64*(value tail).size+60)≤b*(64*b+60) := by gcongr
    rw [work,List.length_cons,Nat.succ_mul tail.length (unit b)]
    have total : primePrice p.size + 38*p.size + powCost p e +
        (p^e).size*(64*(value tail).size+60)+400 ≤ unit b := by
      unfold unit
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add prime (Nat.mul_le_mul_left _ a)) pow) mul) _
    omega

theorem price_le {b : ℕ} {fs : Factors} (ok : FactorRoom b fs) : price fs+6≤limit b := by
  have w := (work_le ok).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ok.length) _)
  have v := Nat.size_le.mpr ok.2
  unfold limit price
  omega

theorem measured {A B C ρ t : T} {i j k y n b : ℕ} {fs : Factors}
    (room : FactorRoom b fs) (r : RFactors fs t)
    (a : Within A ρ (num y) i) (x : Within B ρ (num n) j) (c : Within C ρ t k) :
    Within (.app (.app (.app code A) B) C) ρ (.bit (acceptTest y n fs)) (i+j+k+limit b) :=
  (counted a x c r).mono (by have := price_le room; omega)

theorem rate {X : ℕ → Type} {b : Cost X} (h : Rate 0 b) :
    Rate 0 (fun N x=>limit (b N x)) := by
  have c := Rate.c (X:=X)
  have a := h.add (c 1)
  have step := ((c 2).left (a.left (((c 64).left a).add (c 60)))).add (c 77)
  have prime := (c multiplier).left (a.pow 8)
  have mult := h.left (((c 64).left h).add (c 60))
  have u := (((prime.add ((c 38).left h)).add ((h.left step).add (c 18))).add mult).add (c 400)
  exact ((((c 10).add (h.left u)).add ((c 76).left h)).add (c 360)).add (c 6)

theorem report_rate (X : ℕ → Type) : Rate 0 (fun N (_ : X N)=>limit (3*N.size+1)) :=
  rate (((Rate.c 3).left Rate.bits).add (Rate.c 1))

end BitYFlagAccept
set_option linter.hashCommand false in
#print axioms BitYFlagAccept.measured
