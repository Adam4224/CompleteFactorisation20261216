module

public import BitYSetupBase

@[expose] public section

/-! Costs of the actual signed operations in the emitted correction.
A binary digit keeps the multiplier charge linear in the larger width. -/
namespace BitYBaseCalls
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitOrderedBaseSeed (digits correction)
open BitYSetup.Field (baseForm)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 5800000

variable {x y ρ : T} {a b : ℤ} {p q : ℕ}

theorem addZ (h : Within x ρ (integer a) p) (k : Within y ρ (integer b) q) :
    Within (.app (.app intAddCode x) y) ρ (integer (a+b))
      (p+q+121*(a.natAbs.size+b.natAbs.size)+125) := by
  obtain ⟨_,s,u⟩ := h
  obtain ⟨_,t,v⟩ := k
  exact Within.mono (BitYArithmetic.intAdd_counted u v) (by omega)

theorem subZ (h : Within x ρ (integer a) p) (k : Within y ρ (integer b) q) :
    Within (.app (.app intSubCode x) y) ρ (integer (a-b))
      (p+q+136*(a.natAbs.size+b.natAbs.size)+168) := by
  obtain ⟨_,s,u⟩ := h
  obtain ⟨_,t,v⟩ := k
  exact Within.mono (BitYArithmetic.intSub_counted u v) (by omega)

def castNat (X : T) := T.app (.lam (.app ofNatCode (ix 0))) X

theorem binMul {m : ℕ} (h : Within x ρ (num m) p) (k : Within y ρ (integer b) q)
    (l : b.natAbs.size ≤ 1) :
    Within (.app (.app intMulCode (castNat x)) y) ρ (integer ((m:ℤ)*b))
      (p+q+154*m.size+140) := by
  have z : Within (castNat x) ρ (integer m) (p+10) :=
    (Within.app .lam h (Within.app .lam .arg (Within.mk .literal .arg))).mono (by omega)
  obtain ⟨_,s,u⟩ := z
  obtain ⟨_,t,v⟩ := k
  have r := Nat.mul_le_mul_left m.size (show 64*b.natAbs.size+60 ≤ 124 by omega)
  exact Within.mono (BitYArithmetic.intMul_counted u v)
    (by unfold BitYArithmetic.intMulCost; rw [Int.natAbs_natCast]; omega)

def prevCode := T.branch (.app (.app eqCode (ix 0)) (.literal (num 0)))
    (.app (ix 1) (.app (.app subCode (ix 0)) (.literal (num 1))))
    (.app ofNatCode (.literal (num 0)))

theorem prev {i K : ℕ} {h : ℕ → ℤ}
    (a : Within (ix 0) ρ (num i) 2) (b : Within (ix 1) ρ x 4)
    (f : Call x (num (i-1)) (integer (h (i-1))) K) :
    Within prevCode ρ (integer (if i=0 then 0 else h (i-1))) (15*i.size+K+300) := by
  have test := BitYPre.eq_apply a (Within.literal (y:=num 0))
  have t : (0:ℕ).size = 0 := by decide
  rw [t,min_eq_right (Nat.zero_le _)] at test
  by_cases hi : i = 0
  · rw [decide_eq_true hi] at test
    rw [ite_eq_left hi]
    exact (Within.yes test (.app .lam .literal (.mk .literal .arg))).mono (by omega)
  rw [decide_eq_false hi] at test
  rw [ite_eq_right hi]
  have sub : Within (.app (.app subCode (ix 0)) (.literal (num 1))) ρ (num (i-1)) (15*i.size+177) := by
    obtain ⟨_,le,ev⟩ := a
    have one : (1:ℕ).size = 1 := by decide
    exact Within.mono (BitYArithmetic.sub_counted ev (.literal (v:=num 1))) (by omega)
  exact (Within.no test (f.run b sub)).mono (by omega)

end
end BitYBaseCalls
#print axioms BitYBaseCalls.prev
