module

public import BitCMReduce

@[expose] public section

/-! Specialization of the three distinct complex roots of a short cubic. -/
noncomputable section
namespace BitCMRoots
open BitGenusCM BitCMReduce
set_option maxHeartbeats 1200000

theorem integral {O : ValuationSubring ℂ} {a b s : ℂ}
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : s^3+a*s+b=0) :
    O.valuation s ≤ 1 := by
  by_contra! gt
  have e : s^3 = -(a*s+b) := by linear_combination h
  have bound : O.valuation s ^ 3 ≤ O.valuation s := by
    rw [← map_pow,e,Valuation.map_neg]
    apply O.valuation.map_add_le _ (hb.trans gt.le)
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le ha
  have lt := pow_lt_pow_right₀ gt (by decide : 1 < (3:ℕ))
  rw [pow_one] at lt
  exact lt.not_ge bound

private theorem divided {a b x y : ℂ} (hx : x^3+a*x+b=0) (hy : y^3+a*y+b=0)
    (ne : x ≠ y) : x^2+x*y+y^2+a=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination hx - hy

variable {O : ValuationSubring ℂ} {a b x y : ℂ} {a' b' X Y : κ O}

private theorem root_red (ha : Red O a a') (hb : Red O b b') (rx : Red O x X)
    (hx : x^3+a*x+b=0) : X^3+a'*X+b'=0 := by
  have r := ((rx.pow 3).add (ha.mul rx)).add hb
  rw [hx] at r
  exact r.unique (Red.zero O)

private theorem div_red (ha : Red O a a') (rx : Red O x X) (ry : Red O y Y)
    (q : x^2+x*y+y^2+a=0) : X^2+X*Y+Y^2+a'=0 := by
  have r := (((rx.pow 2).add (rx.mul ry)).add (ry.pow 2)).add ha
  rw [q] at r
  exact r.unique (Red.zero O)

private theorem collision {k : Type} [Field k] {x y a : k}
    (hx : 3*x^2+a=0) (hy : 3*y^2+a=0) (q : x^2+x*y+y^2+a=0) : x = y := by
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination hx + hy - 2*q

private theorem discriminant {k : Type} [Field k] {x y a b : k}
    (q : x^2+x*y+y^2+a=0) (hx : x^3+a*x+b=0)
    (sx : 3*x^2+a ≠ 0) (sy : 3*y^2+a ≠ 0) : 4*a^3+27*b^2 ≠ 0 := by
  have ea : a = -(x^2+x*y+y^2) := by linear_combination q
  have eb : b = x*y*(x+y) := by linear_combination hx - x*q
  have e : ((3*x^2+a)*(3*y^2+a))^2 = -(x-y)^2 * (4*a^3+27*b^2) := by
    rw [ea,eb]
    ring
  intro zero
  exact pow_ne_zero 2 (mul_ne_zero sx sy) (by rw [e,zero,mul_zero])

theorem roots {O : ValuationSubring ℂ} {a b : ℂ} {a' b' : κ O}
    (ha : Red O a a') (hb : Red O b b') (large : a' ≠ 0 ∨ b' ≠ 0)
    (three : (3:κ O) ≠ 0)
    (r : Fin 3 → ℂ) (inj : Function.Injective r) (h : ∀ i, (r i)^3+a*(r i)+b=0) :
    (∀ c : κ O, c^3+a'*c+b'=0 → ∃ x : ℂ, Red O x c ∧ x^3+a*x+b=0) ∧
    ∃ (i : Fin 3) (c : κ O), Red O (r i) c ∧ 3*c^2+a' ≠ 0 ∧
      (∀ s : ℂ, s^3+a*s+b=0 → s ≠ r i → ∀ d : κ O, Red O s d →
        3*d^2+a' ≠ 0 → 4*a'^3+27*b'^2 ≠ 0) := by
  let R := fun i => red O (r i)
  have rr (i) : Red O (r i) (R i) := ⟨integral ha.val hb.val (h i),rfl⟩
  have q (i j : Fin 3) (ne : i ≠ j) :=
    divided (h i) (h j) (inj.ne ne)
  have q01 := q 0 1 (by decide)
  have q02 := q 0 2 (by decide)
  have sum : r 0+r 1+r 2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (inj.ne (show (1:Fin 3) ≠ 2 by decide)))
    linear_combination q01 - q02
  have sumR : R 0 + R 1 + R 2 = 0 := by
    have t := ((rr 0).add (rr 1)).add (rr 2)
    rw [sum] at t
    exact t.unique (Red.zero O)
  have d01 := div_red ha (rr 0) (rr 1) q01
  have d02 := div_red ha (rr 0) (rr 2) q02
  have root (i) := root_red ha hb (rr i) (h i)
  constructor
  · intro c hc
    have ea : a' = -((R 0)^2+R 0*R 1+(R 1)^2) := by linear_combination d01
    have eb : b' = R 0*R 1*(R 0+R 1) := by linear_combination root 0 - R 0*d01
    have ez : R 2 = -(R 0+R 1) := by linear_combination sumR
    have fac : (c-R 0)*(c-R 1)*(c-R 2) = 0 := by
      rw [ea,eb] at hc
      rw [ez]
      linear_combination hc
    rcases (mul_eq_zero.mp fac).imp_left mul_eq_zero.mp with (e|e)|e
    · exact ⟨r 0,sub_eq_zero.mp e ▸ rr 0,h 0⟩
    · exact ⟨r 1,sub_eq_zero.mp e ▸ rr 1,h 1⟩
    · exact ⟨r 2,sub_eq_zero.mp e ▸ rr 2,h 2⟩
  · have existsSimple : ∃ i, 3*(R i)^2+a' ≠ 0 := by
      by_contra! all
      have e1 := collision (all 0) (all 1) d01
      have e2 := collision (all 0) (all 2) d02
      have e : R 0 = 0 := by
        apply mul_left_cancel₀ three
        linear_combination sumR + e1 + e2
      have az := all 0
      have bz := root 0
      rw [e] at az bz
      simp only [zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),mul_zero,zero_add] at az bz
      exact large.elim (fun ne => ne az) (fun ne => ne bz)
    obtain ⟨i,si⟩ := existsSimple
    refine ⟨i,R i,rr i,si,?_⟩
    intro s hs ne d rs sd
    exact discriminant (div_red ha (rr i) rs (divided (h i) hs ne.symm)) (root i) si sd

end BitCMRoots
#print axioms BitCMRoots.integral
#print axioms BitCMRoots.roots
