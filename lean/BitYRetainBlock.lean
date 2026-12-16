module

public import BitYRetainMatrix

@[expose] public section

/-! One shared input for a matrix step. The test for stability and
both tie tests only need signs of differences. -/
namespace BitYGauss
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open BitYMetadata (Signed)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {S U : Type} {e : S → T} {w : S → ℕ}

open EllipticGaussReduction EllipticReducedKronecker
open PrivateBoundedGauss
variable {q : S → Form} {b c : S → Basis}

namespace FormPlan

theorem shared (h : FormPlan e w q) (p : BasisPlan e w b)
    (f : ∀ {r : S → T}, FormPlan r w q → BasisPlan r w b → BasisPlan r w c) :
    BasisPlan e w c := by
  let r := fun s => T.pair (triplet (q s)) (mat (b s))
  have t : Fast r w (fun s => T.pair (triplet (q s)) (mat (b s))) := .input
  have use := f (h.read t.left) ⟨p.width,t.right⟩
  exact ⟨use.width,Fast.bind id (h.fast.pair p.fast) use.fast⟩

theorem once (h : FormPlan e w q) (p : BasisPlan e w b) :
    BasisPlan e w (fun s => step (q s) (b s)) := by
  apply h.shared p
  intro r g z
  have a := (Signed.const 3).mul (g.left z)
  have c := (Signed.const 4).mul (g.right z)
  apply (BasisPlan.choose (less c a) (g.centered z.turn) z).same
  intro s
  by_cases st : Stable (q s) (b s)
  · have ng : ¬4*second (q s) (b s)<3*first (q s) (b s) := not_lt.mpr st
    rw [ite_eq_right ng,step,ite_eq_left st]
  · have g : 4*second (q s) (b s)<3*first (q s) (b s) := lt_of_not_ge st
    rw [ite_eq_left g,step,ite_eq_right st]

theorem triple (h : FormPlan e w q) (p : BasisPlan e w b) :
    BasisPlan e w (fun s => block (q s) (b s)) :=
  h.once (h.once (h.once p))

theorem order (h : FormPlan e w q) (p : BasisPlan e w b) :
    BasisPlan e w (fun s => ordered (q s) (b s)) := by
  apply h.shared p
  intro r g z
  exact BasisPlan.choose (less (g.right z) (g.left z)) (g.centered z.turn) z

theorem tie (h : FormPlan e w q) (p : BasisPlan e w b) :
    BasisPlan e w (fun s => fixTie (q s) (b s)) := by
  apply h.shared p
  intro r g z
  have a := g.left z
  have c := g.right z
  have neg := BasisPlan.choose (less (g.middle z) (.const 0)) z.turn z
  have ge := BasisPlan.choose (less c a) z neg
  apply (BasisPlan.choose (less a c) z ge).same
  intro s
  unfold fixTie
  split_ifs <;> first | rfl | omega

end FormPlan

theorem run_next (f : Form) (n : ℕ) (B : Basis) :
    run f (n+1) B = block f (run f n B) := by
  induction n generalizing B with
  | zero =>
    rw [run,run]
    split
    · rename_i st
      simp [block,step,st]
    · rfl
  | succ n ih =>
    by_cases st : Stable f B
    · simp [run,st,block,step]
    rw [run,ite_eq_right st,ih]
    conv_rhs => rw [run,ite_eq_right st]

end BitYGauss
#print axioms BitYGauss.FormPlan.triple
#print axioms BitYGauss.run_next
