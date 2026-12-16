module

public import BitYSetupSave
public import BitYGaussianTape

@[expose] public section

/-! Price all six curried applications to the field finalizer on an
actual packet that reached the end of the Gaussian coefficient tape. -/
namespace BitYSetup.Field
open BitXCode BitYCost BitYProbeCount
open BitXCode (index)
open FieldIncidences (Form)
set_option maxRecDepth 23000
set_option maxHeartbeats 4200000
noncomputable section

def finalFrame (N n Q r : ℕ) (xs : List (Option ℤ)) (u ρ : T) :=
  let p := finishBody Guard.program
  frame (Guard.tree xs) p (frame (headValue Q r) (lambdas 1 p)
    (frame u (lambdas 2 p) (frame .nil (lambdas 3 p)
      (frame (num n) (lambdas 4 p) (frame (num N) (lambdas 5 p) ρ)))))

def charge (N n Q r A D K B : ℕ) := finalFee N n Q r (n+2) (A+D+24) K B + 15

theorem finalize {N n Q r A D K B σ : ℕ} [NeZero N] {base : ℕ → ℕ → Form (n+2)}
    {xs : List (Option ℤ)} {u v m ρ : T} {a b c d e f : T} {i j k l p q : ℕ}
    {w t : List Bool}
    (hN : Within a ρ (num N) i) (hn : Within b ρ (num n) j) (hi : Within c ρ .nil k)
    (hb : Within d ρ u l) (hh : Within e ρ (headValue Q r) p) (hx : Within f ρ (Guard.tree xs) q)
    (ib : InitR n base u) (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (cost : ∀ j, Call v (num j.val) (integer (base Q r j)) K)
    (size : ∀ j, (base Q r j).natAbs.size ≤ B)
    (gauss : RoughDyadicCoefficientCursor.run σ N.size (n+2) w = some (xs,t))
    (radius : (FiniteGaussianCost.radius σ N.size).size ≤ B) :
    ∃ y, Within (.app (.app (.app (.app (.app (.app (finish Guard.program) a) b) c) d) e) f) ρ y
      (i+j+k+l+p+q+charge N n Q r A D K B) ∧
      OutcomeR N (Strong n) (BitNumericalFieldSetup.finish (N:=N) base (.row (Q,r)) xs) y := by
  let z := finalFrame N n Q r xs u ρ
  have h := exact_cost (BitYTrie.frame_counted 1 (headValue Q r) (ρ:=z) rfl)
  have fn := exact_cost (BitYTrie.frame_counted 2 u (ρ:=z) rfl)
  have arg := h.right.left
  have app : Within applyBase z v (A+D+24) :=
    (right.run (left.run fn arg.left) arg.right).mono (by omega)
  obtain ⟨_,len,lim⟩ := BitYGaussian.vector_out gauss
  have ix : RL (RO RI) xs (Guard.tree xs) := by
    have rel := BitYGaussian.output_ok (some (xs,t))
    obtain ⟨a,eq,b,c,hbc,hb,_⟩ := rel
    change T.pair (.pair (Guard.tree xs) (.bits t)) .nil = .pair a .nil at eq
    cases eq
    cases hbc
    exact hb
  obtain ⟨y,run,good⟩ := body_cost (N:=N) (n:=n) (Q:=Q) (r:=r) (ρ:=z)
    rfl rfl rfl rfl rfl ib ix app cost size (fun i => (lim i).trans radius)
  rw [len] at run
  refine ⟨y,?_,good⟩
  exact (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app .lam hN .lam) hn .lam) hi .lam) hb .lam) hh .lam) hx run).mono
    (by unfold charge; omega)

end
end BitYSetup.Field
#print axioms BitYSetup.Field.finalize
