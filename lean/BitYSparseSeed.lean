module

public import BitYLinearFees
public import BitYLinearSearch

@[expose] public section

/-! The mounted solver's deterministic seed routine, including its exact
source account. The actual cost is linear in 2^width up to powers of
width and of the bit length of m. -/
namespace BitYSparseSeed
open BitXCode BitYFeasible BitYCost BitYList BitYSeed BitYBinary
open SparseBitSeed (candidates)
open SparseBitPolynomial (Word)
open SparseSolverField (width)
open BitSparseSeedClock (seed search)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def atDegree (d : ℕ) : Option Word × ℕ :=
  let s := search d (candidates d)
  (s.1,generate d+extFee d+s.2)

theorem seed_eq (m : ℕ) : seed m = atDegree (width m) := by
  simp only [seed,atDegree,generate,BitSparseSeedClock.low_words_value,ext_eq,
    BitSparseSeedClock.extend_value,candidates]

theorem all : Linear num id (fun d => output (atDegree d)) := by
  let z := fun d => search d (candidates d)
  let input := fun d => T.pair (num d) (output (z d))
  apply Linear.bind ((lift (Fast.input (e:=num) (w:=id))).pair scan)
  have d : Bounded input id id := ⟨Num.of_small Small.scale
    (Fast.left (y:=fun d => output (z d)) Fast.input),Small.scale⟩
  have endpair : Fast input id (fun d => T.pair (option (z d).1) (num (z d).2)) :=
    Fast.right (x:=num) Fast.input
  have price : Num input id (fun d => (z d).2) :=
    ⟨bound (w:=id) (l:=candidates) (fun d => List.suffix_refl _),endpair.right⟩
  exact endpair.left.pair (((genNum d).add (extNum d)).add price).fast

theorem uniform : ∃ p : T, ∃ j : ℕ, ∀ d c,
    Within p (.pair (num d) c) (output (atDegree d)) (2^d*(d+2)^j) := by
  obtain ⟨p,_,⟨j,hj⟩,run⟩ := all
  exact ⟨p,j,fun d c => (run d c).mono (Nat.mul_le_mul_left _ (hj d))⟩

theorem widthFast : Unary width :=
  ((Num.const 2).clog ((Num.const 64).mul (natural.power 2))).fast

def engine := Classical.choose uniform
def degree := Classical.choose (Classical.choose_spec uniform)
def seedBody : T := .app (.lam engine) (body widthFast)
def cost (m : ℕ) :=
  (m.size+2)^BitYSeed.exp widthFast+2^(width m)*(width m+2)^degree+2

theorem counted (m : ℕ) (c : T) :
    Within seedBody (.pair (num m) c) (output (seed m)) (cost m) := by
  rw [seed_eq]
  have run : ∀ t, Within engine (.pair (num (width m)) t) (output (atDegree (width m)))
      (2^width m*(width m+2)^degree) :=
    Classical.choose_spec (Classical.choose_spec uniform) _
  exact (Within.app .lam (priced widthFast m c) (run _)).mono (by unfold cost; omega)

theorem option_ok (z : Option Word) : RO (RL (RZ 2)) z (option z) := by
  cases z with
  | none => rfl
  | some v => exact ⟨_,rfl,repr _⟩

theorem seed_counted {m : ℕ} (_pos : 0<m) (ρ : T) :
    ∃ t, Within seedBody (.pair (num m) (.pair seedBody ρ))
      (.pair t (num (seed m).2)) (cost m) ∧ RO (RL (RZ 2)) (seed m).1 t :=
  ⟨_,counted _ _,option_ok _⟩

def seedCode := T.lam seedBody
theorem rule (ρ : T) :
    Realizes (Arrow RN (fun _ => RP (RO (RL (RZ 2))) RN)) seed seedCode ρ := by
  apply Realizes.lam
  rintro m _ rfl
  exact ⟨_,(counted m _).value,_,_,rfl,option_ok _,rfl⟩

end
end BitYSparseSeed
set_option linter.hashCommand false in
#print axioms BitYSparseSeed.seed_counted
set_option linter.hashCommand false in
#print axioms BitYSparseSeed.rule
