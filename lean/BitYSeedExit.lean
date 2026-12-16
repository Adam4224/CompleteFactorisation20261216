module

public import BitYSeedPair
public import BitYDispatchRate

@[expose] public section

/-! Isolate the continuation after constructing both seed objects.
The postcondition is needed only at actual seed values and environments. -/
namespace BitYSeedBuild
open BitXCode BitYCost BitYSparseCode BitYDispatch
open BitSeedSelection.IntegerSchedule
open BitYBackend (Rate Cost)
open Filter
open BitXHeap (Word)
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 28000

def curry : ℕ → T → T
  | 0,t => t
  | n+1,t => .lam (curry n t)
def put : List T → T → T → T
  | [],_,ρ => ρ
  | v::vs,p,ρ => put vs p.right (push v p.right ρ)

def fstSeed (c e : T) := closure (primary c e) (ix 11) (ix 10)
def sndSeed (c e : T) := closure (secondary c e) (ix 12) (ix 11)
def second (c e p : T) := T.app (.lam p) (sndSeed c e)
def first (c e p : T) := T.app (.lam (second c e p)) (fstSeed c e)
def stage (c e p : T) := T.app (.lam (first c e p)) BitYArithmetic.primeCode
def whole (c e p : T) := curry 11 (stage c e p)

def env (c e p : T) (k N : ℕ) (w : Word) (ρ : T) :=
  let data := [num k,num N,.nil,.nil,.nil,.nil,.bits w,num (mainDegree N-2),
    num (auxiliaryDegree k N-2),.nil,.nil]
  let r := put data (whole c e p) ρ
  push (.pair BitYArithmetic.primeCode.right r) (first c e p) r

def After (c e p : T) (k N : ℕ) (w : Word) (y : T) (n : ℕ) :=
  ∀ ρ x t,
    let a := env c e p k N w ρ
    let b := push x (second c e p) a
    Eval (fstSeed c e) a x → Eval (sndSeed c e) b t →
    Within p (push t p b) y n

variable {c e p y : T} {k N n : ℕ} {w : Word}

theorem assemble_count (run : After c e p k N w y n) :
    AtDegrees (whole c e p) k N w y (total k N + n) := by
  intro K U W A B ρ i j l r s hk hn hw ha hb
  let a := env c e p k N w ρ
  obtain ⟨x,f⟩ := primary_count c e (idx 11 (num k) (env:=a) rfl)
    (idx 10 (num N) (env:=a) rfl)
  let b := push x (second c e p) a
  obtain ⟨t,g⟩ := secondary_count c e (idx 12 (num k) (env:=b) rfl)
    (idx 11 (num N) (env:=b) rfl)
  have u : Within (first c e p) a y _ :=
    Within.app .lam f (Within.app .lam g (run ρ x t f.value g.value))
  have z := within_eval% (call (whole c e p) K U W A B) at ρ using [hk,hn,hw,ha,hb,u]
  exact z.mono (by unfold total; omega)

variable {D : ℕ → ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {a : ℝ}
  {f : Cost (History k rh grh D)}

def Body (c e p : T) (f : Cost (History k rh grh D)) : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, ∀ z : History k rh grh D N,
    ∃ y, After c e p k N z.suffix y (f N z)

theorem continuation {q : T} (late : 15 ≤ k) (gap : a < ceiling k)
    (bound : Rate a f) (run : Body c e p f) (link : Enters q (whole c e p)) :
    BitYPhase.ContinuingCost q k rh grh := by
  apply continuing late gap (((total_rate _ late).widen bound.sign).add bound) _ link
  filter_upwards [run] with N v
  intro z
  obtain ⟨y,h⟩ := v z
  exact ⟨y,assemble_count h⟩

end
end BitYSeedBuild
set_option linter.hashCommand false in
#print axioms BitYSeedBuild.continuation
