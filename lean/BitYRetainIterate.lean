module

public import BitYRetainBlock

@[expose] public section

/-! Pay for the binary-fuel run by bounded iteration over stored bases.
The maximum width is an analysis parameter only. The program never
computes that maximum. -/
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

open BitYFeasible (Index inputs base state)

def fuel (q : Form) := (first q (center q identity)).toNat.size
def atStep (q : Form) (n : ℕ) := run q n (center q identity)
def peak (q : Form) :=
  (Finset.range (fuel q + 1)).sup (fun i => measure (atStep q i))

theorem step_bound (q : Form) {i : ℕ} (hi : i ≤ fuel q) :
    measure (atStep q i) ≤ peak q :=
  Finset.le_sup (f:=fun i => measure (atStep q i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem FormPlan.run (h : FormPlan e w q) (limit : Small w (fun s => peak (q s))) :
    BasisPlan e w (fun s => atStep (q s) (fuel (q s))) := by
  let n := fun s => fuel (q s)
  let m := fun s i => mat (atStep (q s) i)
  let f := fun u : Index n => u.1
  have init := h.centered BasisPlan.unit
  have count := BitYRatio.positive (h.left init)
  refine ⟨limit.mono (fun s => step_bound _ le_rfl),
    Fast.iterate (x:=m) count.size count.width init.fast ?_⟩
  have old := base e w n m
  have r := h.bind f old
  have prev : BasisPlan (inputs e n m) (fun u => w u.1)
      (fun u => atStep (q u.1) u.2.val) :=
    ⟨(limit.pull f).mono (fun u => step_bound _ u.2.isLt.le),state _ _ _ _⟩
  have next := r.triple prev
  simpa only [m,f,atStep,run_next] using next.fast

theorem FormPlan.finish (h : FormPlan e w q) (limit : Small w (fun s => peak (q s))) :
    BasisPlan e w (fun s => reduce (q s)) :=
  h.tie (h.order (h.run limit))

open KalaiClassLaw (Reduced)
open BitYRetainGauss (form width run_budget)

theorem peak_le {N : ℕ} (I J : Reduced N) :
    peak (form I J) ≤ 4 * width N := by
  apply Finset.sup_le
  intro i _
  have a := (run_budget I J).2.1 i
  unfold measure atStep
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a.x a.y) a.u) a.v).trans (by omega)

end BitYGauss
#print axioms BitYGauss.FormPlan.finish
#print axioms BitYGauss.peak_le
