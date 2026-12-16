module

public import LateOpenedAuxiliaryQuota
import all LateAuxiliaryPhysicalSupply

@[expose] public section

/-! Astra 6.2. On the original auxiliary field pool, either a verified
setup divisor returns, or the opened tuple covers all pivot requests. -/
noncomputable section
namespace LateAuxiliaryCoveringSetup
open Filter Finset Real IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule
open LateAuxiliaryPoolSupply (succeeds targets)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (AuxDraw)
open LateUniformOpenedProbes (auxiliaryDraws trip)
open OriginalAuxiliaryPool (FieldDraw pool pool_mono)
open OriginalPhysicalSetupPool (auxRun physical)
open PrivateVirtualUniform (indicator)
open MainPrivateGenusLimit (Rough)
open private add from LateAuxiliaryPhysicalSupply
open scoped Classical Topology
set_option autoImplicit false
set_option maxRecDepth 17500
set_option maxHeartbeats 6400000

def usable {j N m : ℕ} [NeZero N] (f : ℕ→ℕ→FieldIncidences.Form (m+2)) (jp : 0<N.size)
    (xs : List FieldDraw) : Prop :=
  match auxRun (physical (N:=N) f) xs with
  | .failed => False
  | .factor _ _ => True
  | .row _ => ∀p∈targets j N,∃x∈xs,succeeds (j:=j) f jp p x

theorem fixed {j N m s : ℕ} [NeZero N] (T : Seed N m (fieldHeight j N))
    (jp : 0<N.size) (env : 0<envSize (fieldHeight j N)) (v : Fin s→AuxDraw j N m jp env)
    (Fs : List (FieldIncidences.Form (m+2)))
    (ret : auxRun (physical (N:=N) T.base.form) (auxiliaryDraws v)=.row Fs)
    (ok : usable (j:=j) T.base.form jp (auxiliaryDraws v)) :
    ∀p∈targets j N,∃i : Fin s,succeeds (j:=j) T.base.form jp p (trip (v i).val) := by
  unfold usable at ok
  rw [ret] at ok
  intro p hp
  obtain ⟨x,hx,yes⟩:=ok p hp
  obtain ⟨i,eq⟩:=List.mem_ofFn.mp hx
  refine ⟨i,?_⟩
  simpa only [←eq] using yes

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀m : ℕ,m+2=fieldDegree j N → 0<N → Odd N → Rough N →
    ∀(T : Seed N m (fieldHeight j N)) (large : 64≤N.size) (_env : 0<envSize (fieldHeight j N)),
    let jp : 0<N.size := (by decide : 0<64).trans_le large
    pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (m+2) N.size
      (fun xs=>indicator (¬usable (j:=j) T.base.form jp xs))≤exp (-H N/2)+exp (-H N) := by
  filter_upwards [LateAuxiliaryPoolSetupLoss.original rh late,LateAuxiliaryPoolSupply.cover rh grh late,
    LateAuxiliaryPoolBudget.both] with N setup cover budget
  intro nz m deg pos odd rough T large env jp
  let a:=fun xs=>indicator ((auxRun (physical (N:=N) T.base.form) xs).failedFlag=true)
  let b:=fun xs=>indicator (LateAuxiliaryRoutedPool.Missing (j:=j) T.base.form jp xs)
  let u:=AuxiliaryActualRootLaw.sampler N large
  let M:=fieldHeight j N
  have point (xs : List FieldDraw) : indicator (¬usable (j:=j) T.base.form jp xs)≤a xs+b xs := by
    cases h : auxRun (physical (N:=N) T.base.form) xs with
    | failed =>
      simp only [usable,h,a,MainInternalChildLoop.Outcome.failedFlag,indicator,not_false_eq_true,if_true]
      exact le_add_of_nonneg_right (PrivateVirtualUniform.indicator_nonneg _)
    | factor d yes =>
      simp only [usable,h,a,MainInternalChildLoop.Outcome.failedFlag,Bool.false_eq_true,indicator,not_true_eq_false,if_false,zero_add]
      exact PrivateVirtualUniform.indicator_nonneg _
    | row Fs =>
      have eq : (¬usable (j:=j) T.base.form jp xs)↔LateAuxiliaryRoutedPool.Missing (j:=j) T.base.form jp xs := by
        simp only [usable,h,LateAuxiliaryRoutedPool.Missing]
        push_neg
        rfl
      have zero : a xs=0 := by
        simp only [a,indicator,h,MainInternalChildLoop.Outcome.failedFlag,Bool.false_eq_true,if_false]
      rw [zero,zero_add]
      exact (congrArg indicator (propext eq)).le
  have price := pool_mono u M (m+2) N.size point
  rw [add] at price
  exact price.trans (add_le_add (setup m deg pos odd rough T.binary T.base large env)
    ((cover m deg pos odd rough T.binary T.irreducible T.monic T.degree T.base large env).trans budget.1))

end LateAuxiliaryCoveringSetup
set_option linter.hashCommand false in
#print axioms LateAuxiliaryCoveringSetup.original
