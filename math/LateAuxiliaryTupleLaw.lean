module

public import LateAuxiliaryCoveringSetup
public import LateAuxiliaryPoolSupport
import all OriginalFiniteCoefficientLaw

@[expose] public section

/-! Astra 6.2. Normalize the actual independent auxiliary-field tuple on
its supported finite types. The original pool's list is exactly the
ordered list of these occurrences. -/
noncomputable section
namespace LateAuxiliaryTupleLaw
open Filter Real Finset FiniteExpectation OriginalFieldLaw IntegerInputScales
open LateAuxiliarySchedule FifthIncoming FifthIncomingPublic
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (AuxDraw)
open LateUniformOpenedProbes (auxiliaryDraws trip)
open OriginalAuxiliaryPool (FieldDraw one pool)
open MainPrivateGenusLimit (Rough)
open PrivateVirtualUniform (indicator)
open private pushMean from OriginalFiniteCoefficientLaw
open OriginalFiniteCoefficientLaw (push)
open scoped Classical Topology
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 7400000
set_option synthInstance.maxSize 4700

section Products
variable {X : Type*} (P : Law X)

def supported : Law ↥P.support where
  support := univ
  weight x := P.weight x.val
  positive x _ := P.positive x.val x.property
  total := by
    rw [show (univ : Finset ↥P.support)=P.support.attach from Finset.univ_eq_attach _]
    exact (Finset.sum_attach P.support P.weight).trans P.total

theorem supportedMean (F : X→ℝ) : (supported P).mean (fun x=>F x.val)=P.mean F := by
  unfold Law.mean supported
  dsimp only
  rw [show (univ : Finset ↥P.support)=P.support.attach from Finset.univ_eq_attach _]
  exact Finset.sum_attach P.support (fun x=>P.weight x*F x)

def empty : Law (Fin 0→↥P.support) where
  support := univ
  weight _ := 1
  positive _ _ := zero_le_one
  total := by simp

def draw : (s : ℕ)→Law (Fin s→↥P.support)
  | 0 => empty P
  | s+1 => push (joint (supported P) (fun _=>draw s)) (fun t=>Fin.cons t.1 t.2)

private theorem full (s : ℕ) : (draw P s).support=univ := by
  induction s with
  | zero=>rfl
  | succ s ih=>
    apply eq_univ_of_forall
    intro v
    rw [draw]
    unfold push
    letI : DecidableEq (Fin (s+1)→↥P.support) := Classical.decEq _
    apply mem_image.mpr
    refine ⟨⟨v 0,fun i=>v i.succ⟩,?_,?_⟩
    · apply mem_sigma.mpr
      simp only [supported,ih,mem_univ,and_self]
    · funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ]

private theorem mean_zero (F : (Fin 0→↥P.support)→ℝ) : (draw P 0).mean F=F (fun i=>Fin.elim0 i) := by
  rw [draw,Law.mean,empty]
  simp only [one_mul]
  have seq : (univ : Finset (Fin 0→↥P.support))={fun i=>Fin.elim0 i} := by
    ext f
    simp only [mem_univ,mem_singleton,true_iff]
    exact Subsingleton.elim _ _
  rw [seq,sum_singleton]

private theorem mean_succ (s : ℕ) (F : (Fin (s+1)→↥P.support)→ℝ) :
    (draw P (s+1)).mean F=(supported P).mean (fun a=>(draw P s).mean (fun t=>F (Fin.cons a t))) := by
  rw [draw,pushMean,jointMean]
  rfl
end Products

variable {j N m : ℕ} (jp : 0<N.size) (env : 0<envSize (fieldHeight j N))
abbrev single := joint (PhysicalUnmarkedLaw.rational (fieldHeight j N) env)
  (fun _=>NativeAuxiliarySamplerLaw.coeff m N jp)

abbrev actual (s : ℕ) : Law (Fin s→AuxDraw j N m jp env) := draw (single (m:=m) jp env) s

theorem full_support (s : ℕ) : (actual (m:=m) jp env s).support=univ := full _ _

theorem mean_eq_pool (large : 64≤N.size) (s : ℕ) (F : List FieldDraw→ℝ) :
    (actual (m:=m) jp env s).mean (fun v=>F (auxiliaryDraws v))=
      pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight j N) (m+2) s F := by
  let S:=single (m:=m) jp env
  let u:=AuxiliaryActualRootLaw.sampler N large
  let M:=fieldHeight j N
  induction s generalizing F with
  | zero => rw [mean_zero,pool];simp only [auxiliaryDraws,List.ofFn_zero]
  | succ s ih =>
    rw [mean_succ,pool]
    have head (a : AuxDraw j N m jp env) :
        ((draw S s).mean fun t=>F (auxiliaryDraws (Fin.cons a t)))=
          pool u M (m+2) s (fun xs=>F (trip a.val::xs)) := by
      have eq (t : Fin s→AuxDraw j N m jp env) : auxiliaryDraws (Fin.cons a t)=trip a.val::auxiliaryDraws t := by
        simp only [auxiliaryDraws,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
      simp_rw [eq]
      exact ih (fun xs=>F (trip a.val::xs))
    have eq : (supported S).mean (fun a=>(draw S s).mean (fun t=>F (auxiliaryDraws (Fin.cons a t))))=
        (supported S).mean (fun a=>pool u M (m+2) s (fun xs=>F (trip a.val::xs))) :=
      (supported S).congr (fun a _=>head a)
    change (supported S).mean (fun a=>(draw S s).mean (fun t=>F (auxiliaryDraws (Fin.cons a t))))=_
    rw [eq]
    refine (supportedMean S (fun a=>pool u M (m+2) s (fun xs=>F (trip a::xs)))).trans ?_
    exact LateAuxiliaryPoolSupport.mean (j:=j) (n:=m) large env (fun a=>pool u M (m+2) s (fun xs=>F (a::xs)))

theorem covering (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀m : ℕ,m+2=fieldDegree j N → 0<N → Odd N → Rough N →
    ∀(T : Seed N m (fieldHeight j N)) (_large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (fieldHeight j N)),
    (actual (m:=m) jp env N.size).mean (fun v=>
      indicator (¬LateAuxiliaryCoveringSetup.usable (j:=j) T.base.form jp (auxiliaryDraws v)))≤
      exp (-H N/2)+exp (-H N) := by
  filter_upwards [LateAuxiliaryCoveringSetup.original rh grh late] with N original
  intro nz m deg pos odd rough T large jp env
  rw [mean_eq_pool jp env large N.size (fun xs=>indicator (¬LateAuxiliaryCoveringSetup.usable (j:=j) T.base.form jp xs))]
  exact original m deg pos odd rough T large env

/-- Every usable typed tuple enters the same initialized list, or yields
an earlier proper factor from the actual setup. -/
theorem setup_cases {j N m s : ℕ} [NeZero N] (T : Seed N m (fieldHeight j N))
    (jp : 0<N.size) (env : 0<envSize (fieldHeight j N)) (v : Fin s→AuxDraw j N m jp env)
    (usable : LateAuxiliaryCoveringSetup.usable (j:=j) T.base.form jp (auxiliaryDraws v)) :
    let step:=OriginalPhysicalSetupPool.physical (N:=N) T.base.form
    let draw:=OriginalPhysicalSetupPool.auxRun step (auxiliaryDraws v)
    (∃(d : ℕ) (proper : 1<d ∧ d<N ∧ d∣N),draw=.factor d proper) ∨
      (∃Fs,draw=.row Fs ∧ ∀p∈LateAuxiliaryPoolSupply.targets j N,
        ∃i : Fin s,LateAuxiliaryPoolSupply.succeeds (j:=j) T.base.form jp p (trip (v i).val)) := by
  dsimp only
  cases h : OriginalPhysicalSetupPool.auxRun (OriginalPhysicalSetupPool.physical (N:=N) T.base.form) (auxiliaryDraws v) with
  | failed => simp only [LateAuxiliaryCoveringSetup.usable,h] at usable
  | factor d proper => exact Or.inl ⟨d,proper,rfl⟩
  | row Fs => exact Or.inr ⟨Fs,rfl,LateAuxiliaryCoveringSetup.fixed T jp env v Fs h usable⟩

end LateAuxiliaryTupleLaw
set_option linter.hashCommand false in
#print axioms LateAuxiliaryTupleLaw.mean_eq_pool
set_option linter.hashCommand false in
#print axioms LateAuxiliaryTupleLaw.covering
