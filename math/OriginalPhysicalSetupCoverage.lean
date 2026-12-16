module

public import OriginalPhysicalSetupSelected
public import OriginalAuxiliaryCoverage
import all OriginalAuxiliaryPool
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. The original setup debit and simultaneous auxiliary
cover use the same field draws, before any pivot request occurs. -/
noncomputable section
namespace OriginalPhysicalSetupCoverage
open Filter Real Finset
open FieldIncidences (Form)
open IntegerInputScales ActualFieldDegree FifthIncoming FifthIncomingPublic FifthWindowCase
open FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open AuxiliaryPrintedScales AuxiliaryPrintedProfile
open OriginalAuxiliaryPool OriginalAuxiliaryCoverage OriginalPhysicalSetupPool
open OriginalPhysicalSetupSelected (Seeds)
open MainInternalChildLoop (Outcome)
open PrivateVirtualUniform (indicator indicator_nonneg)
open scoped Classical Topology
open private one_const one_mono from OriginalAuxiliaryPool
open private oneAdd from OriginalPhysicalSetupPool
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def missing {m : ℕ} (N : ℕ) (aux : ℕ→ℕ→Form (m+2)) (as : List FieldDraw) : Prop :=
  ∃p∈allowed N,∀x∈as,OriginalAuxiliaryCoverage.bad N aux p x

def abort {N n m : ℕ} [NeZero N] (main : ℕ→ℕ→Form (n+2))
    (aux : ℕ→ℕ→Form (m+2)) (a : FieldDraw) (as : List FieldDraw) : Prop :=
  match execute (physical (N:=N) main) (physical (N:=N) aux) a as with
  | .factor _ _ => False
  | .failed => True
  | .row _ => missing N aux as

theorem factorSuccess {N n m : ℕ} [NeZero N] (main : ℕ→ℕ→Form (n+2))
    (aux : ℕ→ℕ→Form (m+2)) (a : FieldDraw) (as : List FieldDraw)
    {j : ℕ} {proper : 1<j ∧ j<N ∧ j∣N}
    (found : execute (physical (N:=N) main) (physical (N:=N) aux) a as=.factor j proper) :
    ¬abort (N:=N) main aux a as := by
  simp [abort,found]

private theorem both {N n m : ℕ} [NeZero N] (main : ℕ→ℕ→Form (n+2))
    (aux : ℕ→ℕ→Form (m+2)) (a : FieldDraw) (as : List FieldDraw) :
    indicator (abort (N:=N) main aux a as)≤
      indicator ((execute (physical (N:=N) main) (physical (N:=N) aux) a as).failedFlag=true)+
        indicator (missing N aux as) := by
  cases h : execute (physical (N:=N) main) (physical (N:=N) aux) a as with
  | failed => simpa only [abort,h,Outcome.failedFlag,indicator,if_true] using
      (le_add_of_nonneg_right (indicator_nonneg (missing N aux as)) : (1:ℝ)≤1+indicator _)
  | row r => simp only [abort,h,Outcome.failedFlag,indicator,Bool.false_eq_true,if_false,zero_add,le_refl]
  | factor d hd =>
    have z : indicator (abort (N:=N) main aux a as)=0 := by simp [abort,h,indicator]
    rw [z]
    exact add_nonneg (indicator_nonneg _) (indicator_nonneg _)

private theorem poolAdd (u : Sampler) (M n : ℕ) (f g : List FieldDraw→ℝ) :
    ∀k,pool u M n k (fun as=>f as+g as)=pool u M n k f+pool u M n k g := by
  intro k
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [pool]
    simp_rw [ih]
    exact oneAdd u M n _ _

private theorem originalUnion {N n m : ℕ} [NeZero N] (main : ℕ→ℕ→Form (n+2))
    (aux : ℕ→ℕ→Form (m+2)) (u v : Sampler) (Mv k : ℕ) (env : 0<envSize (M N)) :
    joined u v (M N) Mv (n+2) (m+2) k (fun a as=>indicator (abort (N:=N) main aux a as))≤
      joined u v (M N) Mv (n+2) (m+2) k
        (fun a as=>indicator ((execute (physical (N:=N) main) (physical (N:=N) aux) a as).failedFlag=true))+
      pool v Mv (m+2) k (fun as=>indicator (missing N aux as)) := by
  unfold joined
  apply (one_mono u (M N) (n+2) (fun a=>pool_mono v Mv (m+2) k (both main aux a))).trans
  simp_rw [poolAdd]
  rw [oneAdd,one_const u (M N) (n+2) env]

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N] [Nontrivial (ZMod N)], Odd N →
    (∀q : ℕ,q.Prime → q≤alphabet mainD 1024 N → ¬q∣N) →
    ∀ n m : ℕ,n+2=mainDegree N → m+2=degree d N →
    ∀(choose : Seeds N n m) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    joined (FifthIncomingPublic.originalSampler N large sp) (AuxiliaryActualRootLaw.sampler N large)
      (M N) (height d N) (n+2) (m+2) N.size
      (fun a as=>indicator (abort (N:=N) choose.mainBase.form choose.auxBase.form a as))≤2*exp (-H N) := by
  filter_upwards [OriginalPhysicalSetupPool.original rh 1 (by norm_num),OriginalAuxiliaryCoverage.original rh grh,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N setup cover range
  intro ne nz odd rough n m dn dm S large sp
  have ready := setup odd n m dn dm S.mainMonic S.mainDegree S.auxMonic S.auxDegree S.mainBase S.auxBase large sp
  have covered := cover m dm rough S.auxBinary S.auxMonic S.auxIrreducible S.auxDegree S.auxBase large
  have h := originalUnion (N:=N) S.mainBase.form S.auxBase.form
    (FifthIncomingPublic.originalSampler N large sp) (AuxiliaryActualRootLaw.sampler N large)
    (height d N) N.size range.2.2.1
  exact h.trans ((add_le_add ready covered).trans_eq (by simp only [one_mul]; ring))

private theorem indexedWitness {α β : Type*} {r : α→β→Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ r xs ys) {a : α} (ha : a∈xs) : ∃b∈ys,r a b := by
  induction h with
  | nil => simp at ha
  | cons h _hr ih =>
    rcases List.mem_cons.mp ha with eq|tail
    · subst a
      exact ⟨_,List.mem_cons_self ..,h⟩
    · obtain ⟨v,inTail,rel⟩ := ih tail
      exact ⟨v,List.mem_cons_of_mem _ inTail,rel⟩

theorem witness {N n m : ℕ} [NeZero N] (main : ℕ→ℕ→Form (n+2))
    (aux : ℕ→ℕ→Form (m+2)) (a : FieldDraw) (as : List FieldDraw)
    (f : Form (n+2)) (fs : List (Form (m+2)))
    (ran : execute (physical (N:=N) main) (physical (N:=N) aux) a as=.row (f,fs))
    (nor : ¬abort (N:=N) main aux a as) :
    ∀p∈allowed N,∃x∈as,∃v∈fs,physical (N:=N) aux x=.row v ∧ ¬OriginalAuxiliaryCoverage.bad N aux p x := by
  have original := (OriginalPhysicalSetupPool.returned _ _ _ _ _ _ ran).2
  have cover : ¬missing N aux as := by simpa only [abort,ran] using nor
  intro p hp
  have has : ∃x∈as,¬OriginalAuxiliaryCoverage.bad N aux p x := by
    by_contra! bad
    exact cover ⟨p,hp,bad⟩
  obtain ⟨x,inA,good⟩ := has
  obtain ⟨v,inF,run⟩ := indexedWitness original inA
  exact ⟨x,inA,v,inF,run,good⟩

end OriginalPhysicalSetupCoverage
#print axioms OriginalPhysicalSetupCoverage.actual
#print axioms OriginalPhysicalSetupCoverage.factorSuccess
#print axioms OriginalPhysicalSetupCoverage.witness
