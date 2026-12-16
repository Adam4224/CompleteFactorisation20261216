module

public import BitYFlagPhysical
import all BitPublicPivotCursor

@[expose] public section

/-! Reduction of the auxiliary transaction hypothesis to actual tree
visits. Logical correctness comes from the installed trial. The separate
source debit follows from the per-frame quotation and the child debit. -/
namespace BitYFlagTrial
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitYFlagPublic (Visit)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial trial_bound)
open BitAuxiliaryQuotation (cover quote)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
open BitYPivot (top top_rate levels le_high)
open FifthIncoming (fieldPrimes offsets)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
noncomputable section
variable {k N K own : ℕ} {run g : T} {X : ℕ→Type}

def Visits (run : T) (C : Context) (own : ℕ) :=
  ∀ R ∈ C.S.first :: C.S.tail, ∀ t, RFrame R t →
    ∀ (m : Mode), 0 < m.prime → m.prime ≤ R.parent → ∀ u, RMode m u →
    ∀ (child : Child C.N) g K, ChildCalls True child g K → ∀ bits ρ,
    ∃ f, Within (one run) (.pair (input C t u g bits) ρ) f own ∧
      ∀ xs,∃ y, Call f (.bits xs) y
        (own + billedCandidate (once C R m child xs).2*((C.N.size+1)*K))

theorem forget {child : Child N} (h : ChildCalls True child g K) :
    ChildCalls False child g K := by
  intro q
  obtain ⟨f,i,hf,w⟩ := h q
  refine ⟨f,i,hf,fun s=>?_⟩
  obtain ⟨t,j,ht,x⟩ := w s
  refine ⟨t,j,ht,fun bits=>?_⟩
  obtain ⟨y,l,a,b,_⟩ := x bits
  exact ⟨y,l,a,b,False.elim⟩

theorem child_bound {child : Child N} (h : ChildCalls True child g K) :
    ∀ q s w,(child q s w).1≤K := by
  intro q s w
  obtain ⟨_,_,_,a⟩ := h q
  obtain ⟨_,_,_,b⟩ := a s
  obtain ⟨_,_,_,_,c⟩ := b w
  exact (c trivial).2

theorem complete (htrial : ∀ ρ, Realizes TrialRule trial run ρ)
    (C : Context) (same : C.S=mount k C.N)
    (hq : C.Q∈fieldPrimes C.S.height) (hr : C.r∈offsets C.S.height)
    (h : Visits run C own) :
    Ready True run C (own+top k C.N C.fee) := by
  intro R member t rt m pos le u ru child g K hc bits ρ
  obtain ⟨f,c,w⟩ := h R member t rt m pos le u ru child g K hc bits ρ
  obtain ⟨f',_,c',w',_⟩ := Mounted.ready_correct htrial C R member t rt m pos le u ru
    child g K (forget hc) bits ρ
  obtain rfl := BitYProbeCount.evaluation_unique c.value c'.value
  refine ⟨_,_,c,?_,fun _=>Nat.le_add_right _ _⟩
  intro xs
  obtain ⟨y,b⟩ := w xs
  obtain ⟨y',_,b',r,_⟩ := w' xs
  obtain rfl := BitYFlag.apply_unique b.value b'.value
  refine ⟨_,_,b,r,fun _=>⟨Nat.add_le_add_right (Nat.le_add_right _ _) _,?_⟩⟩
  have paid := trial_bound C.rh C.grh C.fee C.N C.S.height R.width C.S.base R.child K
    m C.Q C.r C.F C.bad child xs (child_bound hc) pos hq hr
  have bound := cover C.fee C.N C.S C.Q C.r hq hr _ R member m pos le
  have lim : quote C.fee C.N C.S R ≤ top k C.N C.fee := by
    rw [same] at member ⊢
    exact le_high _ _ (List.mem_map.mpr ⟨R,member,rfl⟩)
  exact paid.trans (Nat.add_le_add_right ((bound.trans lim).trans (Nat.le_add_left _ _)) _)

end
end BitYFlagTrial
set_option linter.hashCommand false in
#print axioms BitYFlagTrial.complete
