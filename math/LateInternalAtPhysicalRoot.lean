module

public import LateInternalRecursiveMachine
public import LateRecursiveTerminal

@[expose] public section

/-! Astra 6.2. The native recursion starts from the actual retained
field draw and marked residue. The fuel is the printed binary length. -/
noncomputable section
namespace LateInternalAtPhysicalRoot

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry
open FifthIncomingPublic MainParentChildIncidences FifthPrintedStoppedSource MainInternalChildLoop
open MainPrivateGenusLimit (Rough)
open MainInternalDepthFirst (budgetScale)
open MainInternalRecursiveExecution (Recognizers)
open NativeLateMainJointLaw (law accepted)
open LateInternalRecursiveMachine (Key FamilyTape GateBounds)
open FiniteExpectation OriginalFieldLaw
open LateInternalRecursiveMachine (keyAt)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 7600000
set_option maxRecDepth 22000
universe u

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Rough N → ∀n,n+2=mainDegree N →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N))
      (z : NativeLateMainJointLaw.Tape),z∈(law k N (M N) (n+2) large env).support →
    accepted (N:=N) A.form z →
    ∀j (key : Key k N),key.1.val≤2^levelBits k N (j+1) →
    marked z.1.1 z.1.2 (A.form z.1.1 z.1.2) key.2 z.2 →
    ¬LateRecursiveTree.tree large A.form N.size.size j key.1 z.1.1 z.1.2 key.2 z.2 →
    let F := tapeForm z.1.1 z.1.2 (A.form z.1.1 z.1.2) z.2
    ∀ {H GR GA : Type u} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
      (R : Recognizers N n z.1.1 z.1.2 F H GR GA) (fieldBad : ℤ) (h : H),GateBounds (k:=k) R →
    let T := FamilyTape k N z.1.1 z.1.2 GR GA N.size.size j
    budgetScale N*((univ : Finset T).filter (fun bits=>
      (LateInternalRecursiveMachine.run R fieldBad N.size.size j key bits h).2.failedFlag=true)).card≤
      Fintype.card T := by
  filter_upwards [LateInternalRecursiveMachine.original late rh grh] with N price
  intro nz rough n dn B₂ irr mon bd A large env z hz ac j key cap mark good F H GR GA fg ng fa na R fieldBad h gate
  have address : z.1∈(PhysicalUnmarkedLaw.rational (M N) env).support := (mem_sigma.mp hz).1
  have ⟨hQ,hr⟩ := mem_product.mp address
  have ⟨len,bound⟩ := LateInternalNormArguments.actualSupport large env z hz
  have unit : IsUnit (z.1.1:ZMod N) := (PhysicalFieldSetup.returned z.1.1 z.1.2
    (A.form z.1.1 z.1.2) z.2 F ac).qUnit
  exact price n dn rough irr mon bd A large z.1.1 hQ z.1.2 hr unit z.2 len bound
    R fieldBad gate N.size.size j key h cap mark good

/-- The remaining depth with the fixed fuel lies at the actual
terminal cutoff. Hence no unresolved above-base label is compatible
with that remaining cap. -/
theorem reachesTerminal {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ j,levelBits k N (j+N.size.size+1)=lower k N ∧
      ∀key : Key k N,¬key.1.val≤2^levelBits k N (j+N.size.size+1) := by
  filter_upwards [LateRecursiveTerminal.terminal late] with N term
  intro j
  have eq := term.2 (j+N.size.size+1) (by omega)
  refine ⟨eq,?_⟩
  intro key
  rw [eq]
  exact not_le_of_gt (incomingData key.1).2.1

/-- Casting a physically drawn above-base key into the bounded root pool
preserves the actual call, including the addressed residue and bit tape. -/
theorem launchEq {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (fuel j : ℕ) (p : Incoming k N) (s : ZMod p.val)
    (bits : FamilyTape k N Q r GR GA fuel j) (h : H) :
    LateInternalRecursiveMachine.launch R fieldBad fuel j p.val s bits h =
      LateInternalRecursiveMachine.run R fieldBad fuel j ⟨p,s⟩ bits h := by
  have gp : LateInternalRecursiveMachine.legal k N p.val := incomingData p
  have eq : keyAt gp s=(⟨p,s⟩ : Key k N) := by
    cases p
    rfl
  rw [LateInternalRecursiveMachine.launch,if_neg (not_le_of_gt gp.2.1),dif_pos gp,eq]

/-- The source with an established clean mark calls the ordinary
untyped entry function. Early factors count as successful stops. -/
theorem launchMarked {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,Rough N → ∀n,n+2=mainDegree N →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) →
    ∀(xs : List (Option ℤ)),xs.length=n+2 → LateInternalNormArguments.Supported k N xs →
    ∀j (p : Incoming k N) (s : ZMod p.val),p.val≤2^levelBits k N (j+1) →
    marked Q r (A.form Q r) s xs → ¬LateRecursiveTree.tree large A.form N.size.size j p Q r s xs →
    let F := tapeForm Q r (A.form Q r) xs
    ∀ {H GR GA : Type u} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
      (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (h : H),GateBounds (k:=k) R →
    let T := FamilyTape k N Q r GR GA N.size.size j
    budgetScale N*((univ : Finset T).filter (fun bits=>
      (LateInternalRecursiveMachine.launch R fieldBad N.size.size j p.val s bits h).2.failedFlag=true)).card≤
      Fintype.card T := by
  filter_upwards [LateInternalRecursiveMachine.original late rh grh] with N price
  intro rough n dn B₂ irr mon bd A large Q hQ r hr unit xs len support j p s cap mark good F H GR GA fg ng fa na R fieldBad h gate
  have runPrice := price n dn rough irr mon bd A large Q hQ r hr unit xs len support R fieldBad gate
    N.size.size j ⟨p,s⟩ h cap mark good
  have gp : LateInternalRecursiveMachine.legal k N p.val := incomingData p
  have eq : keyAt gp s=(⟨p,s⟩ : Key k N) := by
    cases p
    rfl
  simp only [LateInternalRecursiveMachine.launch,if_neg (not_le_of_gt gp.2.1),dif_pos gp,eq]
  exact runPrice
end LateInternalAtPhysicalRoot
