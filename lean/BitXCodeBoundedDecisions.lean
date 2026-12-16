module

public import BitXData

@[expose] public section

/-! Short-circuit bounded decisions over canonical binary indices.
The loop saves the predicate closure once and calls it in ascending order.
Proof arguments use nil and are never examined by the loop. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 11000

def queryCode (proofArg : Bool) (cb argument : T) : T :=
  let tested := T.app cb argument
  if proofArg then .app tested (.literal .nil) else tested

def quantifierBody (universal proofArg : Bool) : T :=
  let i := T.fst .arg
  let fuel := T.snd .arg
  let next := T.app .self (.mk (.app succCode i) (.app predCode fuel))
  .branch fuel (.literal (.bit universal))
    (.branch (queryCode proofArg (.fst .outer) i)
      (if universal then .literal (.bit false) else next)
      (if universal then next else .literal (.bit true)))

def quantifierEntry (universal proofArg : Bool) : T :=
  .app (.lam (quantifierBody universal proofArg)) (.mk (.literal .nil) (.fst .outer))

def boundedDecisionCode (universal proofArg : Bool) (bound callback : T) : T :=
  .app (.app (.lam (.lam (quantifierEntry universal proofArg))) bound) callback

abbrev BoundedPred (n : ℕ) := ∀ i, i < n → Prop

def ChecksBounded {n : ℕ} (P : BoundedPred n) (proofArg : Bool) (f : T) : Prop :=
  ∀ i (h : i < n) {ρ callback argument : T},
    Eval callback ρ f → Eval argument ρ (num i) →
    ∃ b : Bool, Eval (queryCode proofArg callback argument) ρ (.bit b) ∧ (b = true ↔ P i h)

private def remaining {n : ℕ} (P : BoundedPred n) (universal : Bool) (i : ℕ) : Prop :=
  if universal then ∀ j (h : j < n), i ≤ j → P j h
  else ∃ j, ∃ h : j < n, i ≤ j ∧ P j h

private theorem remaining_step {n i : ℕ} (P : BoundedPred n) (h : i < n)
    (universal b : Bool) (tested : b = true ↔ P i h) :
    remaining P universal i ↔ if b = universal then remaining P universal (i+1) else b = true := by
  have fa : (∀ j (h : j < n), i ≤ j → P j h) ↔
      P i h ∧ (∀ j (h : j < n), i+1 ≤ j → P j h) := by
    constructor
    · intro all
      exact ⟨all i h le_rfl,fun j hj ij => all j hj (by omega)⟩
    · rintro ⟨head,rest⟩ j hj ij
      rcases eq_or_lt_of_le ij with rfl|later
      · exact head
      · exact rest j hj later
  have ex : (∃ j, ∃ h : j < n, i ≤ j ∧ P j h) ↔
      P i h ∨ (∃ j, ∃ h : j < n, i+1 ≤ j ∧ P j h) := by
    constructor
    · rintro ⟨j,hj,ij,which⟩
      rcases eq_or_lt_of_le ij with rfl|later
      · exact .inl which
      · exact .inr ⟨j,hj,later,which⟩
    · rintro (one | ⟨j,hj,ij,one⟩)
      · exact ⟨i,h,le_rfl,one⟩
      · exact ⟨j,hj,by omega,one⟩
  cases universal with
  | false =>
    simp only [remaining,Bool.false_eq_true,ite_false]
    rw [ex]
    cases b <;> simp [← tested]
  | true =>
    simp only [remaining,ite_true]
    rw [fa]
    cases b <;> simp [← tested]

private theorem quantifier_eval {n : ℕ} {P : BoundedPred n} {f cap : T}
    (universal proofArg : Bool) (get : cap.left = f) (checks : ChecksBounded P proofArg f)
    (i fuel : ℕ) (room : i+fuel = n) :
    ∃ b : Bool, Eval (quantifierBody universal proofArg)
      (.pair (.pair (num i) (num fuel)) (.pair (quantifierBody universal proofArg) cap)) (.bit b) ∧
      (b = true ↔ remaining P universal i) := by
  induction fuel generalizing i with
  | zero =>
    have done : i = n := by omega
    subst i
    have empty : Eval (.snd .arg)
        (.pair (.pair (num n) (num 0)) (.pair (quantifierBody universal proofArg) cap)) .nil := by
      rw [← num_zero]
      exact Eval.right .arg
    refine ⟨universal,.no empty .literal,?_⟩
    cases universal
    · simp only [remaining,ite_false,Bool.false_eq_true,false_iff]
      rintro ⟨j,hj,nj,_⟩
      omega
    · simp only [remaining,ite_true,true_iff]
      intro j hj nj
      omega
  | succ fuel ih =>
    let ρ := T.pair (.pair (num i) (num (fuel+1))) (.pair (quantifierBody universal proofArg) cap)
    have found : Eval (.fst .outer) ρ f := get ▸ Eval.fst .outer
    have index := Eval.left (Eval.arg (x := .pair (num i) (num (fuel+1)))
      (f := .pair (quantifierBody universal proofArg) cap))
    have hi : i < n := by omega
    obtain ⟨b,test,truth⟩ := checks i hi found index
    obtain ⟨next,nextEval,nextTruth⟩ := ih (i+1) (by omega)
    have fuelEval : Eval (.snd .arg) ρ (num (fuel+1)) := Eval.right .arg
    have dec : Eval (.app predCode (.snd .arg)) ρ (num fuel) := by
      simpa only [Nat.add_sub_cancel] using pred_eval fuelEval
    have call : Eval (.app .self (.mk (.app succCode (.fst .arg)) (.app predCode (.snd .arg)))) ρ (.bit next) :=
      .app .self (.mk (succ_eval index) dec) nextEval
    have spec := remaining_step P hi universal b truth
    cases universal <;> cases b
    · exact ⟨next,Eval.positive fuelEval (by omega) (.no test call),nextTruth.trans (by simpa using spec.symm)⟩
    · exact ⟨true,Eval.positive fuelEval (by omega) (.yes test .literal),by simpa using spec.symm⟩
    · exact ⟨false,Eval.positive fuelEval (by omega) (.no test .literal),by simpa using spec.symm⟩
    · exact ⟨next,Eval.positive fuelEval (by omega) (.yes test call),nextTruth.trans (by simpa using spec.symm)⟩

theorem boundedDecision_eval {ρ bound callback f : T} {n : ℕ} {P : BoundedPred n}
    (universal proofArg : Bool) (size : Eval bound ρ (num n)) (code : Eval callback ρ f)
    (checks : ChecksBounded P proofArg f) :
    ∃ b : Bool, Eval (boundedDecisionCode universal proofArg bound callback) ρ (.bit b) ∧
      (b = true ↔ if universal then (∀ i h, P i h) else ∃ i, ∃ h, P i h) := by
  let entry := quantifierEntry universal proofArg
  let cap := T.pair f (.pair entry (.pair (num n) (.pair (.lam entry) ρ)))
  obtain ⟨b,ev,same⟩ := quantifier_eval (cap := cap) universal proofArg rfl checks 0 n (Nat.zero_add n)
  have pack : Eval (.mk (.literal .nil) (.fst .outer)) cap (.pair (num 0) (num n)) := by
    rw [num_zero]
    exact .mk .literal (Eval.left .outer)
  refine ⟨b,.app (.app .lam size .lam) code (.app .lam pack ev),?_⟩
  cases universal <;> simpa [remaining] using same

private theorem decide_rep {p : Prop} (d : Decidable p) {b : Bool} (h : b = true ↔ p) :
    RD p d (.bit b) := by
  change T.bit b = T.bit (@decide p d)
  apply congrArg T.bit
  cases b with
  | false =>
    have no : ¬ p := fun yes => Bool.noConfusion (h.mpr yes)
    exact (@decide_eq_false p d no).symm
  | true => exact (@decide_eq_true p d (h.mp rfl)).symm

private theorem checks_dependent {n : ℕ} {P : BoundedPred n} {H : ∀ i h, Decidable (P i h)} {f : T}
    (h : Arrow RN (fun i => Arrow (Erased (i < n)) (fun hi => RD (P i hi))) H f) :
    ChecksBounded P true f := by
  intro i hi ρ cb arg ce ae
  obtain ⟨g,applyG,rg⟩ := h i (num i) rfl
  obtain ⟨v,applyV,rv⟩ := rg hi .nil rfl
  change v = .bit (@decide (P i hi) (H i hi)) at rv
  subst v
  exact ⟨_,applyV.run (applyG.run ce ae) .literal,Iff.of_eq decide_eq_true_eq⟩

private theorem checks_fin {n : ℕ} {P : Fin n → Prop} {H : DecidablePred P} {f : T}
    (h : Arrow (RF n) (fun i => RD (P i)) H f) :
    ChecksBounded (fun i hi => P ⟨i,hi⟩) false f := by
  intro i hi ρ cb arg ce ae
  obtain ⟨v,applyV,rv⟩ := h ⟨i,hi⟩ (num i) rfl
  change v = .bit (@decide (P ⟨i,hi⟩) (H ⟨i,hi⟩)) at rv
  subst v
  exact ⟨_,applyV.run ce ae,Iff.of_eq decide_eq_true_eq⟩

theorem nat_ball_lt {n : ℕ} (P : BoundedPred n) {H : ∀ i h, Decidable (P i h)}
    {ρ bound callback : T} (bn : Realizes RN n bound ρ)
    (cb : Realizes (Arrow RN (fun i => Arrow (Erased (i < n)) (fun hi => RD (P i hi)))) H callback ρ) :
    Realizes (RD (∀ i h, P i h)) (@Nat.decidableBallLT n P H)
      (boundedDecisionCode true true bound callback) ρ := by
  obtain ⟨v,ev,rfl⟩ := bn
  obtain ⟨f,ef,hf⟩ := cb
  obtain ⟨b,run,same⟩ := boundedDecision_eval true true ev ef (checks_dependent hf)
  exact ⟨_,run,decide_rep _ same⟩

theorem nat_exists_lt_dependent {n : ℕ} (P : BoundedPred n) {H : ∀ i h, Decidable (P i h)}
    {ρ bound callback : T} (bn : Realizes RN n bound ρ)
    (cb : Realizes (Arrow RN (fun i => Arrow (Erased (i < n)) (fun hi => RD (P i hi)))) H callback ρ) :
    Realizes (RD (∃ i, ∃ h, P i h)) (@Nat.decidableExistsLT' n P H)
      (boundedDecisionCode false true bound callback) ρ := by
  obtain ⟨v,ev,rfl⟩ := bn
  obtain ⟨f,ef,hf⟩ := cb
  obtain ⟨b,run,same⟩ := boundedDecision_eval false true ev ef (checks_dependent hf)
  exact ⟨_,run,decide_rep _ same⟩

theorem nat_exists_lt {n : ℕ} (P : ℕ → Prop) {H : DecidablePred P}
    {ρ bound callback : T} (bn : Realizes RN n bound ρ)
    (cb : Realizes (Arrow RN (fun i => RD (P i))) H callback ρ) :
    Realizes (RD (∃ i, i < n ∧ P i)) (@Nat.decidableExistsLT P H n)
      (boundedDecisionCode false false bound callback) ρ := by
  obtain ⟨v,ev,rfl⟩ := bn
  obtain ⟨f,ef,hf⟩ := cb
  have check : ChecksBounded (n := n) (fun i _ => P i) false f := by
    intro i _ _ _ _ ce ae
    obtain ⟨value,run,hv⟩ := hf i (num i) rfl
    change value = .bit (@decide (P i) (H i)) at hv
    subst value
    exact ⟨_,run.run ce ae,Iff.of_eq decide_eq_true_eq⟩
  obtain ⟨b,run,same⟩ := boundedDecision_eval false false ev ef check
  exact ⟨_,run,decide_rep _ (by simpa only [Bool.false_eq_true,ite_false,exists_prop] using same)⟩

theorem fin_forall {n : ℕ} (P : Fin n → Prop) {H : DecidablePred P}
    {ρ bound callback : T} (bn : Realizes RN n bound ρ)
    (cb : Realizes (Arrow (RF n) (fun i => RD (P i))) H callback ρ) :
    Realizes (RD (∀ i, P i)) (@Nat.decidableForallFin n P H)
      (boundedDecisionCode true false bound callback) ρ := by
  obtain ⟨v,ev,rfl⟩ := bn
  obtain ⟨f,ef,hf⟩ := cb
  obtain ⟨b,run,same⟩ := boundedDecision_eval true false ev ef (checks_fin hf)
  refine ⟨_,run,decide_rep _ (same.trans ?_)⟩
  simp only [ite_true]
  exact ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem fin_exists {n : ℕ} (P : Fin n → Prop) {H : DecidablePred P}
    {ρ bound callback : T} (bn : Realizes RN n bound ρ)
    (cb : Realizes (Arrow (RF n) (fun i => RD (P i))) H callback ρ) :
    Realizes (RD (∃ i, P i)) (@Nat.decidableExistsFin n P H)
      (boundedDecisionCode false false bound callback) ρ := by
  obtain ⟨v,ev,rfl⟩ := bn
  obtain ⟨f,ef,hf⟩ := cb
  obtain ⟨b,run,same⟩ := boundedDecision_eval false false ev ef (checks_fin hf)
  refine ⟨_,run,decide_rep _ (same.trans ?_)⟩
  change (∃ i, ∃ h : i < n, P ⟨i,h⟩) ↔ ∃ i, P i
  exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.nat_ball_lt
