module

public import LateAuxiliaryExecutionCounts
public import LateAuxiliaryExecutionArithmetic

@[expose] public section

/-! Astra 6.2. The literal stopped-counter prices at a good late auxiliary
request, on its actual raw, rational, ordinary and clean sets. -/
noncomputable section
namespace LateAuxiliaryReachedCell
open Filter Real Finset FifthIncoming FifthIncomingPublic LateAuxiliarySchedule

open LateAuxiliaryExecutionCounts
open LateAuxiliaryExecutedTree (searchDomain)
open LateAuxiliaryRawQuota (inverse)
open LateAuxiliaryExecutedFrame (FrameTape)
open AuxiliaryExecutedFrame (Mode)
open AuxiliaryExecutedFrameGate (Numeric)
open FieldIncidences (Point)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open MainInternalDepthFirst (budgetScale)
open MainParentChildIncidences (tapeForm)
open FifthChildRationalPopulation (rawBox rankSpace)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 22000

structure Price (j N : ℕ) (D P Z K : Finset Point) : Prop where
  rationalRaw : P⊆D
  ordinaryRational : Z⊆P
  cleanOrdinary : K⊆Z
  invocation : P.card≤4*inverse j N*K.card
  candidate : Z.card≤16*K.card
  raw : rankSpace D.card≤256*inverse j N*K.card

abbrev Rated (j N Q r : ℕ) {n : ℕ} (R : Row) (m : Mode)
    (F : FieldIncidences.Form n) (K : Finset Point) :=
  Price j N (searchDomain j N Q r R m)
    (m.rationalSet (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r)
    (m.ordinarySet F (childAt j R N) (baseCut j N) (fieldHeight j N) (widthAt j R N) Q r) K

private theorem rankLinear {q M V Q r : ℕ} (qp : 0<q) {s : ZMod q} {v : Point}
    (hv : v∈rawBox q M V Q r s) (prim : v.1.Coprime v.2) :
    (rankSpace (rawBox q M V Q r s).card:ℝ)≤4*((V:ℝ)^2/(q:ℝ))+2 := by
  have b := AuxiliaryRawRank.rankBound qp s hv prim
  have left : (rankSpace (rawBox q M V Q r s).card:ℝ)≤4*(((V^2)/q:ℕ):ℝ)+2 := by exact_mod_cast b
  refine left.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
  exact (Nat.cast_div_le (α:=ℝ) (m:=V^2) (n:=q)).trans_eq (by push_cast; rfl)

theorem physical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (m : Mode),n+2=fieldDegree j N → m.valid (baseCut j N) →
      N.Coprime m.tag → LateAuxiliaryDensity.requests j R N m.parent m.tag →
      (∀p : ℕ,p.Prime → p≤baseCut j N → ¬p∣N) →
      ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) B₂) (jp : 0<N.size),
      ∀Q∈fieldPrimes (fieldHeight j N),∀r∈offsets (fieldHeight j N),¬Q∣N →
      ∀xs : List (Option ℤ), (m.parent=1 ∨ marked Q r (base.form Q r) (phase m) xs) →
      ∀later : State,good j N Q r R m (base.form Q r) xs later jp →
      Rated j N Q r R m (tapeForm Q r (base.form Q r) xs)
        (clean j N Q r R m (base.form Q r) xs later) := by
  filter_upwards [LateAuxiliaryPhysicalQuota.atFibre rh grh late row,LateAuxiliaryLinks.distinctModuli late row]
    with N priced separated
  intro n m deg valid tag req rough B₂ mon irr bd base jp Q hQ r hr alive xs md later isGood
  let f:=base.form Q r
  let M:=fieldHeight j N
  let V:=widthAt j R N
  let y:=baseCut j N
  let Y:=childAt j R N
  let P:=m.rationalSet y M V Q r
  let Z:=m.ordinarySet (tapeForm Q r f xs) Y y M V Q r
  let K:=clean j N Q r R m f xs later
  let D:=searchDomain j N Q r R m
  have qKind : m.parent=1 ∨ m.parent.Prime ∧ y≤m.parent := by
    cases m with
    | source p => exact Or.inl rfl
    | internal q s => exact Or.inr ⟨valid.1,valid.2.le⟩
  have tagPos : 0<m.tag := by
    cases m with
    | source p => exact valid.1.pos
    | internal q s => exact Nat.zero_lt_one
  have qp : 0<m.parent := qKind.elim (fun e=>e ▸ (by decide)) (fun h=>h.1.pos)
  letI : NeZero m.parent := ⟨qp.ne'⟩
  have roots : m.parent=1 ∨ admissible m.parent Q r (phase m) :=
    md.imp_right (fun h=>h.1)
  have mtagQ : m.tag<Q := (separated m.parent m.tag qp tagPos req Q hQ).2
  have raw : P⊆D := by
    cases m with
    | source p =>
      letI : Fact p.Prime := ⟨valid.1⟩
      exact AuxiliaryRawRank.sourceSubset hQ hr mtagQ
    | internal q s =>
      letI : Fact q.Prime := ⟨valid.1⟩
      exact AuxiliaryRawRank.internalSubset s hQ hr
  have zk : Z⊆P := by
    cases m with
    | source p => exact (filter_subset _ _).trans (filter_subset _ _)
    | internal q s =>
      letI : Fact q.Prime := ⟨valid.1⟩
      have ad : admissible q Q r s := roots.resolve_left (valid.1.ne_one)
      change FieldIncidences.candidates (tapeForm Q r f xs) (AuxiliaryActualIncidence.carrier 1 y M V Q r) Y q s.val⊆_
      rw [AuxiliaryActualIncidence.candidatesEq f xs s ad]
      exact filter_subset _ _
  have kz : K⊆Z := cleanSub j N Q r R m f xs later
  obtain ⟨enough,_,upper,keep⟩ := isGood
  have sameP : P=AuxiliaryTaggedPoints.points m.parent m.tag y M V Q r (phase m) := by cases m <;> rfl
  change LateAuxiliaryDensity.reference j R N m.parent m.tag/2≤(P.card:ℝ) at enough
  rw [sameP] at enough
  obtain ⟨μp,pay⟩:=priced n m.parent m.tag deg tagPos tag qKind req rough B₂ mon irr bd base jp Q hQ r hr alive
    (phase m) roots enough
  have kn : K.Nonempty := card_pos.mp (Nat.cast_pos.mp ((div_pos μp (by norm_num)).trans_le keep))
  obtain ⟨v,vm⟩:=kn.mono (kz.trans zk)
  have hv : v∈AuxiliaryTaggedPoints.points m.parent m.tag y M V Q r (phase m) := by cases m <;> exact vm
  have point := AuxiliaryTaggedPoints.physical (phase m) tagPos hQ hr hv
  have prime : v.1.Coprime v.2 := (mem_filter.mp point).2.2.2.2.2.1
  have rank : (rankSpace D.card:ℝ)≤4*((V:ℝ)^2/((m.tag:ℝ)*m.parent))+2 := by
    cases m with
    | source p =>
      simpa only [Mode.tag,Mode.parent,Nat.cast_one,mul_one] using! rankLinear valid.1.pos (raw vm) prime
    | internal q s =>
      simpa only [Mode.tag,Mode.parent,Nat.cast_one,one_mul] using! rankLinear valid.1.pos (raw vm) prime
  obtain ⟨a,b,c⟩:=pay D Z K keep upper rank
  have aP : P.card≤4*inverse j N*K.card := by rw [sameP]; exact a
  exact ⟨raw,zk,kz,aP,b,c⟩

theorem stopped {j N n Q r : ℕ} (R : Row) (m : Mode) (F : FieldIncidences.Form n) (bad : ℤ)
    (K : Finset Point) {C : Type} [Fintype C]
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word)
    (pos : 0<N) (b : 8≤baseCut j N) (valid : m.valid (baseCut j N))
    (hQ : Q∈fieldPrimes (fieldHeight j N)) (hr : r∈offsets (fieldHeight j N))
    (rBudget : Numeric N (baseCut j N)) (aBudget : Numeric N (childAt j R N))
    (argCap : ∀v∈K,AuxiliaryExecutedArguments.rational m.tag Q r v≤N^3 ∧
      AuxiliaryExecutedArguments.algebraic m.parent F v≤N^3)
    (next : LateAuxiliaryExecutedFrame.NextPrice j N R m F bad K descend)
    (price : Rated j N Q r R m F K) :
    let D:=searchDomain j N Q r R m
    budgetScale N*((univ : Finset (FrameTape j N R D C)).filter
      (fun u=>(LateAuxiliaryExecutedFrame.run j N R m Q r D F bad descend u).failedFlag=true)).card≤
        Fintype.card (FrameTape j N R D C) := by
  intro D
  have law := LateAuxiliaryExecutedFrame.gates j N R m F bad Q r K descend pos b valid hQ hr rBudget aBudget
    argCap next (price.cleanOrdinary.trans price.ordinaryRational) price.cleanOrdinary
  simp only [LateAuxiliaryExecutedFrame.run,AuxiliaryExecutedFrame.restoreFlag]
  exact RoutedSourceTransaction.abortCardWithRanks (LateAuxiliaryExecutedFrame.code j N R m Q r D F bad descend)
    law.rankWins price.rationalRaw price.ordinaryRational price.cleanOrdinary
    (inverse j N) (inverse j N) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    price.invocation price.candidate price.raw ()

end LateAuxiliaryReachedCell
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReachedCell.physical
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReachedCell.stopped
