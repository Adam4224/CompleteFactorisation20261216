module

public import LateAuxiliaryReachedCell

@[expose] public section

/-! Astra 6.2. The late auxiliary recursion keeps its accepted field and
marked word, charges children on their fresh coordinates, and carries
unchanged keys exactly until their first active row. -/
noncomputable section
namespace LateAuxiliaryRecursiveSearch
open Filter Finset FifthIncoming FifthIncomingPublic LateAuxiliarySchedule
open LateAuxiliaryExecutedSchedule LateAuxiliaryExecutedTree LateAuxiliaryExecutionCounts
open AuxiliaryExecutedFrame (Mode rawOfRational)
open AuxiliaryExecutedFrameGate (Numeric)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open MainParentChildIncidences (tapeForm)
open FieldIncidences (Point)
open scoped Topology Classical
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 25000

def status {n : ℕ} (j N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (jp : 0<N.size) :
    List Row→State
  | []=>fun _ _ _ _ _=>False
  | R::rs=>fun q Q r s xs=>if q≤childAt j R N then status j N f jp rs q Q r s xs
    else ¬good j N Q r R (.internal q s) (f Q r) xs (status j N f jp rs) jp

private theorem internalRows (j fuel : ℕ) (P : ℝ) (R : Row)
    (hr : R∈innerRows j fuel P) : R.source=false := by
  induction fuel generalizing P with
  | zero => exact (List.not_mem_nil hr).elim
  | succ e ih =>
    rw [innerRows] at hr
    split at hr
    · exact (List.not_mem_nil hr).elim
    · rcases List.mem_cons.mp hr with eq|tail
      · exact eq ▸ rfl
      · exact ih _ tail

theorem restRows (j : ℕ) : ∀R∈rest j,R∈table j ∧ R.source=false := by
  intro R hm
  exact ⟨List.mem_cons_of_mem _ hm,internalRows j _ _ R hm⟩

private theorem childrenBelow {j N : ℕ} (r : Row) (rs : List Row) (linked : ClosedLinks j r rs)
    (drop : ∀R∈rs,childAt j R N≤parentAt j R N) :
    ∀R∈rs,childAt j R N≤childAt j r N := by
  induction rs generalizing r with
  | nil => intro R h; exact (List.not_mem_nil h).elim
  | cons nxt tail ih =>
    intro R mem
    have first := drop nxt (List.mem_cons_self)
    have eq : childAt j r N=parentAt j nxt N := capMatch N linked
    rw [←eq] at first
    rcases List.mem_cons.mp mem with he|ht
    · exact he ▸ first
    · exact (ih nxt linked.2.2.2 (fun R' h=>drop R' (List.mem_cons_of_mem _ h)) R ht).trans first

theorem allChildCaps {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀R∈table j,childAt j R N≤childAt j (first j) N := by
  filter_upwards [LateAuxiliaryExecutedSchedule.widths late] with N boxes
  intro R hr
  rcases List.mem_cons.mp hr with he|tail
  · exact he ▸ le_rfl
  · exact childrenBelow (first j) (rest j) (links late)
      (fun r h=>(boxes r (restRows j r h).1).2.2.2.2.le) R tail

structure FieldContext (j N n Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (jp : 0<N.size) : Prop where
  pos : 0<N
  eight : 8≤baseCut j N
  degree : n+2=fieldDegree j N
  degreeHeight : 2^(fieldDegree j N)≤fieldHeight j N
  fieldPrime : Q∈fieldPrimes (fieldHeight j N)
  offset : r∈offsets (fieldHeight j N)
  anchor : FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)
  len : xs.length=n+2
  complete : none∉xs
  decoded : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  coefficient : ∀i,(tapeForm Q r (f Q r) xs i).natAbs≤N
  rough : ∀q : ℕ,q.Prime → q≤AuxiliaryPrintedScales.alphabet mainD 1024 N → ¬q∣N
  numericRational : Numeric N (baseCut j N)
  numericAlgebraic : ∀R∈table j,Numeric N (childAt j R N)
  width : ∀R∈table j,childAt j R N≤widthAt j R N/2 ∧ widthAt j R N≤3*fieldHeight j N/4 ∧
    childAt j R N≤AuxiliaryPrintedScales.alphabet mainD 1024 N
  belowFirst : ∀R∈table j,childAt j R N≤childAt j (first j) N
  cell : ∀R∈table j,∀(m : Mode),m.valid (baseCut j N) →
    LateAuxiliaryDensity.requests j R N m.parent m.tag →
    (m.parent=1 ∨ marked Q r (f Q r) (phase m) xs) →
    ∀b : State,good j N Q r R m (f Q r) xs b jp →
    LateAuxiliaryReachedCell.Rated j N Q r R m (tapeForm Q r (f Q r) xs)
      (clean j N Q r R m (f Q r) xs b)

def FailureBound {j N n Q r : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (rs : List Row) (k : Key j N) : Prop :=
  budgetScale N*((univ : Finset (FamilyTape j N Q r rs)).filter (fun bits=>
    (runInternal j N Q r (tapeForm Q r (f Q r) xs) bad rs k bits).failedFlag=true)).card≤
      Fintype.card (FamilyTape j N Q r rs)

private theorem capArgs {j N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {xs : List (Option ℤ)} {jp : 0<N.size} (ctx : FieldContext j N n Q r f xs jp)
    {R : Row} (hr : R∈table j) (m : Mode) (S : Finset Point)
    (paid : LateAuxiliaryReachedCell.Rated j N Q r R m (tapeForm Q r (f Q r) xs) S) :
    ∀v∈S,AuxiliaryExecutedArguments.rational m.tag Q r v≤N^3 ∧
      AuxiliaryExecutedArguments.algebraic m.parent (tapeForm Q r (f Q r) xs) v≤N^3 := by
  have w : widthAt j R N≤fieldHeight j N := by have h := (ctx.width R hr).2.1;omega
  intro v hv
  exact LateAuxiliaryExecutionArithmetic.arguments R m _ Q r v ctx.pos ctx.degree w ctx.offset ctx.coefficient
    ctx.degreeHeight (paid.rationalRaw (paid.ordinaryRational (paid.cleanOrdinary hv)))

private theorem next {j N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {xs : List (Option ℤ)} {jp : 0<N.size} (ctx : FieldContext j N n Q r f xs jp)
    (R : Row) (row : R∈table j) (m : Mode) (bad : ℤ) (rs : List Row) (link : ClosedLinks j R rs)
    (valid : m.valid (baseCut j N))
    (letgo : ∀k : Key j N,k.1.val≤headCap j N rs → marked Q r (f Q r) k.2 xs →
      ¬status j N f jp rs k.1.val Q r k.2 xs → FailureBound (Q:=Q) (r:=r) f xs bad rs k)
    (price : LateAuxiliaryReachedCell.Rated j N Q r R m (tapeForm Q r (f Q r) xs)
      (clean j N Q r R m (f Q r) xs (status j N f jp rs))) :
    LateAuxiliaryExecutedFrame.NextPrice j N R m (tapeForm Q r (f Q r) xs) bad
      (clean j N Q r R m (f Q r) xs (status j N f jp rs))
      (descend j N Q r (tapeForm Q r (f Q r) xs) bad rs) := by
  intro v hv fs paid q entry
  have pv := price.ordinaryRational (price.cleanOrdinary hv)
  have bv := (rawOfRational m valid ctx.fieldPrime ctx.offset pv).1
  have raw := price.rationalRaw pv
  have bL : widthAt j R N/2<v.2 := by
    cases m <;> exact (mem_Ioc.mp (mem_product.mp (mem_filter.mp raw).1).2).1
  have ws := ctx.width R row
  have qQ : childAt j R N<Q :=
    (show childAt j R N≤3*fieldHeight j N/4 by omega).trans_lt (fieldPrimeData ctx.fieldPrime).2.1
  obtain ⟨child,md,pass⟩:=witnessed R m (f Q r) xs (status j N f jp rs) bad v fs q entry
    ctx.len ctx.complete ctx.decoded ctx.anchor (fieldPrimeData ctx.fieldPrime).1 qQ
    (fun p pp h=>ctx.rough p pp (h.trans ws.2.2)) bv (ws.1.trans_lt bL) hv paid
  let kid : Child j R N:=⟨q,child⟩
  have claim := childData kid
  have front : q ∈ children j (first j) N := child_of_le claim.1 claim.2.1 (claim.2.2.trans (ctx.belowFirst R row))
  let k : Key j N:=⟨⟨q,front⟩,FifthSourceIncidence.pointSlope q v⟩
  have inside : k.1.val≤headCap j N rs := (capMatch N link) ▸ claim.2.2
  have bound := letgo k inside md pass
  unfold FailureBound at bound
  simpa only [descend,dif_pos front] using! bound

def Chain (j : ℕ) : List Row→Prop
  | []=>True
  | R::rs=>ClosedLinks j R rs ∧ Chain j rs

private theorem tailChain {j : ℕ} (r : Row) (rs : List Row) (link : ClosedLinks j r rs) :
    Chain j rs := by
  induction rs generalizing r with
  | nil => trivial
  | cons R tail ih => exact ⟨link.2.2.2,ih R link.2.2.2⟩

theorem internal {j N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {xs : List (Option ℤ)} {jp : 0<N.size} (ctx : FieldContext j N n Q r f xs jp) (bad : ℤ) :
    ∀rs : List Row,(∀R∈rs,R∈table j ∧ R.source=false) →
      Chain j rs →
      ∀k : Key j N,k.1.val≤headCap j N rs → marked Q r (f Q r) k.2 xs →
      ¬status j N f jp rs k.1.val Q r k.2 xs → FailureBound (Q:=Q) (r:=r) f xs bad rs k := by
  intro rs
  induction rs with
  | nil =>
    intro _ _ k inside _ _
    exact (not_le_of_gt (childData k.1).2.1 inside).elim
  | cons R rs ih =>
    intro rows links k inside markedAt passHere
    obtain ⟨row,noSource⟩:=rows R (List.mem_cons_self)
    have link : ClosedLinks j R rs := links.1
    have tailRows := fun r hr=>rows r (List.mem_cons_of_mem _ hr)
    have tailLinks : Chain j rs := links.2
    let F := tapeForm Q r (f Q r) xs
    let q := k.1.val
    let s := k.2
    have D := childData k.1
    change q≤parentAt j R N at inside
    by_cases carry : k.1.val≤childAt j R N
    · have tail : ¬status j N f jp rs q Q r s xs := by simpa only [status,if_pos carry] using! passHere
      have t := ih tailRows tailLinks k ((capMatch N link) ▸ carry) markedAt tail
      let P:=fun a : FamilyTape j N Q r rs=>(runInternal j N Q r F bad rs k a).failedFlag=true
      let A:=fun z : Key j N=>LateAuxiliaryExecutedFrame.FrameTape j N R (searchDomain j N Q r R (pointMode z))
        (FamilyTape j N Q r rs)
      letI : DecidableEq (Key j N) := Classical.decEq _
      have pad := MainInternalFreshTape.fstPrice (B:=(z : Key j N)→A z) (budgetScale N) P t
      unfold FailureBound
      simp only [LateAuxiliaryExecutedTree.pass (tapeForm Q r (f Q r) xs) bad R rs k _ inside carry]
      exact pad
    · let m := pointMode k
      have valid : m.valid (baseCut j N) := ⟨D.1,D.2.1⟩
      have request : LateAuxiliaryDensity.requests j R N m.parent m.tag := by
        simp only [LateAuxiliaryDensity.requests,noSource,Bool.false_eq_true,if_false,m,pointMode,Mode.tag,Mode.parent,
          true_and]
        exact inside
      have gc : good j N Q r R m (f Q r) xs (status j N f jp rs) jp := by
        exact not_not.mp (by simpa only [status,if_neg carry] using! passHere)
      let S := clean j N Q r R m (f Q r) xs (status j N f jp rs)
      have price := ctx.cell R row m valid request (Or.inr markedAt) _ gc
      have child := next ctx R row m bad rs link valid (ih tailRows tailLinks) price
      have stop := LateAuxiliaryReachedCell.stopped R m F bad S (descend j N Q r F bad rs)
        ctx.pos ctx.eight valid ctx.fieldPrime ctx.offset ctx.numericRational (ctx.numericAlgebraic R row)
        (capArgs ctx row m S price) child price
      let A:=fun z : Key j N=>LateAuxiliaryExecutedFrame.FrameTape j N R (searchDomain j N Q r R (pointMode z))
        (FamilyTape j N Q r rs)
      let P:=fun a : A k=>(LateAuxiliaryExecutedFrame.run (C:=FamilyTape j N Q r rs) j N R m Q r
        (searchDomain j N Q r R m) F bad (descend j N Q r F bad rs) a).failedFlag=true
      letI : DecidableEq (Key j N) := Classical.decEq _
      have coord := MainInternalFreshTape.coordinatePrice (A:=A) k (budgetScale N) P stop
      have pad := MainInternalFreshTape.sndPrice (A:=FamilyTape j N Q r rs) (budgetScale N)
        (fun bits : (z : Key j N)→A z=>P (bits k)) coord
      unfold FailureBound
      simp only [LateAuxiliaryExecutedTree.active (tapeForm Q r (f Q r) xs) bad R rs k _ inside (lt_of_not_ge carry)]
      exact pad

theorem source {j N n Q r p : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {xs : List (Option ℤ)} {jp : 0<N.size} (ctx : FieldContext j N n Q r f xs jp)
    (late : 12≤j) (prime : p.Prime) (lo : baseCut j N<p) (hi : p≤parentAt j (first j) N)
    (bad : ℤ) (ok : good j N Q r (first j) (.source p) (f Q r) xs (status j N f jp (rest j)) jp) :
    budgetScale N*((univ : Finset (SourceTape j N Q r p)).filter (fun bits=>
      (LateAuxiliaryExecutedTree.source j N Q r p (tapeForm Q r (f Q r) xs) bad bits).failedFlag=true)).card≤
        Fintype.card (SourceTape j N Q r p) := by
  let R:=first j
  let m:=Mode.source p
  let f₀:=tapeForm Q r (f Q r) xs
  let B:=status j N f jp (rest j)
  let S:=clean j N Q r R m (f Q r) xs B
  have row : R∈table j := firstInTable j
  have v : m.valid (baseCut j N) := ⟨prime,lo⟩
  have request : LateAuxiliaryDensity.requests j R N m.parent m.tag := by
    change p≤parentAt j R N ∧ 1≤childAt j R N
    exact ⟨hi,by unfold childAt baseCut AuxiliaryPrintedScales.alphabet; split <;> exact Nat.pow_pos (by decide)⟩
  have price := ctx.cell R row m v request (Or.inl rfl) B ok
  have all := internal ctx bad (rest j) (restRows j) (tailChain R (rest j) (links late))
  have child := next ctx R row m bad (rest j) (links late) v all price
  have stop := LateAuxiliaryReachedCell.stopped R m f₀ bad S (descend j N Q r f₀ bad (rest j))
    ctx.pos ctx.eight v ctx.fieldPrime ctx.offset ctx.numericRational (ctx.numericAlgebraic R row)
    (capArgs ctx row m S price) child price
  simpa only [LateAuxiliaryExecutedTree.sourceEq (tapeForm Q r (f Q r) xs) bad _ prime lo hi] using! stop

end LateAuxiliaryRecursiveSearch
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRecursiveSearch.internal
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRecursiveSearch.source
