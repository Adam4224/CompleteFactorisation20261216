module

public import LateAuxiliaryRoutedCertificates
public import NativeReturnedBox
public import RetainedRationalProvenance

@[expose] public section

/-! Astra 6.2. Bounds and positive rational provenance of every atom
actually returned by a late auxiliary pivot, including earlier fields. -/
noncomputable section
namespace LateAuxiliaryReturnedBounds
open Filter Finset FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryExecutedTree
open LateAuxiliaryExecutedSchedule (rest)
open LateAuxiliaryRecursiveSearch (restRows)
open AuxiliaryExecutedFrame (Mode)
open AuxiliaryReturnedTrace (everyJoined)
open AuxiliaryReturnedFactors (restored restoredCons ValidRational)
open FifthChildRationalPopulation (rawBox)
open NativeReturnedBox (Box Within)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open scoped Classical Topology
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6300000

def width (N : ℕ) : ℕ := 2^(2*N.size)

private theorem physical {j N Q r : ℕ} (R : Row) (m : Mode) (v : FieldIncidences.Point)
    (hv : v∈searchDomain j N Q r R m) : Box (widthAt j R N) v := by
  have box {q : ℕ} {s : ZMod q} (h : v∈rawBox q (fieldHeight j N) (widthAt j R N) Q r s) :
      Box (widthAt j R N) v := by
    obtain ⟨a,b⟩:=mem_product.mp (mem_filter.mp h).1
    refine ⟨(mem_range.mp a).le,?_⟩
    have b1 := (mem_Ioc.mp b).2
    omega
  cases m <;> exact box hv

private theorem internal {j N n Q r : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (close : ∀R∈table j,widthAt j R N≤width N) :
    ∀rows : List Row,(∀R∈rows,R∈table j) → ∀k (t : FamilyTape j N Q r rows) (W : Word),
      runInternal j N Q r F bad rows k t=.row W → Within (width N) W := by
  intro rows
  induction rows with
  | nil => intro _ k t W h; cases h
  | cons R rs ih =>
    intro listed k t W h
    have each : ∀r∈rs,r∈table j := fun r hr=>listed r (List.mem_cons_of_mem R hr)
    by_cases cap : k.1.val≤parentAt j R N
    · by_cases carry : k.1.val≤childAt j R N
      · rw [pass F bad R rs k t cap carry] at h
        exact ih each k t.1 W h
      · rw [active F bad R rs k t cap (Nat.lt_of_not_ge carry)] at h
        let m:=pointMode k
        let go:=descend j N Q r F bad rs
        obtain ⟨v,rat,alg,ws,hv,_,_,_,shape,child⟩:=
          LateAuxiliaryReturnedWord.frame R m Q r (searchDomain j N Q r R m) F bad go (t.2 k) W h
        intro a ha
        rw [shape,restoredCons] at ha
        rcases List.mem_cons.mp ha with same|tail
        · subst a
          obtain ⟨a,b⟩:=physical R m v hv
          have bound:=close R (listed R (List.mem_cons_self))
          exact ⟨a.trans bound,b.trans bound⟩
        · refine everyJoined _ child (fun a=>Box (width N) a.point) ?_ a tail
          intro q _ w t'
          obtain ⟨u,below⟩:=t'
          dsimp only [go,descend] at below
          split at below
          · exact ih each _ u w below
          · cases below
    · simp only [runInternal,if_neg cap] at h <;> cases h

private theorem firstWidth {j N n Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (close : ∀R∈table j,widthAt j R N≤width N)
    (t : SourceTape j N Q r p) (W : Word) (h : source j N Q r p F bad t=.row W) : Within (width N) W := by
  by_cases guard : p.Prime ∧ baseCut j N<p ∧ p≤parentAt j (first j) N
  · rw [sourceEq F bad t guard.1 guard.2.1 guard.2.2] at h
    let m:=Mode.source p
    let go:=descend j N Q r F bad (rest j)
    obtain ⟨v,rat,alg,ws,hv,_,_,_,shape,child⟩:=
      LateAuxiliaryReturnedWord.frame (first j) m Q r (searchDomain j N Q r (first j) m) F bad go t W h
    intro a ha
    rw [shape,restoredCons] at ha
    rcases List.mem_cons.mp ha with same|tail
    · subst a
      obtain ⟨a,b⟩:=physical (first j) m v hv
      have bound:=close (first j) (firstInTable j)
      exact ⟨a.trans bound,b.trans bound⟩
    · refine everyJoined _ child (fun a=>Box (width N) a.point) ?_ a tail
      intro q _ w t'
      obtain ⟨u,below⟩:=t'
      dsimp only [go,descend] at below
      split at below
      · exact internal F bad close (rest j) (fun R row=>(restRows j R row).1) _ u w below
      · cases below
  · simp only [source,if_neg guard] at h <;> cases h

theorem allCoordinates {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀(n Q r p : ℕ) (F : FieldIncidences.Form n) (bad : ℤ) (t : SourceTape j N Q r p)
      (W : Word),source j N Q r p F bad t=.row W → Within (width N) W := by
  filter_upwards [LateAuxiliaryExecutedSchedule.widths late,eventually_gt_atTop (0:ℕ)] with N geo pos
  intro n Q r p F bad t W report
  refine firstWidth F bad (fun R hr=>?_ ) t W report
  have select := (geo R hr).2.1
  have physical : widthAt j R N≤fieldHeight j N := by omega
  exact physical.trans ((LateAuxiliaryExecutionArithmetic.heightLe j pos).trans
    ((Nat.lt_size_self N).le.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))))

theorem rational {j N n Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (t : SourceTape j N Q r p) (W : Word) (ret : source j N Q r p F bad t=.row W) :
    ∀a∈W,
      0<r*a.point.2-Q*a.point.1 ∧ Q*a.point.1+SmallPart.value a.rational=r*a.point.2 ∧
      RetainedRationalProvenance.Verified (LateAuxiliaryPoolBudget.upper N) r a := by
  intro a ha
  have cert := ((LateAuxiliaryReturnedWord.sourceValid F bad t W ret).1 a ha).2
  have h : FifthPrintedGateWiring.accepts (LateAuxiliaryPoolBudget.upper N) (r*a.point.2-Q*a.point.1) a.rational := by
    unfold LateAuxiliaryPoolBudget.upper
    rw [←LateAuxiliaryExecutedSchedule.firstCap j N]
    exact cert
  have positive : 0<r*a.point.2-Q*a.point.1 := h.1
  have order : Q*a.point.1≤r*a.point.2 := by omega
  exact ⟨h.1,by rw [h.2.2]; exact Nat.add_sub_of_le order,_,Nat.sub_le ..,h⟩

end LateAuxiliaryReturnedBounds
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReturnedBounds.allCoordinates
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReturnedBounds.rational
