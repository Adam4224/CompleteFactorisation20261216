module

public import PrivateChronologicalTrace
public import PrivateChronologicalScalars
import all KalaiCompositeHalving
import all KalaiCompositeRow

@[expose] public section

/-! Astra 6.2. The checked public plan selects absolute physical slot
numbers. Sequentially read exactly those private scalars, obtaining the
same sign class and square as the certified abstract comparison. -/
noncomputable section
namespace PrivateChronologicalPlan
open PrivateChronological PrivateCanonicalProduct PrivateChronologicalScalars
open PrivateChronologicalAdaptive (Verified endPair)
open KalaiAcceptedIdeal KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open PublicDependencyLedger
open scoped BigOperators
open private RowReduction.same prodRoot_square from KalaiCompositeHalving
open KalaiCompositeHalving (prodRoot)
open private check_sound from KalaiCompositeRow
open KalaiCompositeRow (selected_units)
set_option maxHeartbeats 5000000

variable {u v n : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {FieldIndex PRow B : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀j,Field (K j)] [∀j,NumberField (K j)] [∀j,Fintype (Probe j)]
variable {ends : Fin n → Classes u v}
variable (P : CheckedPlan (FieldIndex:=FieldIndex) (Row:=PRow) (B:=B) (K:=K) (Atom:=Atom)
    (Probe:=Probe) ends)
abbrev Selected := selectedPrivate P.rows P.privateRows
abbrev absoluteSlot (i : Selected P) : ℕ := (P.source i).val

theorem fold_checked (start : Classes u v) (t : RawFibre (canonical start) (canonical ∘ ends))
    (good : ¬blocked start ends P.visited t)
    (selected : List ℕ) (rows : List (ℕ × Row (u*v)))
    (ordered : selected.Pairwise (·<·)) (sorted : (rows.map Prod.fst).Pairwise (·<·))
    (literally : ∀a, a∈selected ↔ ∃ i : Selected P, absoluteSlot P i=a)
    (seen : ∀i∈P.visited, i.val∈rows.map Prod.fst)
    (correct : ∀p∈rows, ∃ i : Fin n, i.val=p.1 ∧
      Verified (canonPair start) (canonPair (t i).val) p.2) :
    ∃ z : A u v,scalarFold (canonPair start).a selected rows=some z ∧
      sameSign z (compareValue P.source (blocked start ends P.visited) (checkedData P start) t) ∧
      z^2=P.publicRoot^2 := by
  classical
  let slot := absoluteSlot P
  let ref (a : ℕ) : A u v :=
    if h : ∃ i : Selected P,slot i=a then (checkedData P start t good h.choose).value else 0
  have slotInjective : Function.Injective slot := fun _ _ h=>P.source.injective (Fin.ext h)
  have refEq (i : Selected P) : ref (slot i)=(checkedData P start t good i).value := by
    have ex : ∃ x : Selected P,slot x=slot i := ⟨i,rfl⟩
    change (if h : ∃ x : Selected P,slot x=slot i then
      (checkedData P start t good h.choose).value else 0)=(checkedData P start t good i).value
    rw [dif_pos ex,slotInjective ex.choose_spec]
  have read : ∀ a∈selected,∃ row,(a,row)∈rows := by
    intro a ha
    obtain ⟨i,rfl⟩ := (literally a).mp ha
    obtain ⟨p,hp,hkey⟩ := List.mem_map.mp (seen (P.source i) (P.sourceVisited i))
    exact ⟨p.2,by convert hp using 1; exact Prod.ext hkey.symm rfl⟩
  have signAt : ∀p∈rows,p.1∈selected → sameSign p.2.scalar (ref p.1) := by
    intro p hp hsel
    obtain ⟨i,hi⟩ := (literally p.1).mp hsel
    obtain ⟨j,hj,hv⟩ := correct p hp
    have jeq : j=P.source i := Fin.ext (hj.trans hi.symm)
    subst j
    rw [←hi,refEq]
    have endEq : endPair (canonPair start) (canonPair (t (P.source i)).val)=
        canonPair (ends (P.source i)) := by
      unfold endPair
      rw [canonPair_class,canonPair_class]
      exact congrArg canonPair (by
        simpa only [Function.comp_apply,canonical_represents] using (t (P.source i)).property)
    have valid : ∃ r : RowReduction (canonical start) (canonical (ends (P.source i)))
        (t (P.source i)).val,r.value=p.2.scalar := by
      have hlocal : ∃ r : RowReduction (normRep (canonPair start))
          (normRep (endPair (canonPair start) (canonPair (t (P.source i)).val)))
          (canonPair (t (P.source i)).val).classOf, r.value=p.2.scalar := by
        obtain ⟨r,_,hr⟩ := hv.2.2
        exact ⟨r,hr⟩
      have c := canonPair_class (t (P.source i)).val
      rw [endEq,c] at hlocal
      exact hlocal
    obtain ⟨r,hr⟩ := valid
    rw [←hr]
    have neg := orderNegative (u:=u) (v:=v)
    have ge : (4:ℤ)<(u:ℤ)*(v:ℤ) := by exact_mod_cast KalaiCompositeRow.large (u:=u) (v:=v)
    exact RowReduction.same (by change orderDisc u v ≤ -2; unfold orderDisc; nlinarith only [ge,neg])
      (checkedData P start t good i) r rfl
  obtain ⟨z,hz,hSign⟩ := scalarFold_sign ordered sorted read ref signAt
  refine ⟨z,hz,?_⟩
  have elements : selected.toFinset=Finset.univ.image slot := by
    ext a
    simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and,literally] <;> rfl
  have ndup : selected.Nodup := List.Pairwise.imp (fun h=>Nat.ne_of_lt h) ordered
  have hcard : selected.length=Fintype.card (Selected P) := by
    rw [←List.toFinset_card_of_nodup ndup,elements,Finset.card_image_of_injective _ slotInjective,
      Finset.card_univ]
  have hprod : (selected.map ref).prod=∏ i : Selected P,(checkedData P start t good i).value := by
    rw [←List.prod_toFinset ref ndup,elements,Finset.prod_image (fun _ _ _ _ h=>slotInjective h)]
    exact Finset.prod_congr rfl (fun i _=>refEq i)
  have sign : sameSign z (compareValue P.source (blocked start ends P.visited) (checkedData P start) t) := by
    rw [compareValue,dif_pos good,prodRoot]
    simpa only [hcard,hprod,canonPair_norm] using hSign
  have square : (compareValue P.source (blocked start ends P.visited) (checkedData P start) t)^2=
      P.publicRoot^2 := by
    rw [compareValue,dif_pos good,P.public_certified.2]
    have parity : Even (Fintype.card (Selected P)) := by
      -- The checked selection tests the exact number of selected private rows.
      have e := (check_sound P.ledger P.rows P.privateRows P.mark P.checked)
      simpa only [Fintype.card_coe] using e.2.2
    apply prodRoot_square _ _ _ parity
    intro i
    let r := checkedData P start t good i
    let I := canonical start
    let J := canonical (ends (P.source i))
    have hu := selected_units P start t good
    have large : (4:ℤ)<(u:ℤ)*(v:ℤ) := by exact_mod_cast KalaiCompositeRow.large (u:=u) (v:=v)
    have neg : -3*(u:ℤ)*(v:ℤ)≤ -2 := by nlinarith only [large]
    exact (PublicNormCongruence.square neg I.integralEq r.T.integralEq J.integralEq I.normCert
      r.T.normCert J.normCert hu.1 r.normUnit (hu.2 i).1 r.γ r.relation).symm
  refine ⟨sign,?_⟩
  rcases sign with zEq|zEq <;> simpa [zEq] using square


theorem execute_checked {Payload Result State : Type*}
    (draw : State → Option PairCode × State) (D : KalaiAdaptiveTranscript.Driver ℕ Payload Result n)
    (state : State) (start : Classes u v) (t : RawFibre (canonical start) (canonical ∘ ends))
    (startCode : (draw state).1=some (PairCode.ofAccepted (canonPair start)))
    (rawCodes : ∀ i : Fin n,PrivateChronologicalLinear.tapeAt draw i.val (draw state).2=
      some (PairCode.ofAccepted (canonPair (t i).val)))
    (visited : P.visited=(PrivateChronologicalAdaptive.idealLog D (canonPair start)
      (fun i=>canonPair (t i).val)).visited)
    (selected : List ℕ) (ordered : selected.Pairwise (·<·))
    (literally : ∀a, a∈selected ↔ ∃ i : Selected P, absoluteSlot P i=a) :
    match (PrivateChronologicalLinear.execute (N:=u*v) draw D state).1 with
    | .factor d _ => proper (u*v) d
    | .exhausted _ => False
    | .returned _ _ _ rows =>
      ∃ z : A u v, scalarFold (canonPair start).a selected rows=some z ∧
        sameSign z (compareValue P.source (blocked start ends P.visited) (checkedData P start) t) ∧
        z^2=P.publicRoot^2 := by
  classical
  let I := canonPair start
  let T (i : Fin n) := canonPair (t i).val
  let L := PrivateChronologicalAdaptive.idealLog D I T
  have native := PrivateChronologicalTrace.execute_known draw D state I T startCode rawCodes
  dsimp only at native
  cases runEq : (PrivateChronologicalLinear.execute (N:=u*v) draw D state).1 with
  | factor d tested =>
    rw [runEq] at native
    exact native.1
  | exhausted tested =>
    rw [runEq] at native
    exact native
  | returned observations retained result rows =>
    rw [runEq] at native
    obtain ⟨obs,_,_,iu,clean,sorted,rowsAt,proofRows⟩ := native
    have endEq (i : Fin n) : endPair I (T i)=canonPair (ends i) := by
      dsimp only [endPair,I,T]
      rw [canonPair_class,canonPair_class]
      exact congrArg canonPair (by
        simpa only [Function.comp_apply,canonical_represents] using (t i).property)
    have good : ¬blocked start ends P.visited t := by
      intro h
      rcases h with hI|⟨i,hi,hT⟩
      · exact hI (canonPair_norm start ▸ iu)
      · have inL : i∈L.observations.map Prod.fst := by
          have hi' : i∈L.visited := visited ▸ hi
          exact List.mem_toFinset.mp hi'
        apply clean ⟨i,inL,?_⟩
        change ¬IsUnit ((T i).a:A u v) ∨ ¬IsUnit ((endPair I (T i)).a:A u v)
        simpa only [T,canonPair_norm,endEq] using hT
    have seen : ∀ i∈P.visited,i.val∈rows.map Prod.fst := by
      intro i hi
      have hi' : i∈L.visited := visited ▸ hi
      obtain ⟨p,mem,hkey⟩ := List.mem_map.mp (List.mem_toFinset.mp hi')
      rw [rowsAt,obs]
      exact List.mem_map.mpr ⟨PrivateChronologicalLinear.absolute 0 p,
        List.mem_map_of_mem mem,by simp [PrivateChronologicalLinear.absolute,hkey]⟩
    exact fold_checked P start t good selected rows ordered sorted literally seen proofRows

end PrivateChronologicalPlan

set_option linter.hashCommand false in
#print axioms PrivateChronologicalPlan.fold_checked
set_option linter.hashCommand false in
#print axioms PrivateChronologicalPlan.execute_checked
