module

public import LateAuxiliaryExecutedTree
public import AuxiliaryReturnedProduct
import all AuxiliaryReturnedProduct

@[expose] public section

/-! Astra 6.2. Every returned word of the generated auxiliary program has its
actual rational and algebraic factor lists, positive signed modular product,
and the single prescribed high rational tag. -/
noncomputable section
namespace LateAuxiliaryReturnedWord
open Finset LateAuxiliarySchedule
open LateAuxiliaryExecutedTree
open LateAuxiliaryExecutedSchedule (rest)
open AuxiliaryExecutedFrame (Mode restore restoreHead dispatchChild)
open FifthPrintedStoppedSource (Point)
open FifthPrintedGateWiring (accepts rawChecks decodedInDomain)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome ordered)
open MainReturnedNormFactors (ValidNorm)
open AuxiliaryExecutedArguments (height acceptedRational)
open AuxiliaryReturnedTrace (everyJoined)
open AuxiliaryReturnedFactors (restored restoredCons head ValidRational acceptsUp prependAccepted)
open FifthRationalLedger
open private atomProduct from AuxiliaryReturnedProduct
open scoped Classical
set_option maxRecDepth 26000
set_option maxHeartbeats 8500000
set_option autoImplicit false
theorem frame {j N n : ℕ} (R : Row) (m : Mode) (Q r : ℕ) (D : Finset Point)
    (F : FieldIncidences.Form n) (bad : ℤ) {C : Type}
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word)
    (bits : LateAuxiliaryExecutedFrame.FrameTape j N R D C) (W : Word)
    (ret : LateAuxiliaryExecutedFrame.run j N R m Q r D F bad descend bits=.row W) :
    ∃ (v : Point) (rat alg : SmallPart.Factors) (ws : List Word),
      v∈D ∧ rawChecks v ∧
      accepts (baseCut j N) (AuxiliaryExecutedArguments.rational m.tag Q r v) rat ∧
      accepts (childAt j R N) (AuxiliaryExecutedArguments.algebraic m.parent F v) alg ∧
      W=restoreHead m (⟨m.prime,v,rat,alg⟩::ws.flatten) ∧
      List.Forall₂
        (fun q w=>∃ tape,descend q (FifthSourceIncidence.pointSlope q v) tape=.row w)
        (ordered (baseCut j N) bad alg) ws := by
  let S := LateAuxiliaryExecutedFrame.code j N R m Q r D F bad descend
  let iv := LateAuxiliaryRawQuota.inverse j N
  have H : restore m (RoutedSourceTransaction.run S iv iv bits ()).2=.row W := ret
  cases o : (RoutedSourceTransaction.run S iv iv bits ()).2 with
  | failed => simp only [o,restore] at H; cases H
  | factor d proof => simp only [o,restore] at H; cases H
  | row V =>
    have eq : W=restoreHead m V := by
      exact (Outcome.row.inj (by simpa only [o,restore] using H)).symm
    unfold RoutedSourceTransaction.run RoutedSourceTransaction.search at o
    obtain ⟨h,b,_,hit⟩ := RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ o
    cases h
    obtain ⟨v,ws,read,checks,rv,av,continued,shape⟩ :=
      RoutedSourceSignedProduct.reached (N:=N) (p:=m.prime) (y:=baseCut j N) (Y:=childAt j R N)
        (D:=D) (a:=AuxiliaryExecutedArguments.rational m.tag Q r)
        (b:=AuxiliaryExecutedArguments.algebraic m.parent F) S () b V hit
    let rat := (S.rational () v b.2.1).factors
    let alg := (S.algebraic () v b.2.1 b.2.2.1).factors
    let ds := dispatchChild descend v
    have traced := MainReturnedWord.childRows ds (N.size+1) (ordered (baseCut j N) bad alg) b.2.2.2 () ws continued
    have facts : List.Forall₂
        (fun q w=>∃ tape,descend q (FifthSourceIncidence.pointSlope q v) tape=.row w)
        (ordered (baseCut j N) bad alg) ws := by
      refine List.Forall₂.imp ?_ traced
      intro q w h
      obtain ⟨_,tape,ret⟩ := h
      exact ⟨tape,ret⟩
    exact ⟨v,rat,alg,ws,decodedInDomain read,checks,rv,av,eq.trans (congrArg (restoreHead m) shape),facts⟩

theorem internal {j N n Q r : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) :
    ∀ (rows : List Row) (k : Key j N) (bits : FamilyTape j N Q r rows) (W : Word),
      runInternal j N Q r F bad rows k bits=.row W →
      ∀a∈W,ValidNorm F a ∧ ValidRational (baseCut j N) Q r a := by
  intro rows
  induction rows with
  | nil =>
    intro k bits W ret
    simp only [runInternal] at ret; cases ret
  | cons R rows ih =>
    intro k bits W ret
    by_cases cap : k.1.val≤parentAt j R N
    · by_cases carry : k.1.val≤childAt j R N
      · rw [pass F bad R rows k bits cap carry] at ret
        exact ih k bits.1 W ret
      · rw [active F bad R rows k bits cap (Nat.lt_of_not_ge carry)] at ret
        let m := pointMode k
        let go := descend j N Q r F bad rows
        obtain ⟨v,rat,alg,ws,_,checks,rOK,aOK,shape,children⟩ :=
          frame R m Q r (searchDomain j N Q r R m) F bad go (bits.2 k) W ret
        have adopted (q : ℕ) (w : Word)
            (tr : ∃ tape,go q (FifthSourceIncidence.pointSlope q v) tape=.row w) :
            ∀ a∈w,ValidNorm F a ∧ ValidRational (baseCut j N) Q r a := by
          obtain ⟨tape,h⟩ := tr
          dsimp only [go,descend] at h
          split at h
          · exact ih _ tape w h
          · cases h
        intro a mem
        rw [shape,restoredCons] at mem
        rcases List.mem_cons.mp mem with same | tail
        · subst a
          have prime : m.prime.Prime := (childData k.1).1
          have h := head m F prime v checks rat alg rOK aOK
          have t : m.tag=1 := rfl
          have b : 1≤baseCut j N := Nat.pow_pos (by decide)
          simpa only [t,max_eq_left b] using h
        · exact everyJoined _ children _ (fun q _ w=>adopted q w) a tail
    · simp only [runInternal,if_neg cap] at ret; cases ret

theorem sourceShape {j N n Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : SourceTape j N Q r p) (W : Word)
    (ret : LateAuxiliaryExecutedTree.source j N Q r p F bad bits=.row W) :
    ∃ (a : Atom) (tail : Word) (rat : SmallPart.Factors),
      W=a::tail ∧ a.rational=(p,1)::rat ∧
      accepts (baseCut j N) (height Q r a.point/p) rat ∧
      p∣height Q r a.point ∧ p.Prime ∧ baseCut j N<p ∧ p≤parentAt j (first j) N ∧
      ValidNorm F a ∧
      ∀z∈tail,ValidNorm F z ∧ ValidRational (baseCut j N) Q r z := by
  by_cases guard : p.Prime ∧ baseCut j N<p ∧ p≤parentAt j (first j) N
  · rw [sourceEq F bad bits guard.1 guard.2.1 guard.2.2] at ret
    let m := Mode.source p
    let go := descend j N Q r F bad (rest j)
    obtain ⟨v,rat,alg,ws,_,checks,rOK,aOK,shape,children⟩ :=
      frame (first j) m Q r (searchDomain j N Q r (first j) m) F bad go bits W ret
    let a : Atom := restored m ⟨p,v,rat,alg⟩
    have ratExact := acceptedRational rOK
    have verified := head m F guard.1 v checks rat alg rOK aOK
    refine ⟨a,ws.flatten,rat,shape.trans (restoredCons _ _ _),rfl,ratExact.2,ratExact.1,
      guard.1,guard.2.1,guard.2.2,verified.1,?_⟩
    intro z hz
    refine everyJoined _ children (fun a=>ValidNorm F a ∧ ValidRational (baseCut j N) Q r a) ?_ z hz
    intro q _ w trace
    obtain ⟨tape,out⟩ := trace
    dsimp only [go,descend] at out
    split at out
    · exact internal F bad (rest j) _ tape w out
    · cases out
  · simp only [LateAuxiliaryExecutedTree.source,if_neg guard] at ret; cases ret

theorem sourceValid {j N n Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : SourceTape j N Q r p) (W : Word)
    (ret : LateAuxiliaryExecutedTree.source j N Q r p F bad bits=.row W) :
    (∀a∈W,ValidNorm F a ∧ ValidRational (parentAt j (first j) N) Q r a) ∧
      ((W.map Atom.rational).flatten.filter (fun pe=>baseCut j N<pe.1))=[(p,1)] := by
  obtain ⟨a,tail,rat,shape,eq,rec,division,prime,lo,hi,norm,list⟩ := sourceShape F bad bits W ret
  have baseLe : baseCut j N≤parentAt j (first j) N := lo.le.trans hi
  have noHigh {fs : SmallPart.Factors}
      (low : ∀pe∈fs,pe.1≤baseCut j N) : fs.filter (fun pe=>baseCut j N<pe.1)=[] := by
    induction fs with
    | nil => rfl
    | cons e fs ih =>
      have cut : ¬baseCut j N<e.1 := not_lt_of_ge (low e (List.mem_cons_self))
      simp only [List.filter_cons,decide_eq_false cut,if_false]
      exact ih (fun pe h=>low pe (List.mem_cons_of_mem _ h))
  constructor
  · intro z mem
    rw [shape] at mem
    rcases List.mem_cons.mp mem with same | other
    · subst z
      refine ⟨norm,?_⟩
      unfold ValidRational
      rw [eq]
      exact acceptsUp (max_le baseLe hi) (prependAccepted prime division rec)
    · exact ⟨(list z other).1,acceptsUp baseLe (list z other).2⟩
  · rw [shape,List.map_cons,List.flatten_cons,List.filter_append,eq]
    simp only [List.filter_cons,decide_eq_true lo,if_true]
    have headEmpty := noHigh (fun e he=>(rec.2.1 e he).2.1)
    have restEmpty : ((tail.map Atom.rational).flatten.filter (fun pe=>baseCut j N<pe.1))=[] := by
      apply noHigh
      intro pe entry
      obtain ⟨fs,source,factor⟩ := List.mem_flatten.mp entry
      obtain ⟨z,mem,eq⟩ := List.mem_map.mp source
      rw [←eq] at factor
      exact (((list z mem).2).2.1 pe factor).2.1
    rw [headEmpty,restEmpty]
    rfl

theorem product {j N n Q r p : ℕ} [NeZero N] (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : SourceTape j N Q r p) (W : Word)
    (qUnit : IsUnit (Q:ZMod N))
    (rough : ∀q : ℕ,q.Prime → q≤parentAt j (first j) N → ¬q∣N)
    (ret : LateAuxiliaryExecutedTree.source j N Q r p F bad bits=.row W) :
    (∀a∈W,IsUnit (evalAtom N Q r a)) ∧ rationalValue N Q W*fieldValue N Q r W=1 ∧
    ((W.map Atom.rational).flatten.filter (fun pe=>baseCut j N<pe.1))=[(p,1)] ∧
    ∀a∈W,ValidNorm F a := by
  obtain ⟨verified,tag⟩ := sourceValid F bad bits W ret
  have point (a : Atom) (mem : a∈W) := atomProduct a (verified a mem).2 qUnit rough
  refine ⟨fun a h=>(point a h).1,?_,tag,fun a h=>(verified a h).1⟩
  calc
    _ = (W.map (fun a=>evalCorrection N Q a*evalAtom N Q r a)).prod := by
      rw [List.prod_map_mul]
      rfl
    _ = 1 := by
      have each (w : Word) (h : ∀a∈w,evalCorrection N Q a*evalAtom N Q r a=1) :
          (w.map (fun a=>evalCorrection N Q a*evalAtom N Q r a)).prod=1 := by
        induction w with
        | nil => rfl
        | cons a tail ih =>
          rw [List.map_cons,List.prod_cons,h a (List.mem_cons_self),one_mul]
          exact ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
      exact each W (fun a h=>(point a h).2)

end LateAuxiliaryReturnedWord
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReturnedWord.sourceValid
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReturnedWord.product
