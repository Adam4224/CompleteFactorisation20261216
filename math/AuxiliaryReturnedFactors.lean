module

public import AuxiliaryReturnedTrace
public import FifthSourcePublicRow

@[expose] public section

/-! Astra 6.2. Restore the checked rational tag or algebraic parent in
the actual auxiliary head. The ordinary rational list of every internal
atom stays in the base. -/
noncomputable section
namespace AuxiliaryReturnedFactors
open Finset AuxiliaryExecutedFrame AuxiliaryExecutedTree AuxiliaryPrintedFieldSupply AuxiliaryPrintedProfile
open AuxiliaryExecutedArguments AuxiliaryReturnedTrace
open FifthPrintedGateWiring (accepts rawChecks)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open MainReturnedNormFactors (ValidNorm)
open scoped Classical
set_option maxRecDepth 17500
set_option maxHeartbeats 4500000

def restored (m : Mode) (a : Atom) : Atom :=
  match m with
  | .source p => {a with rational:=(p,1)::a.rational}
  | .internal q _ => {a with algebraic:=(q,1)::a.algebraic}

@[simp] theorem restoredCons (m : Mode) (a : Atom) (W : Word) :
    restoreHead m (a::W)=restored m a::W := by cases m <;> rfl

@[simp] theorem restoredPoint (m : Mode) (a : Atom) : (restored m a).point=a.point := by
  cases m <;> rfl

theorem acceptsUp {y Y a : ℕ} {fs : SmallPart.Factors}
    (le : y≤Y) (h : accepts y a fs) : accepts Y a fs := by
  refine ⟨h.1,?_,h.2.2⟩
  intro pe mem
  obtain ⟨p,cap,e⟩ := h.2.1 pe mem
  exact ⟨p,cap.trans le,e⟩

theorem prependAccepted {p y a : ℕ} (prime : p.Prime) {fs : SmallPart.Factors}
    (dv : p∣a) (h : accepts y (a/p) fs) : accepts (max y p) a ((p,1)::fs) := by
  refine ⟨h.1.trans_le (Nat.div_le_self _ _),?_,?_⟩
  · intro pe mem
    rcases List.mem_cons.mp mem with rfl | remaining
    · exact ⟨prime,le_max_right _ _,Nat.zero_lt_one⟩
    · exact (acceptsUp (le_max_left y p) h).2.1 pe remaining
  · change p^1*SmallPart.value fs=a
    rw [pow_one,h.2.2,Nat.mul_div_cancel' dv]

def ValidRational (B Q r : ℕ) (a : Atom) : Prop :=
  accepts B (height Q r a.point) a.rational

theorem head {n y Y Q r : ℕ} (m : Mode) (F : FieldIncidences.Form n)
    (prime : m.prime.Prime) (v : FieldIncidences.Point) (checks : rawChecks v)
    (rat alg : SmallPart.Factors)
    (hr : accepts y (rational m.tag Q r v) rat)
    (ha : accepts Y (algebraic m.parent F v) alg) :
    let a:=restored m ⟨m.prime,v,rat,alg⟩
    ValidNorm F a ∧ ValidRational (max y m.tag) Q r a := by
  have rp := acceptedRational hr
  have ap := acceptedAlgebraic ha
  cases m with
  | source p =>
    exact ⟨⟨checks.2,checks.1.pos,Y,by simpa only [Mode.parent,Nat.div_one] using! ap.2⟩,
      prependAccepted prime rp.1 rp.2⟩
  | internal q s =>
    exact ⟨⟨checks.2,checks.1.pos,max Y q,prependAccepted prime ap.1 ap.2⟩,
      acceptsUp (le_max_left _ _) (by simpa only [Mode.tag,Nat.div_one] using! rp.2)⟩

theorem internal {N n Q r : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) :
    ∀ (rows : List Row) (k : Key N) (bits : FamilyTape N Q r rows) (W : Word),
      runInternal N Q r F bad rows k bits=.row W →
      ∀a∈W,ValidNorm F a ∧ ValidRational (baseCap N) Q r a := by
  intro rows
  induction rows with
  | nil =>
    intro k bits W ret
    simp only [runInternal] at ret; cases ret
  | cons R rows ih =>
    intro k bits W ret
    by_cases cap : k.1.val≤parentCap R N
    · by_cases carry : k.1.val≤childCap R N
      · rw [pass F bad R rows k bits cap carry] at ret
        exact ih k bits.1 W ret
      · rw [active F bad R rows k bits cap (Nat.lt_of_not_ge carry)] at ret
        let m := pointMode k
        let go := descend N Q r F bad rows
        obtain ⟨v,rat,alg,ws,_,checks,rOK,aOK,shape,children⟩ :=
          frame R m Q r (searchDomain N Q r R m) F bad go (bits.2 k) W ret
        have adopted (q : ℕ) (w : Word)
            (tr : ∃ tape,go q (FifthSourceIncidence.pointSlope q v) tape=.row w) :
            ∀ a∈w,ValidNorm F a ∧ ValidRational (baseCap N) Q r a := by
          obtain ⟨tape,h⟩ := tr
          dsimp only [go,descend] at h
          split at h
          · exact ih _ tape w h
          · cases h
        intro a mem
        rw [shape,restoredCons] at mem
        rcases List.mem_cons.mp mem with same | tail
        · subst a
          have prime : m.prime.Prime := (AuxiliaryCleanTape.childPrime k.1).out
          have h := head m F prime v checks rat alg rOK aOK
          have t : m.tag=1 := rfl
          have b : 1≤baseCap N := Nat.pow_pos (by decide)
          simpa only [t,max_eq_left b] using h
        · exact everyJoined _ children _ (fun q _ w=>adopted q w) a tail
    · simp only [runInternal,if_neg cap] at ret; cases ret

theorem sourceShape {N n Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : SourceTape N Q r p) (W : Word)
    (ret : AuxiliaryExecutedTree.source N Q r p F bad bits=.row W) :
    ∃ (a : Atom) (tail : Word) (rat : SmallPart.Factors),
      W=a::tail ∧ a.rational=(p,1)::rat ∧
      accepts (baseCap N) (height Q r a.point/p) rat ∧
      p∣height Q r a.point ∧ p.Prime ∧ baseCap N<p ∧ p≤parentCap first N ∧
      ValidNorm F a ∧
      ∀z∈tail,ValidNorm F z ∧ ValidRational (baseCap N) Q r z := by
  by_cases guard : p.Prime ∧ baseCap N<p ∧ p≤parentCap first N
  · rw [sourceEq F bad bits guard.1 guard.2.1 guard.2.2] at ret
    let m := Mode.source p
    let go := descend N Q r F bad rest
    obtain ⟨v,rat,alg,ws,_,checks,rOK,aOK,shape,children⟩ :=
      frame first m Q r (searchDomain N Q r first m) F bad go bits W ret
    let a : Atom := restored m ⟨p,v,rat,alg⟩
    have ratExact := acceptedRational rOK
    have verified := head m F guard.1 v checks rat alg rOK aOK
    refine ⟨a,ws.flatten,rat,shape.trans (restoredCons _ _ _),rfl,ratExact.2,ratExact.1,
      guard.1,guard.2.1,guard.2.2,verified.1,?_⟩
    intro z hz
    refine everyJoined _ children (fun a=>ValidNorm F a ∧ ValidRational (baseCap N) Q r a) ?_ z hz
    intro q _ w trace
    obtain ⟨tape,out⟩ := trace
    dsimp only [go,descend] at out
    split at out
    · exact internal F bad rest _ tape w out
    · cases out
  · simp only [AuxiliaryExecutedTree.source,if_neg guard] at ret; cases ret

theorem sourceValid {N n Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : SourceTape N Q r p) (W : Word)
    (ret : AuxiliaryExecutedTree.source N Q r p F bad bits=.row W) :
    (∀a∈W,ValidNorm F a ∧ ValidRational (parentCap first N) Q r a) ∧
      ((W.map Atom.rational).flatten.filter (fun pe=>baseCap N<pe.1))=[(p,1)] := by
  obtain ⟨a,tail,rat,shape,eq,rec,division,prime,lo,hi,norm,list⟩ := sourceShape F bad bits W ret
  have baseLe : baseCap N≤parentCap first N := lo.le.trans hi
  have noHigh {fs : SmallPart.Factors}
      (low : ∀pe∈fs,pe.1≤baseCap N) : fs.filter (fun pe=>baseCap N<pe.1)=[] := by
    induction fs with
    | nil => rfl
    | cons e fs ih =>
      have cut : ¬baseCap N<e.1 := not_lt_of_ge (low e List.mem_cons_self)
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
    have restEmpty : ((tail.map Atom.rational).flatten.filter (fun pe=>baseCap N<pe.1))=[] := by
      apply noHigh
      intro pe entry
      obtain ⟨fs,source,factor⟩ := List.mem_flatten.mp entry
      obtain ⟨z,mem,eq⟩ := List.mem_map.mp source
      rw [←eq] at factor
      exact (((list z mem).2).2.1 pe factor).2.1
    rw [headEmpty,restEmpty]
    rfl

end AuxiliaryReturnedFactors
#print axioms AuxiliaryReturnedFactors.internal
#print axioms AuxiliaryReturnedFactors.sourceShape
#print axioms AuxiliaryReturnedFactors.sourceValid
