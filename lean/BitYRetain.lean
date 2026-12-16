module

public import BitYRetainChain
public import BitXStruct

@[expose] public section

/-! Replace the factored-draw wrapper, projecting out the unused source
charge. Both the factor list and the exact suffix are retained. -/
noncomputable section
namespace BitYRetain
open BitXCode BitYCost BitYPre
open BitXCode (index)
open KalaiBinaryClassCursor (FactorList factored)
open KalaiFactoredBits (executeTape readIndex readIndex_lt retainTape readIndex_asCoin asCoin)
open BitYClassIndex (draw)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {M m lo b t a j k u i l : ℕ} {ρ x y z : T} {w : List Bool}

open FairFactoredInterval (restrict)

def plain (z : Option FactorList × List Bool) : Answer := (z.1.map FactorList.values,z.2)
def out (z : Option FactorList × List Bool) := result (plain z)

theorem agree (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lo M b t : ℕ) (w : List Bool) :
    plain (factored rh grh lo M b t w) = endAt lo M b 1 (executeTape M b t 1 M w) := by
  have e : plain (factored rh grh lo M b t w) =
      (restrict lo (retainTape M b t w).1,(retainTape M b t w).2) := by
    rw [←KalaiNativePrimeClock.retained_eq (NativeLiteralPrimeTest.correct rh grh)]
    unfold factored plain KalaiNativePrimeClock.project
    dsimp only
    split <;> rename_i h
    · simp [h,restrict]
    · rename_i fs
      by_cases good : lo≤fs.prod <;> simp [h,restrict,good]
  rw [e]
  unfold retainTape
  cases executeTape M b t 1 M w with
  | mk z rest =>
    cases z with
    | none => rfl
    | some fs =>
      simp only [←readIndex_asCoin,asCoin,endAt,one_mul,draw,KalaiBinaryClassCursor.index]
      cases (readIndex M b rest).value with
      | none => rfl
      | some j => by_cases a : j<fs.prod <;> by_cases c : lo≤fs.prod <;> simp [a,c,restrict,stop]

def body : T :=
  let par := T.mk (index 4) (.mk (index 3) (index 2))
  .app (.mk (.literal loop) par) (.mk (index 1) (.mk (.literal (num 1)) (.mk (index 3) .arg)))

def code := body.lam.lam.lam.lam.lam.lam.lam

def saved (ρ : T) (lo M b t : ℕ) :=
  T.pair body (.pair (num t) (.pair body.lam (.pair (num b) (.pair body.lam.lam
    (.pair (num M) (.pair body.lam.lam.lam (.pair (num lo) (.pair body.lam.lam.lam.lam
    (.pair .nil (.pair body.lam.lam.lam.lam.lam (.pair .nil (.pair body.lam.lam.lam.lam.lam.lam ρ))))))))))))

def price (M b t : ℕ) := work M b t + 100

theorem counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lo M b t : ℕ)
    (w : List Bool) (ρ : T) :
    Call (saved ρ lo M b t) (.bits w) (out (factored rh grh lo M b t w)) (price M b t) := by
  let e := T.pair (.bits w) (saved ρ lo M b t)
  have a := indexed 4 (ρ:=e) (x:=num lo) rfl
  have c := indexed 3 (ρ:=e) (x:=num M) rfl
  have d := indexed 2 (ρ:=e) (x:=num b) rfl
  have f := indexed 1 (ρ:=e) (x:=num t) rfl
  unfold out
  rw [agree]
  exact Call.body ((Within.app (Within.mk Within.literal (a.mk (c.mk d)))
    (f.mk (Within.literal.mk (c.mk Within.arg))) (run rh grh lo M b t 1 M le_rfl w)).mono
    (by unfold price; omega))

abbrev RF : Rel FactorList := fun obj =>
  more (RL RN obj.values) (more (Erased (∀ p∈obj.values,p.Prime) obj.valid) (fun _=>True))

abbrev Rule := Arrow (Erased RiemannHypothesis) fun _=> Arrow (Erased CharacterAbel.GRH) fun _=>
  Arrow RN fun _=> Arrow RN fun _=> Arrow RN fun _=> Arrow RN fun _=>
    Arrow (RL RB) fun _=>RP (RO RF) (RL RB)

theorem numbers (ps : List ℕ) : RL RN ps (nums ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ⟨_,_,rfl,rfl,ih⟩

theorem repr (z : Option FactorList × List Bool) : RP (RO RF) (RL RB) z (out z) := by
  rcases z with ⟨_|v,w⟩
  · exact ⟨_,_,rfl,rfl,bool_bits w⟩
  · exact ⟨_,_,rfl,⟨_,rfl,numbers v.values,rfl,trivial⟩,bool_bits w⟩

theorem rule (ρ : T) : Realizes Rule factored code ρ := by
  apply Realizes.lam
  rintro rh _ rfl
  apply Realizes.lam
  rintro grh _ rfl
  apply Realizes.lam
  rintro lo _ rfl
  apply Realizes.lam
  rintro M _ rfl
  apply Realizes.lam
  rintro b _ rfl
  apply Realizes.lam
  rintro t _ rfl
  apply Realizes.lam
  intro w y r
  obtain rfl := BitYCoin.input_repr _ _ r
  obtain ⟨_,_,e,h⟩ := counted rh grh lo M b t w ρ
  obtain ⟨rfl,rfl⟩ := T.pair.inj e
  exact ⟨_,h.value,repr _⟩

end BitYRetain
#print axioms BitYRetain.rule
