module

public import RoutedExecutedDescendants
public import RoutedSourceSignedProduct

@[expose] public section

/-! Astra 6.2. A bound chosen from the printed boxes before the numerical
search covers all atoms returned by the routed search and its descendants. -/
noncomputable section
namespace NativeReturnedBox

open Finset MainRoutedSchedule MainInternalRecursiveExecution MainInternalChildLoop
open MainInternalRequestLoop FifthPrintedGateWiring
open MainInternalRational (internalWidth)
open FifthWindowCase (baseBits firstBits)
open MainActualDescentDepth (step)
open FifthIncomingNormalization (y)
open FifthPrintedStoppedSource (Point)
open RoutedExecutedChildren (start)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000
universe u

def Box (V : ℕ) (p : Point) : Prop := p.1 ≤ V ∧ p.2 ≤ V

def Within (V : ℕ) (W : Word) := ∀ a ∈ W, Box V a.point

theorem within_mono {V U : ℕ} {W : Word} (le : V ≤ U) (bounded : Within V W) : Within U W :=
  fun a ha => ⟨(bounded a ha).1.trans le, (bounded a ha).2.trans le⟩

theorem within_join {V : ℕ} {W : List Word} (bound : ∀ w ∈ W, Within V w) : Within V W.flatten := by
  intro a ha
  obtain ⟨w, hw, aw⟩ := List.mem_flatten.mp ha
  exact bound w hw a aw

theorem child_bound {N : ℕ} {H C : Type*} (V : ℕ) (child : H → ℕ → C → H × Outcome N Word)
    (good : ∀ k q c w, (child k q c).2 = .row w → Within V w)
    (m : ℕ) (qs : List ℕ) (bits : Tape C m) (z : H) (W : List Word)
    (ret : (MainInternalChildLoop.run child m qs bits z).2 = .row W) :
    Within V W.flatten := by
  apply within_join
  have all := MainReturnedWord.childRows child m qs bits z W ret
  clear ret
  induction all with
  | nil => simp
  | @cons q w _qs ws hit _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with e | inTail
    · subst a
      obtain ⟨k,tape,done⟩ := hit
      exact good k q tape w done
    · exact ih a inTail

theorem raw_box {q M V Q r : ℕ} {s : ZMod q} {v : Point}
    (rank : v ∈ FifthChildRationalPopulation.rawBox q M V Q r s) : Box V v := by
  have mem := mem_product.mp ((mem_filter.mp rank).1)
  exact ⟨(mem_range.mp mem.1).le, (mem_Ioc.mp mem.2).2.trans (by omega)⟩

private theorem ranked {N n Q r e V : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (bad : ℤ) (k : Key N)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (good : ∀ h q t bits W, (child h q t bits).2 = .row W → Within V W)
    (width : internalWidth N e ≤ V) (tape : Tape (LocalBlock N Q r e GR GA C k) (rawCount N e))
    (state : H) (W : Word) (ret : (runRanked R bad k child tape state).2 = .row W) : Within V W := by
  unfold runRanked at ret
  obtain ⟨z,u,_,go⟩ := MainReturnedWord.stoppedRow _ _ _ _ _ _ _ ret
  unfold localStep at go
  obtain ⟨v,rank,_,fin⟩ := MainReturnedWord.reachedRow _ _ _ _ z u W go
  have vRank := decodedInDomain rank
  have inside : Box (internalWidth N e) v := raw_box vRank
  unfold localComplete at fin
  let p := k.1.val
  let Y := 2 ^ step N e
  let rr := (R.rational e p z v u.2.1).report (y N)
  let ar := (R.algebraic e p z v u.2.1 u.2.2.1).report Y
  let down := fun state q bits => child state q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) bits
  let qs := ordered (2^baseBits N) bad ar.factors
  let init := R.enter e p z v u.2.1 u.2.2.1
  let out := MainInternalChildLoop.run down Y qs u.2.2.2 init
  change commit N p v rr ar out.2 = .row W at fin
  cases childRun : out.2 with
  | failed => simp only [childRun, commit] at fin; cases fin
  | factor d proof => simp only [childRun, commit] at fin; cases fin
  | row words =>
    have eq := (Outcome.row.inj (by simpa only [childRun, commit] using fin :
      (Outcome.row (⟨p,v,rr.factors,(p,1)::ar.factors⟩::words.flatten) : Outcome N Word) = .row W))
    subst W
    have tails := child_bound V down (fun h q c w hret => good h q _ c w hret)
      Y qs u.2.2.2 init words childRun
    intro atom ha
    rcases List.mem_cons.mp ha with front | back
    · subst atom
      exact ⟨inside.1.trans width, inside.2.trans width⟩
    · exact tails atom back

def treeWidth (N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, e => max (internalWidth N e) (treeWidth N h (step N e))

theorem internal {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (bad : ℤ) :
    ∀ h e (key : Key N) (t : FamilyTape N Q r GR GA h e) (z : H) (W : Word),
      (MainInternalRecursiveExecution.run R bad h e key t z).2 = .row W → Within (treeWidth N h e) W := by
  intro h
  induction h with
  | zero =>
    intro e key t z W ret
    by_cases base : key.1.val≤2^baseBits N
    · have nil : [] = W := Outcome.row.inj (by simpa only [MainInternalRecursiveExecution.run, if_pos base] using ret)
      subst W
      simp [Within]
    · simp only [MainInternalRecursiveExecution.run, if_neg base] at ret; cases ret
  | succ h ih =>
    intro e key t z W ret
    by_cases base : key.1.val≤2^baseBits N
    · have nil : [] = W := Outcome.row.inj (by simpa only [MainInternalRecursiveExecution.run, if_pos base] using ret)
      subst W
      simp [Within]
    · by_cases carry : key.1.val≤2^step N e
      · exact within_mono (le_max_right (internalWidth N e) _)
          (ih (step N e) key (t key).1 z W (by
            simpa only [MainInternalRecursiveExecution.run, if_neg base, if_pos carry] using ret))
      · let down := fun (k : H) (q : ℕ) (s : ZMod q) (v : FamilyTape N Q r GR GA h (step N e)) =>
          if live : q≤2^firstBits N ∧ s.val≤2^firstBits N then
            MainInternalRecursiveExecution.run R bad h (step N e)
              (⟨q,Nat.lt_succ_of_le live.1⟩,⟨s.val,Nat.lt_succ_of_le live.2⟩) v k
          else (k,.failed)
        have ran : (runRanked R bad key down (t key).2 z).2 = .row W := by
          simpa only [MainInternalRecursiveExecution.run, if_neg base, if_neg carry, down] using ret
        refine ranked R bad key down ?_ (le_max_left _ _) (t key).2 z W ran
        intro w q s v Ws row
        by_cases live : q≤2^firstBits N ∧ s.val≤2^firstBits N
        · exact within_mono (le_max_right (internalWidth N e) _)
            (ih (step N e) (⟨q,Nat.lt_succ_of_le live.1⟩,⟨s.val,Nat.lt_succ_of_le live.2⟩) v w Ws
              (by simpa only [down, dif_pos live] using row))
        · simp only [down, dif_neg live] at row; cases row

def windowWidth (N : ℕ) (j : Fin 5) :=
  max (sourceWidth N j) (treeWidth N N.size.size (start N j))

def mainWidth (N : ℕ) := (univ : Finset (Fin 5)).sup (windowWidth N)

theorem window_le (N : ℕ) (j : Fin 5) : windowWidth N j ≤ mainWidth N :=
  le_sup (f := windowWidth N) (mem_univ j)

end NativeReturnedBox
