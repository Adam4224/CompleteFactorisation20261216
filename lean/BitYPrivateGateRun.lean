module

public import BitYPrivateGateTail

@[expose] public section

/-! The complete numerical gate for supplied cutoffs. The cofactor
guard precedes both readers, and each reader uses the exact suffix
returned by the previous stage. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallPart (Tree extract)
open MainPrivateScreenReports (Report)
open FastEllipticMergedReport (mergeTree residualDvd)
open BitCantorPaidTreeBound (potential)
open SmallFactorStreamedTrials (Input thenRead transform ret)
open LatePrivateReports (neutral stamp)

set_option maxRecDepth 12000
set_option maxHeartbeats 3900000

def gateGenusParams (N base y L : ℕ) {a : ℕ} (pos : 0<a) : T :=
  .pair (num N) (.pair (num base) (.pair (num y) (.pair (num L) (smallTree (neutral a pos)))))

def gateAfterGenus : T :=
  let result := T.fst .arg
  let base := T.fst (.snd .outer)
  let N := T.fst .outer
  let y := T.fst (.snd (.snd .outer))
  let L := T.fst (.snd (.snd (.snd .outer)))
  let keep := T.snd (.snd (.snd (.snd .outer)))
  let setup := T.mk N (.mk y (.mk L (.mk keep (.snd result))))
  let report := T.app (.mk (.literal extractBody) base) (.fst result)
  .branch .arg (.literal .nil) (.app (.mk (.literal gateAfterExtract) setup) report)

def gateCombined (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N base y L : ℕ) (i : Fin 5) {a : ℕ} (pos : 0<a) :
    Option (Tree a × List Bool) → Option (Report N i a × List Bool)
  | none => none
  | some (u,t) => (fastTail rh grh N y L base u t).map (fun (v,w) => (stamp N i pos (mergeTree base u v),w))

theorem potential_mono {a b : ℕ} (h : a≤b) : potential a≤potential b :=
  max_le_max le_rfl (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.log_mono_right h)) _)

def gateExtra (N a F : ℕ) : ℕ :=
  potential N*F+potential a*extractUnit a.size+(a.size+1)*packUnit a.size+800

theorem gate_after_genus_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N a base y L F : ℕ} (i : Fin 5) (pos : 0<a) (ha : a≤N) (fee : FastFee N y L F)
    (g : Option (Tree a × List Bool)) (good : ∀ u t, g=some (u,t) → ReachedTree u) :
    Within gateAfterGenus (.pair (treeTape g) (.pair gateAfterGenus (gateGenusParams N base y L pos)))
      (reportTape (gateCombined rh grh N base y L i pos g)) (gateExtra N a F) := by
  cases g with
  | none => exact (Within.no Within.arg Within.literal).mono (by unfold gateExtra; omega)
  | some p =>
    obtain ⟨u,t⟩ := p
    let env := T.pair (treeTape (some (u,t))) (.pair gateAfterGenus (gateGenusParams N base y L pos))
    have arg : Within .arg env (treeTape (some (u,t))) 2 := Within.arg
    have n : Within (.fst .outer) env (num N) 4 := Within.outer.left
    have b : Within (.fst (.snd .outer)) env (num base) 5 := Within.outer.right.left
    have yRep : Within (.fst (.snd (.snd .outer))) env (num y) 6 := Within.outer.right.right.left
    have conf : Within (.fst (.snd (.snd (.snd .outer)))) env (num L) 7 := Within.outer.right.right.right.left
    have keep : Within (.snd (.snd (.snd (.snd .outer)))) env (smallTree (neutral a pos)) 7 :=
      Within.outer.right.right.right.right
    have ready := Within.mk n (Within.mk yRep (Within.mk conf (Within.mk keep arg.left.right)))
    have read := Within.app (Within.mk (Within.literal (y := extractBody)) b) arg.left.left
      (extract_reached_counted (y := base) (good u t rfl))
    have next := gate_after_extract_counted rh grh (base := base) i pos ha fee u t
    have cap := Nat.mul_le_mul_right F (potential_mono ((Nat.le_of_dvd pos (residualDvd base u)).trans ha))
    refine (Within.yes arg (Within.app (Within.mk (Within.literal (y := gateAfterExtract)) ready) read next)).mono ?_
    unfold gateExtra
    omega

def neutralBody : T :=
  .branch (.app (.app eqCode .arg) (.literal (num 1))) (.mk (.literal (.tag 1)) .arg) (.literal .nil)

theorem neutral_counted {a : ℕ} (pos : 0<a) (ρ : T) :
    Within neutralBody (.pair (num a) ρ) (smallTree (neutral a pos)) 195 := by
  have arg : Within .arg (.pair (num a) ρ) (num a) 2 := Within.arg
  have test := eq_apply arg (Within.literal (y := num 1))
  have tiny : min a.size (1:ℕ).size≤1 := min_le_right _ _
  unfold neutral
  by_cases one : a=1
  · rw [decide_eq_true one] at test
    rw [dite_eq_left one,smallTree_cast]
    exact (Within.yes test Within.literal).mono (by omega)
  · rw [decide_eq_false one] at test
    rw [dite_eq_right one]
    exact (Within.no test (Within.mk Within.literal arg)).mono (by omega)

def numericalGateInput (N a base y L : ℕ) (w : List Bool) : T :=
  .pair (num N) (.pair (num a) (.pair (num base) (.pair (num y) (.pair (num L) (.bits w)))))

def gateAfterNeutral : T :=
  let old := T.fst .outer
  let N := T.fst old
  let a := T.fst (.snd old)
  let base := T.fst (.snd (.snd old))
  let y := T.fst (.snd (.snd (.snd old)))
  let L := T.fst (.snd (.snd (.snd (.snd old))))
  let w := T.snd (.snd (.snd (.snd (.snd old))))
  let check := T.app (.app leCode a) N
  let data := T.mk (.mk base L) (.mk N (.mk a w))
  let genus := T.app (.literal (.pair runGenus .nil)) data
  let config := T.mk N (.mk base (.mk y (.mk L .arg)))
  .branch check (reportPack .arg .arg w) (.app (.mk (.literal gateAfterGenus) config) genus)

def numericalGate : T := .app (.lam gateAfterNeutral) (.app (.lam neutralBody) (.fst (.snd .arg)))

def genusPrefix (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (base L N : ℕ) {a : ℕ} (pos : 0<a) : Input (Tree a) :=
  BitScreenArithmeticGenusPrefix.run rh grh BitCantorBudgetedTrial.execute base L N a pos

private theorem prepared_combined (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N a base y : ℕ} (i : Fin 5) (pos : 0<a) (fit : a≤N) (w : List Bool) :
    BitScreenArithmeticNativeGate.prepared rh grh N i a pos base y (genusPrefix rh grh base N.size N pos) w =
      gateCombined rh grh N base y N.size i pos (genusPrefix rh grh base N.size N pos w) := by
  unfold BitScreenArithmeticNativeGate.prepared
  rw [ite_eq_left fit]
  simp only [BitScreenArithmeticNativeGate.withGenus,transform,thenRead]
  cases g : genusPrefix rh grh base N.size N pos w with
  | none => rfl
  | some out =>
    obtain ⟨u,t⟩ := out
    change _ = (fastTail rh grh N y N.size base u t).map _
    unfold fastTail
    dsimp only
    cases BitScreenArithmeticGate.walkInput rh grh NativeLiteralPrimeTest.test N.size y N.size N
      (extract base u).2 (FastEllipticMergedReport.residualPositive base u) t with
    | none => rfl
    | some pair => obtain ⟨result,tail⟩ := pair; rfl

theorem numerical_gate_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N a base y F G : ℕ} (i : Fin 5) (pos : 0<a) (fee : FastFee N y N.size F) (w : List Bool)
    (genus : Within runGenus (.pair (runInput base N.size N a w) (.pair runGenus .nil))
      (treeTape (genusPrefix rh grh base N.size N pos w)) G) (ρ : T) :
    Within numericalGate (.pair (numericalGateInput N a base y N.size w) ρ)
      (reportTape (BitScreenArithmeticNativeGate.prepared rh grh N i a pos base y
        (genusPrefix rh grh base N.size N pos) w)) (G+gateExtra N a F+38*N.size+430) := by
  let env := T.pair (numericalGateInput N a base y N.size w) ρ
  let current := T.pair (smallTree (neutral a pos)) (.pair gateAfterNeutral env)
  have aRep : Within (.fst (.snd .arg)) env (num a) 4 := Within.arg.right.left
  have quiet := Within.app Within.lam aRep (neutral_counted pos (.pair neutralBody env))
  have n : Within (.fst (.fst .outer)) current (num N) 5 := Within.outer.left.left
  have a₀ : Within (.fst (.snd (.fst .outer))) current (num a) 6 := Within.outer.left.right.left
  have baseRep : Within (.fst (.snd (.snd (.fst .outer)))) current (num base) 7 := Within.outer.left.right.right.left
  have yRep : Within (.fst (.snd (.snd (.snd (.fst .outer))))) current (num y) 8 := Within.outer.left.right.right.right.left
  have LRep : Within (.fst (.snd (.snd (.snd (.snd (.fst .outer)))))) current (num N.size) 9 :=
    Within.outer.left.right.right.right.right.left
  have tape : Within (.snd (.snd (.snd (.snd (.snd (.fst .outer)))))) current (.bits w) 9 :=
    Within.outer.left.right.right.right.right.right
  have test := le_apply a₀ n
  have bound := min_le_right a.size N.size
  by_cases fit : a≤N
  · rw [decide_eq_true fit] at test
    rw [prepared_combined rh grh i pos fit]
    have data := Within.mk (Within.mk baseRep LRep) (Within.mk n (Within.mk a₀ tape))
    have entered := Within.app (Within.literal (y := .pair runGenus .nil)) data genus
    have config := Within.mk n (Within.mk baseRep (Within.mk yRep (Within.mk LRep Within.arg)))
    have next := gate_after_genus_counted rh grh (base := base) i pos fit fee (genusPrefix rh grh base N.size N pos w)
      (fun u t h => genus_reached rh grh BitCantorBudgetedTrial.execute base N.size N a pos w u t h)
    exact (Within.app Within.lam quiet (Within.yes test
      (Within.app (Within.mk (Within.literal (y := gateAfterGenus)) config) entered next))).mono (by omega)
  · rw [decide_eq_false fit] at test
    simp only [BitScreenArithmeticNativeGate.prepared,ite_eq_right fit,ret]
    rw [stamp_tree]
    exact (Within.app Within.lam quiet (Within.no test (report_pack_counted Within.arg Within.arg tape))).mono (by omega)

end BitYPrivate
