module

public import BitYPrivateMerge
public import BitYPrivateFastPrice
public import BitYPrivateGate

@[expose] public section

/-! Route a reached base report to the native fast descent. A failed
fast read returns its absent result directly. A success reuses the
extracted list when constructing the exact stamped report. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallPart (Tree extract)
open MainPrivateScreenReports (Report)
open FastEllipticMergedReport (mergeTree residualPositive residualDvd)
open BitCantorPaidTreeBound (potential)
open BitYArithmetic (testBody)
open LatePrivateReports (neutral stamp)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def reportTape {N : ℕ} {i : Fin 5} {a : ℕ} : Option (Report N i a × List Bool) → T
  | none => .nil
  | some (r,w) => .pair (.pair (.pair (smallTree r.base) (.pair (smallTree r.fast) .nil)) (.bits w)) .nil

theorem report_tape_rel {N : ℕ} {i : Fin 5} {a : ℕ} (r : Option (Report N i a × List Bool)) :
    GateOutput N i a r (reportTape r) := by
  cases r with
  | none => rfl
  | some answer =>
    obtain ⟨r,w⟩ := answer
    exact ⟨_,rfl,_,_,rfl,⟨rfl,rfl,trivial⟩,bool_bits w⟩

def reportPack (b t w : T) : T := walkPack (.mk b (.mk t (.literal .nil))) w

theorem report_pack_counted {b t w ρ : T} {B R : T} {tail : List Bool} {x y z : ℕ}
    (base : Within b ρ B x) (fast : Within t ρ R y) (tape : Within w ρ (.bits tail) z) :
    Within (reportPack b t w) ρ (.pair (.pair (.pair B (.pair R .nil)) (.bits tail)) .nil) (x+y+z+10) :=
  (walkPack_counted (Within.mk base (Within.mk fast Within.literal)) tape).mono (by omega)

theorem stamp_tree {N : ℕ} (i : Fin 5) {a : ℕ} (pos : 0<a) (t : Tree a) (w : List Bool) :
    reportTape (some (stamp N i pos t,w)) =
      .pair (.pair (.pair (smallTree (neutral a pos)) (.pair (smallTree t) .nil)) (.bits w)) .nil := by
  simp only [reportTape,stamp,smallTree_cast]

def emitScreen : T :=
  reportPack (.snd (.snd (.snd .outer))) .arg (.snd (.fst (.fst .outer)))

def gateAfterFast : T :=
  let run := T.fst .arg
  let values := T.fst .outer
  let join := T.app (.lam mergeBody) (.mk values (.fst run))
  .branch .arg (.literal .nil) (.app (.lam emitScreen) join)

theorem gate_after_fast_counted {N : ℕ} (i : Fin 5) {a base : ℕ} (pos : 0<a)
    (u : Tree a) (fast : Option (Tree (extract base u).2 × List Bool)) :
    Within gateAfterFast (.pair (treeTape fast) (.pair gateAfterFast (.pair (reportPair base u) (smallTree (neutral a pos)))))
      (reportTape (fast.map (fun (v,w) => (stamp N i pos (mergeTree base u v),w))))
      ((a.size+1)*packUnit a.size+520) := by
  cases fast with
  | none => exact (Within.no Within.arg Within.literal).mono (by omega)
  | some p =>
    obtain ⟨v,w⟩ := p
    let env := T.pair (treeTape (some (v,w))) (.pair gateAfterFast (.pair (reportPair base u) (smallTree (neutral a pos))))
    have arg : Within .arg env (treeTape (some (v,w))) 2 := Within.arg
    have data : Within (.fst .outer) env (reportPair base u) 4 := Within.outer.left
    have work := Within.app Within.lam (Within.mk data arg.left.left) (merge_counted u v (.pair mergeBody env))
    let afterward := T.pair (smallTree (mergeTree base u v)) (.pair emitScreen env)
    have quiet : Within (.snd (.snd (.snd .outer))) afterward (smallTree (neutral a pos)) 6 :=
      Within.outer.right.right.right
    have tail : Within (.snd (.fst (.fst .outer))) afterward (.bits w) 6 := Within.outer.left.left.right
    change Within gateAfterFast env (reportTape (some (stamp N i pos (mergeTree base u v),w))) _
    rw [stamp_tree]
    exact (Within.yes arg (Within.app Within.lam work (report_pack_counted quiet Within.arg tail))).mono (by omega)

def literalPrimeClosure : T := .pair (testBody NativeLiteralPrimeTest.constant) .nil

def gateTailParams (N y L : ℕ) {a : ℕ} (pos : 0<a) (w : List Bool) : T :=
  .pair (num N) (.pair (num y) (.pair (num L) (.pair (smallTree (neutral a pos)) (.bits w))))

abbrev FastFee (N y L F : ℕ) := ∀ b≤N,
  fastNodePrice ⟨b,y,L,L⟩ (nativeCap (FastEllipticSchedule.width y+1))+walkWork b N+300≤F

def gateAfterExtract : T :=
  let N := T.fst .outer
  let y := T.fst (.snd .outer)
  let L := T.fst (.snd (.snd .outer))
  let keep := T.fst (.snd (.snd (.snd .outer)))
  let tape := T.snd (.snd (.snd (.snd .outer)))
  let cfg := T.mk (.literal fastNode) (.mk L (.literal literalPrimeClosure))
  let closure := T.mk (.literal treeKernel) (.mk y (.mk L cfg))
  let run := T.app closure (.mk N (.mk (.snd .arg) tape))
  .app (.mk (.literal gateAfterFast) (.mk .arg keep)) run

def fastTail (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N y L : ℕ)
    {a : ℕ} (base : ℕ) (u : Tree a) (w : List Bool) :=
  BitScreenArithmeticGate.walkInput rh grh NativeLiteralPrimeTest.test L y L N
    (extract base u).2 (residualPositive base u) w

theorem gate_after_extract_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N a base y L F : ℕ} (i : Fin 5) (pos : 0<a) (ha : a≤N) (fee : FastFee N y L F)
    (u : Tree a) (t : List Bool) :
    Within gateAfterExtract (.pair (reportPair base u) (.pair gateAfterExtract (gateTailParams N y L pos t)))
      (reportTape ((fastTail rh grh N y L base u t).map (fun (v,w) => (stamp N i pos (mergeTree base u v),w))))
      (potential (extract base u).2*F+(a.size+1)*packUnit a.size+650) := by
  let env := T.pair (reportPair base u) (.pair gateAfterExtract (gateTailParams N y L pos t))
  have arg : Within .arg env (reportPair base u) 2 := Within.arg
  have n : Within (.fst .outer) env (num N) 4 := Within.outer.left
  have cut : Within (.fst (.snd .outer)) env (num y) 5 := Within.outer.right.left
  have conf : Within (.fst (.snd (.snd .outer))) env (num L) 6 := Within.outer.right.right.left
  have neutralRep : Within (.fst (.snd (.snd (.snd .outer)))) env (smallTree (neutral a pos)) 7 :=
    Within.outer.right.right.right.left
  have read : Within (.snd (.snd (.snd (.snd .outer)))) env (.bits t) 7 := Within.outer.right.right.right.right
  have cap : (extract base u).2≤N := (Nat.le_of_dvd pos (residualDvd base u)).trans ha
  have tests (r : ℕ) (ok : r≤FastEllipticSchedule.width y+1) := native_call ok .nil
  have eval := fast_walk_counted rh grh NativeLiteralPrimeTest.test literalPrimeClosure
    L y L tests fee N (extract base u).2 le_rfl cap (residualPositive base u) t
  have cfg := Within.mk (Within.literal (y := fastNode)) (Within.mk conf (Within.literal (y := literalPrimeClosure)))
  have loop := Within.mk (Within.literal (y := treeKernel)) (Within.mk cut (Within.mk conf cfg))
  have fast := Within.app loop (Within.mk n (Within.mk arg.right read)) eval
  have out := Within.app (Within.mk (Within.literal (y := gateAfterFast)) (Within.mk arg neutralRep))
    fast (gate_after_fast_counted (N := N) i pos u (fastTail rh grh N y L base u t))
  exact out.mono (by omega)

end BitYPrivate
