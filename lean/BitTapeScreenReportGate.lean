module

public import BitTapePrivateForestSource
public import BitTapeScreenReportRun

@[expose] public section

/-! Gate plumbing on two fixed local walk blocks. Genus receives
the original cofactor. Elliptic receives precisely the residual. -/
noncomputable section
namespace BitTape.ScreenReport
open BitXCode (T num smallTree)
open BitYCost (Call Within)
open BitYPrivate
open TreeIO (width state frame)
open SmallPart (Tree)
open FastEllipticMergedReport (mergeTree residualPositive)
open NativeLiteralPrimeTest (test)
open LateInternalGatePrices (genus elliptic)
open BitCantorBudgetedTrial (execute exact_trial)
open BitTape.Pair (Port)
set_option maxHeartbeats 220000
set_option maxRecDepth 1000


variable {G F : Draw.Block Port} {g f : ℕ}
variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

private theorem cold_allowance (a b c : ℕ) : a+b+1+1 ≤ a+c+4+b+0 := by omega
private theorem hot_allowance (a b c d : ℕ) : a+b+1+(c+d+3) ≤ a+c+4+b+d := by omega

private theorem bypass {P Q : Draw.Block Port} {v u : T} {z : List Bool} {a b : ℕ}
    (c : ℕ) (p : P.Exec (state v true) (state u false) z (a+b)) :
    (P.seq (optional Q)).Exec (state v true) (state u false) z (a+c+4+b+0) := by
  have t := p.seq (skipped Q u)
  rw [List.append_nil] at t
  exact t.mono (cold_allowance a b c)

private theorem continueWith {P Q : Draw.Block Port} {v u t : T} {z z' : List Bool} {a b c d : ℕ}
    (p : P.Exec (state v true) (state t true) z (a+b))
    (q : Q.Exec (state t true) (state u false) z' (c+d)) :
    (P.seq (optional Q)).Exec (state v true) (state u false) (z++z') (a+c+4+b+d) :=
  (p.seq (run q)).mono (hot_allowance a b c d)

private theorem split_input (x : Job) (pos : 0<x.a) {w t : List Bool} {u : Tree x.a}
    (h : BitScreenArithmeticGate.combinedInput rh grh test x.cap x.B x.base x.target x.L x.a pos w =
      some (u,t)) :
    ∃ (a : Tree x.a) (v : Tree (residual x a)) (r : List Bool),
      SmallFactorStreamedWalk.execute rh grh x.base x.L x.cap x.a pos w=some (a,r) ∧
      BitScreenArithmeticGate.walkInput rh grh test x.B x.target x.L x.cap (residual x a)
      (residualPositive x.base a) r=some (v,t) ∧ u=mergeTree x.base a v := by
  unfold BitScreenArithmeticGate.combinedInput at h
  obtain ⟨a,r,ha,hb⟩ := Private.Forest.then_some h
  change SmallFactorStreamedTrials.transform
    (BitScreenArithmeticGate.walkInput rh grh test x.B x.target x.L x.cap (residual x a)
      (residualPositive x.base a)) (mergeTree x.base a) r = some (u,t) at hb
  obtain ⟨v,hv,eq⟩ := Private.Forest.map_some hb
  exact ⟨a,v,r,ha,hv,eq⟩

theorem gate_run (pg : GenusLaw G g) (pf : FastLaw F f) (q : Bool) (x : Job)
    (live : 0<x.L) (pos : 0<x.a) (fit : x.a≤x.cap) {w t : List Bool} {u : Tree x.a}
    (h : readGate rh grh q x pos w=some (u,t)) :
    shape u ∧ ∃ z, w=z++t ∧ (gateWith G F).Exec (state (request q x) true)
      (state (smallTree u) false) z (gateAllowance g f q x) := by
  cases q with
  | false =>
    rw [readGate,if_neg (by decide : false ≠ true)] at h
    have a := genus_exec rh grh pg false x live pos fit (w:=w) (t:=t) (u:=u) h
    obtain ⟨sound,z,e,p⟩ := a
    simp only [routed,Bool.false_eq_true,ite_false] at p
    have r := bypass (Q:=fastRun F) (fExtra x) p
    simp only [gateWith,gateAllowance,extra,Bool.false_eq_true,ite_false]
    exact ⟨sound,z,e,r⟩
  | true =>
    rw [readGate,if_pos (rfl : true=true)] at h
    obtain ⟨a,v,r,ha,hv,eq⟩ := split_input rh grh x pos (u:=u) (w:=w) (t:=t) h
    subst u
    obtain ⟨hu,z,e,p⟩ := genus_exec rh grh pg true x live pos fit (w:=w) (t:=r) (u:=a) ha
    obtain ⟨hm,z',e',p'⟩ := fast_exec rh grh pf x live fit a hu (w:=r) (t:=t) (v:=v) hv
    simp only [routed,ite_true] at p
    have joined := continueWith p p'
    simp only [gateWith,gateAllowance,extra,ite_true]
    exact ⟨hm,z++z',by rw [e,e',List.append_assoc],joined⟩

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.gate_run
