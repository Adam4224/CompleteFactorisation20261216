module

public import BitTapePrivateForestSource
public import BitTapeScreenReportCode
import all BitYPrivateGateRate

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
set_option maxHeartbeats 500000
set_option maxRecDepth 800


variable {G F : Draw.Block Port} {g f : ℕ}
variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

theorem genus_exec (ok : GenusLaw G g) (q : Bool) (x : Job) (live : 0<x.L)
    (pos : 0<x.a) (fit : x.a≤x.cap) {w t : List Bool} {u : Tree x.a}
    (h : SmallFactorStreamedWalk.execute rh grh x.base x.L x.cap x.a pos w=some (u,t)) :
    shape u ∧ ∃ z, w=z++t ∧ (genusRun G).Exec (state (request q x) true) (state (routed q x u) q)
      z (gExtra x+gFee g x) := by
  obtain ⟨z,eq,p⟩ := ok rh grh x live pos fit h
  have seen := genus_reached rh grh execute x.base x.L x.cap x.a pos w u t
    (by rw [BitScreenArithmeticGenusPrefix.run_agrees rh grh execute (exact_trial rh grh)];exact h)
  have sound := reached seen
  refine ⟨sound,z,eq,?_⟩
  have r₁ := req_width q x
  have r₂ := gArg_width x
  have r₃ := mid_width q x sound
  have r₄ : width (routed q x u) ≤ middleRoom x := by
    unfold routed
    split
    · exact mid_width true x sound
    · exact (width_reached sound).trans (by unfold middleRoom;omega)
  have seed := Elliptic.fire (gen_call q x) (show _≤2*dataRoom x+64 by omega)
  have step := keep_exec (seed.draw.seq p)
  have branch := Elliptic.fire (route_call q x u) (show _≤2*middleRoom x+20 by omega)
  have run := step.seq branch.draw
  rw [List.nil_append,List.append_nil] at run
  exact run.mono (by unfold gExtra genWork routeWork keepCost;omega)

theorem fast_exec (ok : FastLaw F f) (x : Job) (live : 0<x.L) (fit : x.a≤x.cap)
    (u : Tree x.a) (hu : shape u) {w t : List Bool} {v : Tree (residual x u)}
    (h : BitScreenArithmeticGate.walkInput rh grh test x.B x.target x.L x.cap (residual x u)
      (residualPositive x.base u) w=some (v,t)) :
    shape (mergeTree x.base u v) ∧ ∃ z, w=z++t ∧ (fastRun F).Exec (state (middle true x u) true)
      (state (smallTree (mergeTree x.base u v)) false) z (fExtra x+fFee f x) := by
  have sub := residual_le x u
  have fit' := sub.trans fit
  obtain ⟨z,e,p⟩ := ok rh grh x live (residual x u) (residualPositive x.base u) fit' (z:=v) (w:=w) (t:=t) h
  have reached := fast_reached rh grh test x.B x.target x.L x.cap (residual x u) (residualPositive x.base u) w v t h
  have sound : shape (mergeTree x.base u v) := BitYScreen.cheap_merged x.base u reached
  refine ⟨sound,z,e,?_⟩
  have m := mid_width true x hu
  have r := fArg_width x _ fit'
  have v₁ := width_child reached sub
  have v₂ := width_reached sound
  have seed := Elliptic.fire (fast_call x u hu)
    (show _ ≤ middleRoom x+dataRoom x+(reads x.a+100) by omega)
  have step := keep_exec (seed.draw.seq p)
  have stop := Elliptic.fire (join_call x u hu v)
    (show _ ≤ middleRoom x+treeRoom x.a+1+treeRoom x.a+joinCost x.a by rw [TreeIO.pair_width];omega)
  have run := step.seq stop.draw
  rw [List.nil_append,List.append_nil] at run
  exact run.mono (by unfold fExtra fastWork joinWork keepCost;omega)

def readGate (q : Bool) (x : Job) (pos : 0<x.a) :=
  if q then BitScreenArithmeticGate.combinedInput rh grh test x.cap x.B x.base x.target x.L x.a pos
  else SmallFactorStreamedWalk.execute rh grh x.base x.L x.cap x.a pos

def extra (x : Job) := gExtra x+fExtra x+4
def gateAllowance (g f : ℕ) (q : Bool) (x : Job) :=
  extra x+gFee g x+(if q then fFee f x else 0)


open BitYFeasible
open BitYPrivate
open BitTape.Elliptic (fee_small)
open private extract_unit_small pack_unit_small small_potential from BitYPrivateGateRate
set_option maxHeartbeats 500000

theorem reads_small {S : Type} {w a : S → ℕ} (h : Small w (fun s => (a s).size)) :
    Small w (fun s => reads (a s)) :=
  ((((Small.const 3).mul h).add (small_potential h)).add (.const 2)).mul (extract_unit_small h)

theorem trees_small {S : Type} {w a : S → ℕ} (h : Small w (fun s => (a s).size)) :
    Small w (fun s => treeRoom (a s)) := by
  have vol := (((Small.const 3).mul h).add (small_potential h)).add (.const 2)
  exact (((Small.const 64).mul (h.add (.const 1))).mul vol).add (reads_small h)

theorem extra_small : Small size extra := by
  have ct (n : ℕ) : Small size (fun _ => n) := .const n
  have h : Small size (fun s => s.a.size) := Small.scale.mono (fun _ => by unfold size;omega)
  have d : Small size dataRoom := (ct 80).mul (Small.scale.add (ct 1))
  have t := trees_small h
  have mid := (d.add t).add (ct 1)
  have gen := fee_small genCode (((ct 2).mul d).add (ct 64))
  have route := fee_small routeCode (((ct 2).mul mid).add (ct 20))
  have fast := fee_small fastCode ((mid.add d).add ((reads_small h).add (ct 100)))
  have merged := ((reads_small h).add ((h.add (ct 1)).mul (pack_unit_small h))).add (ct 520)
  have join := fee_small joinCode ((((mid.add t).add (ct 1)).add t).add merged)
  have keep (q : Job → ℕ) (cap : Small size q) := (((ct 5).mul cap).add (ct 14))
  have g : Small size gExtra := (((keep _ d).add (gen.add (ct 1))).add (ct 1)).add route
  have f : Small size fExtra := (((keep _ mid).add (fast.add (ct 1))).add (ct 1)).add join
  exact (g.add f).add (ct 4)

def gateCost (d : ℕ) (q : Bool) (x : Job) := (size x+2)^d * scale q x

private theorem price_calc (x y z g f : ℕ) (q : Bool) :
    x + y * (g+1) + (if q then z * (f+1) else 0) ≤ (x+y+z) * (g+(if q then f else 0)+1) := by
  cases q <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> nlinarith

theorem gate_poly (g f : ℕ) : ∃ d : ℕ, ∀ q x, gateAllowance g f q x ≤ gateCost d q x := by
  have s : Small size (fun x => size x+2) := Small.scale.add (.const 2)
  obtain ⟨d,bound⟩ := (extra_small.add (s.pow g)).add (s.pow f)
  refine ⟨d,fun q x => ?_⟩
  unfold gateCost
  apply Nat.le_trans _ (Nat.mul_le_mul_right (scale q x) (bound x))
  exact price_calc (extra x) ((size x+2)^g) ((size x+2)^f) (genus x.base) (elliptic x.target) q

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.gate_poly
