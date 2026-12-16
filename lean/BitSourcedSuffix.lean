module

public import RoughSourcedSetupProbability

@[expose] public section

/-! Astra 6.2. Compose the comparisons on long suffixes for the actual
field setup and probe table. Each reached table has its own finite bound. -/
noncomputable section
namespace BitSourcedSuffix
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open MainInternalChildLoop (Outcome)
open RoughSourcedSetupProbability RoughSourcedProbeCursor RoughFieldProbeComposition
open LateOpenedFieldColumns FifthIncoming FifthIncomingNormalization LateAuxiliarySchedule
open scoped Classical
set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
variable (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
variable (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v)))
variable (pool : 0<envSize (fieldHeight k (u*v)))
variable (widths : ∀i : NativeMixedLedger.FieldSlot (u*v).size,
    NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v))
theorem padded (following : (D : LateOpenedProbePayoff.Data k (u*v) n m)→D.Probes→Reader Bool)
    (after : (D : LateOpenedProbePayoff.Data k (u*v) n m)→D.Probes→Cursor Bool)
    (fit : ∀D t,fits (following D t) (after D t)) :
    ∃B : ℕ,∀bits : List Bool,B≤bits.length →
    (reader test correct S T large jp env pool widths following).read bits =
      RoughSourcedProbeCursor.run test correct S T large jp env pool widths
        (fun D t w=>some (after D t w)) bits := by
  classical
  choose K agree using fit
  let probes (D : LateOpenedProbePayoff.Data k (u*v) n m) := RoughProbeFamilyReader.run D.P test correct
  let need (D : LateOpenedProbePayoff.Data k (u*v) n m) := (probes D).depth + leafMax (probes D)
    (fun out=>out.elim 0 (K D))
  let source := RoughFieldProbeComposition.setup (k:=k) test S T
  let bound : Outcome (u*v) (Records n m)→ℕ := fun out=>match out with
    | .row p => if h : Reached source (.row p) then need (data S T large jp env pool widths p
        (certReached test correct S T large jp env pool h)) else 0
    | _ => 0
  refine ⟨source.depth+leafMax source bound,fun bits room=>?_⟩
  rw [RoughSourcedSetupProbability.read_eq test correct S T large jp env pool widths following
    (fun D t w=>(following D t).read w) (fun _ _ _=>rfl)]
  unfold RoughSourcedProbeCursor.run RoughSourcedProbeCursor.dispatch RoughSourcedProbeCursor.dispatchReached
  split <;> try rfl
  rename_i p tail h
  have seen : source.read bits=some (.row p,tail) := (RoughSetupDataCursor.read_eq test S T bits).trans h
  have reached : Reached source (.row p) := ⟨bits,tail,seen⟩
  let D := data S T large jp env pool widths p (certReached test correct S T large jp env pool reached)
  have bb := leaf_bound source bound seen
  have cost := LiteralIntervalRetry.consumed source bits tail _ seen
  have nd : need D≤tail.length := by
    have hx : bound (.row p)=need D := by simp only [bound,dif_pos reached,D]
    rw [hx] at bb
    omega
  unfold RoughSourcedProbeCursor.probeStage
  change ((RoughProbeFamilyReader.runCursor D.P test correct tail).bind _)=
    ((RoughProbeFamilyReader.runCursor D.P test correct tail).bind _)
  rw [←RoughProbeFamilyReader.run_read]
  change ((probes D).read tail).bind _= ((probes D).read tail).bind _
  cases e : (probes D).read tail with
  | none => rfl
  | some z =>
    obtain ⟨o,rest⟩:=z
    cases o with
    | none => rfl
    | some t =>
      have sub := LiteralIntervalRetry.consumed (probes D) tail rest _ e
      have one := leaf_bound (probes D) (fun o=>o.elim 0 (K D)) e
      change K D t≤_ at one
      dsimp only [need] at nd
      exact agree D t rest (by omega)

end BitSourcedSuffix
set_option linter.hashCommand false in
#print axioms BitSourcedSuffix.padded
