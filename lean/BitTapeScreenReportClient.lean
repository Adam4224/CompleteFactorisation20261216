module

public import BitTapeScreenReportGate
public import BitTapeScreenReportSource

@[expose] public section

/-! Exact public and internal readers, including out-of-range empty
reports without a draw. The cost never includes a dormant trial. -/
noncomputable section
namespace BitTape.ScreenReport
open BitYFeasible (Small)
open BitYArithmetic (powCost powStepCost size_pow)
open BitYScreenReport (Args)
open BitYSource (read reportScale)
open TreeIO (width state)
open BitTape.Elliptic (fee_small)
open BitCantorBudgetedTrial (execute exact_trial)
open BitPrivateReportInput (emit empty)
open FifthPrintedGateWiring (Report)
set_option maxRecDepth 2400
set_option maxHeartbeats 1800000

def GateSpec (P : Draw.Block Pair.Port) (d : ℕ) :=
  ∀ rh grh (q : Bool) (x : Job) (_ : 0<x.L) (pos : 0<x.a) (_ : x.a≤x.cap)
    {w t : List Bool} {a : SmallPart.Tree x.a}, readGate rh grh q x pos w=some (a,t) →
    shape a ∧ ∃ u, w=u++t ∧ P.Exec (state (request q x) true) (state (BitXCode.smallTree a) false)
      u (gateCost d q x)

theorem realize {G F : Draw.Block Pair.Port} {g f : ℕ} (pg : GenusLaw G g) (pf : FastLaw F f) :
    GateSpec (gateWith G F) (gate_poly g f).choose := by
  intro rh grh q x live pos fit w t a h
  obtain ⟨sound,u,e,p⟩ := gate_run rh grh pg pf q x live pos fit h
  exact ⟨sound,u,e,p.mono ((gate_poly g f).choose_spec q x)⟩

theorem source_small (d : ℕ) :
    Small Args.width (fun s => sourceExtra s+(size (job s)+2)^d) := by
  have c := Small.const (w:=Args.width)
  have n : Small Args.width Args.L := Small.scale.mono (by intro s;unfold Args.L Args.width;omega)
  have a : Small Args.width (fun s => s.a.size) := Small.scale.mono (by intro s; unfold Args.width; omega)
  have y : Small Args.width (fun s => s.y.size) := Small.scale.mono (by intro s; unfold Args.width; omega)
  have b : Small Args.width (fun s => s.cutoff.size) :=
    Small.scale.mono (by intro s; unfold Args.width Args.cutoff; split <;> omega)
  have cap : Small Args.width (fun s => s.h.size) :=
    (((c 3).mul n).add (c 1)).mono (fun s => size_pow s.N 3)
  have sz : Small Args.width (fun s => size (job s)) :=
    ((((cap.add n).add b).add y).add n).add a
  have z : Small Args.width (fun s => max 1 s.h.size) := (cap.add (c 1)).mono (fun s => by omega)
  have pow : Small Args.width (fun s => powStepCost (max 1 s.h.size)) :=
    ((c 2).mul (z.mul (((c 64).mul z).add (c 60)))).add (c 77)
  have cube : Small Args.width (fun s => powCost s.N 3) := ((c (Nat.size 3)).mul pow).add (c 18)
  have v := ((cube.add ((c 76).mul n)).add ((c 38).mul a)).add (c 320)
  have src : Small Args.width srcRoom := (c 8).mul (Small.scale.add (c 2))
  have check := fee_small acceptCode (((c 2).mul src).add v)
  have room := (c 80).mul (sz.add (c 1))
  have call := fee_small requestCode ((src.add room).add v)
  have res := (((((c 4).mul y).add ((c 4).mul a)).add (c 4)).mul a).add (c 1)
  have result := fee_small emitCode ((((src.add (trees_small a)).add (c 1)).add
    (res.add (c 4))).add ((reads_small a).add (c 40)))
  have q := (((c 5).mul src).add (c 14)).add (call.add (c 1))
  exact ((check.add (c 1)).add (((q.add (c 1)).add result).add (c 3))).add ((sz.add (c 2)).pow d)

theorem source_bound (d : ℕ) (s : Args) : sourceExtra s+gateCost d s.q (job s) ≤
    cost (source_small d).choose s.q s.N s.b s.y s.a := by
  have eq : scale s.q (job s)=reportScale s.q s.b s.y+1 := by
    cases s with
    | mk q N b y a => cases q <;> simp [scale,job,Args.cutoff,reportScale]
  unfold gateCost
  rw [eq]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ ((source_small d).choose_spec s))
  rw [Nat.add_mul (sourceExtra s)]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _

theorem assembled {P : Draw.Block Pair.Port} {d : ℕ} (policy : GateSpec P d)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : Args) {w t : List Bool} {r : Report}
    (h : read rh grh s.q s.N s.b s.y s.a w=some (r,t)) :
    ∃ u, w=u++t ∧ (reportBlock P).Exec (state (src s) true) (state (output r) false)
      u (sourceExtra s+gateCost d s.q (job s)) := by
  have pre := accept_exec s
  by_cases good : Inside s
  · have pos : 0<s.N := Nat.pos_of_ne_zero fun bad => by
      obtain ⟨ha,hb⟩ := good
      simp [Args.h,bad] at hb
      omega
    rw [accepted,ite_eq_left good] at pre
    rw [read_inside rh grh s good] at h
    obtain ⟨a,hit,eq⟩ := Private.Forest.map_some h
    subst r
    obtain ⟨shape,u,e,step⟩ := policy rh grh s.q (job s) (Nat.size_pos.mpr pos)
      good.1 good.2 (a:=a) (w:=w) (t:=t) hit
    have finish := inside_exec (P:=P) s (t:=a) shape step
    have full := pre.draw.seq (run finish)
    rw [List.nil_append] at full
    exact ⟨u,e,full.mono (by unfold sourceExtra;omega)⟩
  · rw [accepted,ite_eq_right good] at pre
    rw [read_outside rh grh s good] at h
    change some (empty s.a s.y,w) = some (r,t) at h
    cases h
    have full := pre.draw.seq (skipped (insideBlock P) (output (empty s.a s.y)))
    exact ⟨[],rfl,full.mono (by unfold sourceExtra;omega)⟩

theorem solve {P : Draw.Block Pair.Port} {d : ℕ} (policy : GateSpec P d) :
    All (reportBlock P) (source_small d).choose := by
  intro rh grh q N b y a w t r h
  let s := Args.mk q N b y a
  obtain ⟨u,e,p⟩ := assembled policy rh grh s (w:=w) (t:=t) (r:=r) h
  exact ⟨u,e,p.mono (source_bound d s)⟩

theorem specialize {P : Draw.Block Pair.Port} {d : ℕ} (policy : All P d) : Public P d := by
  intro rh grh fee N y a w t r h
  change BitAuxiliaryPaidDrive.cursor (BitAuxiliaryPaidReport.report rh grh fee N y a) w = some (r,t) at h
  rw [BitAuxiliaryPaidReport.report_value] at h
  have eq : read rh grh false N 0 y a=BitAuxiliaryTrialCursor.rational rh grh N y a := by
    simp only [BitYSource.read,Bool.false_eq_true,ite_false,BitPrivateReportInput.rational,
      BitAuxiliaryTrialCursor.rational,BitScreenArithmeticGenusPrefix.run_agrees rh grh execute
        (exact_trial rh grh)]
    rfl
  rw [←eq] at h
  obtain ⟨u,e,p⟩ := policy rh grh false N 0 y a h
  have same : cost d false N 0 y a = publicFee d N y a := by
    simp [cost,BitYSource.reportWidth,BitYSource.reportScale,publicFee]
  rw [same] at p
  exact ⟨u,e,p⟩

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.specialize
#print axioms BitTape.ScreenReport.solve
