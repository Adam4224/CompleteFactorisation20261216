module

public import BitTapeDFSUniform
public import BitTapePanelBound
public import BitTapeNode

@[expose] public section

noncomputable section
namespace BitTape.Node
open NativeLiteralPrimeTest (test)
open MeasureTheory
open BitZFair (law)
open scoped ENNReal
open DFS (machine enterAt leaveAt source result Correct RunsNode)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def allowance (N : ℕ) := (N.size+2)^small_fee.choose

theorem complete {P : Engine} {N : ℕ} {xs : List Bool} {s : Store Compact.Stack Cell}
    {a : ℕ} (pr : test N=true ↔ N.Prime) (v : Panel.valid N s)
    (h : ((Panel.sample P).again .x).Exec (Panel.start N) s xs a) :
    ∃ o, Correct N o ∧ (block P).Exec (source N) (result N o) xs (a+allowance N) := by
  obtain ⟨u,rfl,safe⟩ := v
  have lt : ∀ d, u=some d → d<N := by
    intro d e
    subst u
    exact safe.2.1
  have le : u.getD 0 ≤ N := by
    cases u with
    | none => exact Nat.zero_le _
    | some d => exact (lt d rfl).le
  refine ⟨_,?_,(run h lt).mono (Nat.add_le_add_left (small_fee.choose_spec ⟨N,_,le⟩) _)⟩
  cases u with
  | none => exact pr.mp safe
  | some d => exact correct N safe

theorem trace {B : DFS.Node} {N c : ℕ} {F : Stream → ℝ≥0∞}
    (m : Measurable F)
    (h : ∀ᵐ w ∂law, ∃ o xs a, Correct N o ∧ B.Exec (source N) (result N o) xs (a+c) ∧
      Draw.Covers w 0 xs ∧ (a:ℝ≥0∞) ≤ 3*F w+3) :
    RunsNode B N (6*(∫⁻ w, F w ∂law)+↑(6+2*c)) := by
  constructor
  · filter_upwards [h] with w hw
    obtain ⟨o,xs,a,v,r,b,_⟩ := hw
    exact ⟨o,_,_,v,r.paid 0 w b⟩
  · calc
      _ ≤ ∫⁻ w, 6*F w+↑(6+2*c) ∂law := by
        apply lintegral_mono_ae
        filter_upwards [h] with w hw
        obtain ⟨o,xs,a,_,r,b,t⟩ := hw
        refine (r.paid 0 w b).duration.trans ?_
        push_cast
        calc
          _ ≤ 2*((3*F w+3)+c) := by gcongr
          _ = _ := by ring
      _ = _ := by
        rw [lintegral_add_left (show Measurable (fun w => 6*F w) from measurable_const.mul m),lintegral_const_mul _ m,
          lintegral_const,measure_univ,mul_one]

def attempts (P : Engine) (N : ℕ) :=
  (Restart.repeated (Panel.sample P) .flag (Panel.start N)).expected
    (Restart.initial (Panel.sample P) (Panel.start N))

theorem splitter (P : Engine) {N : ℕ} (pos : 0<N) (pr : test N=true ↔ N.Prime)
    (fin : attempts P N ≠ ∞) :
    RunsNode (block P) N (6*attempts P N+↑(6+2*allowance N)) := by
  apply trace (Machine.elapsed_measurable _ _)
  filter_upwards [(Panel.bound P pos).ae fin] with w hw
  obtain ⟨s,xs,a,v,g,c,t⟩ := hw
  obtain ⟨o,j,r⟩ := complete pr v g
  exact ⟨o,xs,a,j,r,c,t⟩

end BitTape.Node
#print axioms BitTape.Node.splitter
