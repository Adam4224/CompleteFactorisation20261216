module

public import BitYScreenReportCode

@[expose] public section

/-! In-range fees for the two readers. The combined reader has
the same first-call bound with the genus cutoff switched to base,
then a charge for the fast residual walk. -/
noncomputable section
namespace BitYScreenReport
open BitXCode BitYCost BitYPre
open BitYPrivate hiding RReport
open BitYPublic (RRead)
open BitYSource (RReport read reportInput ReportFee ReportSpec reportScale reportWidth ReportPrice)
open BitYScreen (Cheap cheap_merged)
open SmallPart (Tree extract)
open BitCantorPaidTreeBound (potential)
open BitPrivateReportInput (rational combined emit)
open FifthPrintedGateWiring (Report)
open LatePrivateReports (neutral stamp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
variable {N base target a L W G F : ℕ} {bits : List Bool} {ρ x y z : T} {i j k : ℕ}
open BitYArithmetic (powCost)
open BitCantorBudgetedTrial (execute)

def overhead (N a : ℕ) :=
  4*common N+100*a.size+projectFee a+potential a*extractUnit a.size+(a.size+1)*packUnit a.size+2000

def charge (q : Bool) (N a G F : ℕ) : ℕ :=
  G + (if q then potential (N^3)*F else 0) + overhead N a

def Applies (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N y a G : ℕ) (pos : 0<a)
    (bits : List Bool) :=
  Within runGenus (.pair (runInput y N.size (N^3) a bits) (.pair runGenus .nil))
    (treeTape (genusPrefix rh grh y N.size (N^3) pos bits)) G

theorem slow_run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (base : ℕ) (fit : 0<a ∧ a≤N^3) (genus : Applies rh grh N target a G fit.1 bits) (ρ : T) :
    ∃ v, Within slow (env false N base target a bits ρ) v (G+common N+projectFee a+100) ∧
      RRead RReport (read rh grh false N base target a bits) v := by
  have b := genus_run (q:=false) (base:=base) (ρ:=ρ) input_target genus
  obtain ⟨v,h,l⟩ := after_simple rh grh (N^3) target N.size fit.1 bits
  have y := input_target (q:=false) (N:=N) (base:=base) (target:=target) (a:=a) (bits:=bits) (ρ:=ρ)
  refine ⟨v,(Within.app (Within.mk (Within.literal (y:=simple)) y) b h).mono (by omega),?_⟩
  simpa only [BitYSource.read,Bool.false_eq_true,ite_false,BitPrivateReportInput.rational,dite_eq_left fit,genusPrefix] using l

theorem fast_run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fit : 0<a ∧ a≤N^3) (genus : Applies rh grh N base a G fit.1 bits)
    (fee : FastFee (N^3) target N.size F) (ρ : T) :
    ∃ v, Within fast (env true N base target a bits ρ) v
      (G+2*common N+gateExtra (N^3) a F+projectFee a+100) ∧
      RRead RReport (read rh grh true N base target a bits) v := by
  have b := genus_run (q:=true) (target:=target) (ρ:=ρ) input_base genus
  have c := setup_run (q:=true) (base:=base) (target:=target) (bits:=bits) (ρ:=ρ) (N:=N) fit.1
  have after := gate_after_genus_counted rh grh (base:=base) 0 fit.1 fit.2 fee
    (genusPrefix rh grh base N.size (N^3) fit.1 bits)
    (fun u t h => genus_reached rh grh execute base N.size (N^3) a fit.1 bits u t h)
  have z := Within.app (Within.mk (Within.literal (y:=gateAfterGenus)) c) b after
  obtain ⟨v,h,l⟩ := after_gate rh grh (N^3) base target N.size fit.1 bits
  have y := input_target (q:=true) (N:=N) (base:=base) (target:=target) (a:=a) (bits:=bits) (ρ:=ρ)
  refine ⟨v,(Within.app (Within.mk (Within.literal (y:=merged)) y) z h).mono (by omega),?_⟩
  simpa only [BitYSource.read,ite_true,BitPrivateReportInput.combined,dite_eq_left fit,genusPrefix] using l

theorem outside (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (q : Bool) (N base target a : ℕ) (bits : List Bool) (ρ : T) (bad : ¬(0<a ∧ a≤N^3)) :
    ∃ v, Within body (env q N base target a bits ρ) v (overhead N a) ∧
      RRead RReport (read rh grh q N base target a bits) v := by
  obtain ⟨v,h,l⟩ := quiet_run q N base target a bits ρ
  refine ⟨v,?_,?_⟩
  · have x := input_value (q:=q) (N:=N) (base:=base) (target:=target) (a:=a) (bits:=bits) (ρ:=ρ)
    by_cases z : a=0
    · subst a
      exact (Within.no x h).mono (by unfold overhead; omega)
    · have y := le_apply x input_cap
      rw [decide_eq_false (show ¬a≤N^3 by omega)] at y
      have := min_le_left a.size (N^3).size
      exact (Within.positive x (by omega) (Within.no y h)).mono (by unfold overhead common; omega)
  · cases q <;> simpa only [BitYSource.read,Bool.false_eq_true,ite_false,ite_true,BitPrivateReportInput.rational,BitPrivateReportInput.combined,dite_eq_right bad,
      SmallFactorStreamedTrials.ret] using l

theorem inside_run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (q : Bool) (fit : 0<a ∧ a≤N^3) (genus : Applies rh grh N (if q then base else target) a G fit.1 bits)
    (fee : FastFee (N^3) target N.size F) (ρ : T) :
    ∃ v, Within body (env q N base target a bits ρ) v (charge q N a G F) ∧
      RRead RReport (read rh grh q N base target a bits) v := by
  have x := input_value (q:=q) (N:=N) (base:=base) (target:=target) (a:=a) (bits:=bits) (ρ:=ρ)
  have y := le_apply x input_cap
  rw [decide_eq_true fit.2] at y
  have := min_le_left a.size (N^3).size
  have test : Within T.arg.fst (env q N base target a bits ρ) (.bit q) 3 := Within.arg.left
  cases q with
  | false =>
    obtain ⟨v,w,l⟩ := slow_run (target:=target) rh grh base fit genus ρ
    exact ⟨v,(Within.positive x fit.1 (Within.yes y (Within.no test w))).mono
      (by simp only [charge,Bool.false_eq_true,ite_false]; unfold overhead common; omega),l⟩
  | true =>
    obtain ⟨v,w,l⟩ := fast_run (base:=base) rh grh fit genus fee ρ
    exact ⟨v,(Within.positive x fit.1 (Within.yes y (Within.yes test w))).mono
      (by simp only [charge,ite_true]; unfold overhead common gateExtra; omega),l⟩

end BitYScreenReport
#print axioms BitYScreenReport.inside_run
#print axioms BitYScreenReport.outside
