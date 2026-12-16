module

public import BitYScreenReportPrice

@[expose] public section

/-! A single fixed body and an input-uniform exponent. Only the
bound uses a choice of exponent. The body is explicit syntax and
takes the fast flag, N, the two cutoffs, the cofactor and a finite
tape through its input register. -/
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

def estimate (d : ℕ) : ReportFee := fun q N b y a =>
  reportWidth N b y a ^ d * (reportScale q b y + 1)

theorem has_bound : ∃ d, ReportSpec body (estimate d) := by
  by_cases valid : RiemannHypothesis ∧ CharacterAbel.GRH
  · obtain ⟨rh,grh⟩ := valid
    obtain ⟨A,e,genus⟩ := genus_counted rh grh
    obtain ⟨m,fast⟩ := native_fast_fee
    obtain ⟨d,poly⟩ := Args.poly A e m
    refine ⟨d,?_⟩
    intro rh' grh' q N base target a bits ρ
    let s : Args := ⟨q,N,base,target,a⟩
    have large : s.total A e m * (reportScale q base target+1) ≤ estimate d q N base target a :=
      Nat.mul_le_mul_right _ (poly s)
    by_cases fit : 0<a ∧ a≤N^3
    · have t : 0<s.L := by
        have h : 0<N := Nat.pos_of_ne_zero (fun z => by subst N; simp at fit; omega)
        exact Nat.size_pos.mpr h
      have g : Applies rh grh N s.cutoff a (s.gfee A e) fit.1 bits :=
        genus s.cutoff N.size (N^3) a fit.1 bits (.pair runGenus .nil)
      have f : FastFee (N^3) target N.size (s.ffee m) := fast (N^3) target N.size
      obtain ⟨v,w,l⟩ := inside_run (base:=base) rh grh q fit g f ρ
      exact ⟨v,w.mono ((s.bound A e m t).trans large),l⟩
    · obtain ⟨v,w,l⟩ := outside rh grh q N base target a bits ρ fit
      exact ⟨v,w.mono ((s.outside_bound A e m).trans large),l⟩
  · exact ⟨0,fun rh grh => False.elim (valid ⟨rh,grh⟩)⟩

def fee : ReportFee := estimate (Classical.choose has_bound)

theorem spec : ReportSpec body fee := Classical.choose_spec has_bound

theorem price : ReportPrice fee :=
  ⟨Classical.choose has_bound,fun _ _ _ _ _ => le_rfl⟩

end BitYScreenReport
#print axioms BitYScreenReport.spec
#print axioms BitYScreenReport.price
