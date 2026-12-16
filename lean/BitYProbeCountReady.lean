module

public import BitYProbeCountReport
public import BitYProbeCountProgram
public import BitYProbePoly

@[expose] public section

/-! The field program receives this exact report closure, including its
captured parameters. The cost is uniform in all reader calls and in
the untouched suffix of the input. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYProbe
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers)
open BitIntegerProbeCursor (Exact)
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

theorem evaluation_unique {c e x y : T} (h : Eval c e x) (j : Eval c e y) : x=y := by
  induction h generalizing y with
  | literal => cases j; rfl
  | env => cases j; rfl
  | lam => cases j; rfl
  | fst h ih => cases j with | fst t => exact congrArg T.left (ih t)
  | snd h ih => cases j with | snd t => exact congrArg T.right (ih t)
  | mk h k ih ik => cases j with | mk t u => exact congrArg₂ T.pair (ih t) (ik u)
  | no h k ih ik =>
    cases j with
    | no _ u => exact ik u
    | yes t _ => cases ih t
  | yes h k ih ik =>
    cases j with
    | yes _ u => exact ik u
    | no t _ => cases ih t
  | app f a b ih ia ib =>
    cases j with
    | app g c d =>
      obtain ⟨rfl,rfl⟩ := T.pair.inj (ih g)
      cases ia c
      exact ib d

variable {N n w A K B : ℕ} {P : Proposal N n} {correct : Correct}
    {F : FieldIncidences.Form (n+2)} {same : F=P.form}
    {a : ProbeNumbers} {ok : Exact P w a} {r p f y ρ : T}

theorem report_exact (hy : RNumbers a y) (bits : List Bool) :
    let z := fieldEnv r N n p w A f y ρ bits
    Eval (reportTerm reportCode) z (reportClosure N n p w A f a.precision z) := by
  let z := fieldEnv r N n p w A f y ρ bits
  have h : Within pre z (num a.precision) 10 := (pre_count hy).1
  exact .app (.app (.app (.app (.app (.app (.app (.app (.app (.app .lam
    (lookup_frame 10 (num N) rfl) .lam) (lookup_frame 9 (num n) rfl) .lam)
    (lookup_frame 8 p rfl) .lam) (lookup_frame 7 (num w) rfl) .lam)
    .literal .lam) (lookup_frame 5 (num A) rfl) .lam) (lookup_frame 4 f rfl) .lam)
    .literal .lam) h.value .lam) .literal .lam

theorem receipt (hy : RNumbers a y)
    (cost : ∀ i, Call f (num i.val) (integer (F i)) K)
    (bound : ∀ i, (F i).natAbs.size ≤ B)
    {L : ℕ} (le : reportFee N n a.precision A K B (rawFee N n a.precision) ≤ L)
    (bits : List Bool) (u : T)
    (init : Within (reportTerm reportCode) (fieldEnv r N n p w A f y ρ bits) u 220) :
    ReportCalls P w correct A F same a ok u L := by
  have eq := evaluation_unique init.value (report_exact hy bits)
  subst u
  intro t code ht
  obtain ⟨z,h,valid⟩ := report_counted P w correct A F same a.precision ok.precision t
    p f code (fieldEnv r N n p w A f y ρ bits) cost bound ht
  exact ⟨z,h.mono le,valid⟩

theorem receipt_poly (C p D q : ℕ) :
    ∃ V j : ℕ, ∀ N n prec A K B : ℕ, n ≤ N.size → prec ≤ N.size^7 → A ≤ C*(N.size+1)^p →
      K ≤ D*(N.size+1)^q → B ≤ N.size →
      reportFee N n prec A K B (rawFee N n prec) ≤ V*(N.size+1)^j := by
  have sz := Poly.self Nat.size
  have prec := sz.pow 7
  have addr := (Poly.const C).mul ((sz.add (.const 1)).pow p)
  have access := (Poly.const D).mul ((sz.add (.const 1)).pow q)
  have packet := ((((sz.add sz).add prec).add (.const 2)).pow rawExponent).add (.const 39)
  have base := (((((((sz.add sz).add prec).add addr).add access).add sz).add packet).add (.const 2))
  obtain ⟨V,j,v⟩ := (base.pow reportExponent).add (.const 90)
  refine ⟨V,j,?_⟩
  intro N n t A K B hn ht ha hk hb
  apply le_trans _ (v N)
  dsimp only [reportFee,rawFee]
  gcongr

end BitYProbeCount
#print axioms BitYProbeCount.receipt
#print axioms BitYProbeCount.receipt_poly
