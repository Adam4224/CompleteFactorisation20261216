module

public import BitYFlagAcceptRate
public import BitPrivateChildrenInput
public import BitYArithmeticIntDiv

@[expose] public section

/-! Compute the exponent of the requested label in one scan of the
report. The query is captured once and the addition is strict. -/
noncomputable section
namespace BitYFlagGates
open BitXCode BitYCost BitYPre BitYPrivate
open BitXCode (index)
open BitPrivateChildrenInput (needed)
open MainInternalRecognizedSearch (ledgerExponent)
open SmallPart (Factors)
open BitYBackend (Rate Cost)
open BitYSparse (GoodReport FactorRoom)
open FifthPrintedGateWiring (Report)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {N i j k b q : ℕ} {fs : Factors} {ρ x y z t : T} {bad : ℤ}

def ledgerBody : T :=
  let p := T.fst (.fst .arg)
  let e := T.snd (.fst .arg)
  let term := T.branch (.app (.app eqCode p) .outer) (.literal (num 0)) e
  .branch .arg (.literal (num 0)) (.app (.app addCode term) (.app .self (.snd .arg)))

def ledgerWork (q : ℕ) : Factors → ℕ
  | [] => 5
  | (p,e)::xs => ledgerWork q xs + 76*p.size + 15*e.size +
      64*(ledgerExponent q xs).size + 180

theorem ledger_eq (p e q : ℕ) (fs : Factors) :
    ledgerExponent q ((p,e)::fs) = (if p=q then e else 0)+ledgerExponent q fs := by
  simp only [ledgerExponent,List.map_cons,List.sum_cons]

theorem ledger_run (q : ℕ) (fs : Factors) :
    Within ledgerBody (.pair (factorsTree fs) (.pair ledgerBody (num q)))
      (num (ledgerExponent q fs)) (ledgerWork q fs) := by
  induction fs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by change 4≤5; decide)
  | cons pe tail ih =>
    obtain ⟨p,e⟩ := pe
    let env := T.pair (factorsTree ((p,e)::tail)) (.pair ledgerBody (num q))
    have a : Within .arg env (.pair (.pair (num p) (num e)) (factorsTree tail)) 2 := Within.arg
    have u : Within .outer env (num q) 3 := Within.outer
    have c := bool_branch (eq_apply a.left.left u) (Within.literal (y:=num 0)) a.left.right
    have d : (if decide (p=q) then num e else num 0)=num (if p=q then e else 0) := by
      by_cases eq : p=q <;> simp [eq]
    rw [d] at c
    have t := add_apply c (Within.app Within.self a.right ih)
    have v : (if p=q then e else 0).size≤e.size := by split <;> simp
    have m := min_le_left p.size q.size
    rw [ledger_eq,ledgerWork]
    exact (Within.yes a t).mono (by omega)

theorem ledger_bound (q : ℕ) (ok : FactorRoom b fs) :
    ledgerExponent q fs ≤ fs.length*b ∧
      ledgerWork q fs ≤ 5 + fs.length*(91*b+64*(b*b)+180) := by
  induction fs with
  | nil => exact ⟨Nat.zero_le _,Nat.le_add_right _ _⟩
  | cons pe tail ih =>
    obtain ⟨p,e⟩ := pe
    have label := ok.label List.mem_cons_self
    have w : p.size≤b := label.1
    have x : e≤b := label.2.1
    have xe : e.size≤b := (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=e))).trans x
    have cert : FactorRoom b tail := by
      refine ⟨fun z hz=>ok.1 z (List.mem_cons_of_mem _ hz),?_⟩
      have pos : 0<p^e := Nat.pow_pos (ok.1 _ List.mem_cons_self).1.pos
      exact (Nat.le_mul_of_pos_left _ pos).trans_lt ok.2
    obtain ⟨a,c⟩ := ih cert
    have u := a.trans (Nat.mul_le_mul_right _ cert.length)
    have z := (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=ledgerExponent q tail))).trans u
    rw [ledger_eq,ledgerWork,List.length_cons,Nat.succ_mul tail.length b,Nat.succ_mul tail.length _]
    constructor
    · split <;> omega
    · omega

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.ledger_bound
