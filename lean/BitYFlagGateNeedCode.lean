module

public import BitYFlagGateLedger

@[expose] public section

/-! A direct implementation of the child predicate. Test signed residue
for non-zero and parity of the requested label's total exponent. -/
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

open BitYArithmetic (intDivCost divCost divCost_le)

def nonzero : T :=
  .branch (.fst .arg)
    (.branch (.snd .arg) (.literal (.bit false)) (.literal (.bit true)))
    (.literal (.bit true))

theorem nonzero_run (ρ : T) (n : ℤ) :
    Within nonzero (.pair (integer n) (.pair nonzero ρ)) (.bit (decide (n≠0))) 9 := by
  cases n with
  | negSucc a =>
    exact (Within.yes Within.arg.left Within.literal).mono (by decide)
  | ofNat a =>
    cases a with
    | zero => exact Within.no Within.arg.left (Within.no Within.arg.right Within.literal)
    | succ a =>
      have e : decide (Int.ofNat (a+1) ≠ 0) = true := by simp; omega
      rw [e]
      exact Within.no Within.arg.left (Within.positive Within.arg.right (Nat.succ_pos a) Within.literal)

noncomputable def needBody : T :=
  let m := T.app (.app intModCode (index 2)) (.mk (.literal (.bit false)) (index 0))
  let test := T.app (.lam nonzero) m
  let sum := T.app (.mk (.literal ledgerBody) (index 0)) (index 1)
  let rem := T.app (.app modCode sum) (.literal (num 2))
  let odd := T.app (.app eqCode rem) (.literal (num 1))
  .app (.app YPrograms.code.Bool.and test) odd

noncomputable def needCode := T.lam (.lam (.lam needBody))

def needWork (bad : ℤ) (fs : Factors) (q : ℕ) :=
  intDivCost bad.natAbs.size q.size + ledgerWork q fs +
    divCost (ledgerExponent q fs) 2 + 400

theorem need_body (ρ : T) (bad : ℤ) (fs : Factors) (q : ℕ) :
    let env := T.pair (num q) (.pair needBody (.pair (factorsTree fs)
      (.pair (.lam needBody) (.pair (integer bad) (.pair (.lam (.lam needBody)) ρ)))))
    Within needBody env (.bit (needed bad fs q)) (needWork bad fs q) := by
  intro env
  have a := indexed 0 (ρ:=env) (x:=num q) rfl
  have b := indexed 1 (ρ:=env) (x:=factorsTree fs) rfl
  have c := indexed 2 (ρ:=env) (x:=integer bad) rfl
  have d : Within (.mk (.literal (.bit false)) (index 0)) env (integer (q:ℤ)) 4 :=
    Within.mk Within.literal a
  have m : Within (.app (.app intModCode (index 2)) (.mk (.literal (.bit false)) (index 0)))
      env (integer (bad % (q:ℤ))) (10+intDivCost bad.natAbs.size q.size) := by
    obtain ⟨i,h,u⟩ := c
    obtain ⟨j,l,v⟩ := d
    obtain ⟨_,le,w⟩ := BitYArithmetic.intMod_counted u v
    change _ ≤ i+j+intDivCost bad.natAbs.size q.size at le
    exact ⟨_,by omega,w⟩
  have test := Within.app Within.lam m (nonzero_run env _)
  have sum := Within.app (Within.mk Within.literal a) b (ledger_run q fs)
  have odd := eq_apply (mod_apply sum (Within.literal (y:=num 2))) (Within.literal (y:=num 1))
  have h := and_apply test odd
  have le := min_le_right (ledgerExponent q fs % 2).size (1:ℕ).size
  have o : (1:ℕ).size=1 := rfl
  have eq : needed bad fs q = (decide (bad % (q:ℤ) ≠ 0) && decide (ledgerExponent q fs % 2 = 1)) := by
    apply Bool.eq_iff_iff.mpr
    simp [needed]
  rw [eq]
  unfold needWork
  exact h.mono (by omega)

abbrev NeedRule := Arrow RI fun _ => Arrow RFactors fun _ => Arrow RN fun _ => RB

theorem need_rule (ρ : T) : Realizes NeedRule needed needCode ρ := by
  apply Realizes.lam
  rintro bad _ rfl
  apply Realizes.lam
  intro fs z hz
  rw [BitYFlagAccept.repr hz]
  apply Realizes.lam
  rintro q _ rfl
  exact ⟨_,(need_body ρ bad fs q).value,rfl⟩

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.need_rule
