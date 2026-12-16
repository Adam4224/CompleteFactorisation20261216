module

public import BitYScalarPrior
public import BitYScalarSettle
public import BitYScalarStart

@[expose] public section

noncomputable section
namespace BitYLast.Backend
open BitXCode BitYCost BitYSeedBuild
open BitXCode (index)
open BitYSetup (get)
open BitYSparseCode (idx push)
open BitYPre (add_apply mul_apply)
open BitYBackend (Rate Cost Final)
open BitYScalar (priorCharge total scalarAllowance)
open LiteralSelectedRows (absolute)
open BitPrivateInitializedSlot (raw)
open Filter
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
variable {k N : ℕ} {ρ u t ids : T}

open BitYScalar (settleCode settle_body settleEnv RScalarRows continue_final prior_charge_le)

def settlement : T :=
  ((((((((settleCode.app (index 15)).app T.nil.literal).app (index 11)).app (index 8)).app priorCode).app
    (index 1)).app (index 0)).app (index 7))

def ScalarInstalled := scalar = settlement

def scalarFactor (z : Final k N) := priorFactor (total z).size + scalarAllowance z + 250

theorem scalar_apply (z : Final k N) {a : ZMod N}
    (hit : (outcome z).1 = .row a)
    (ids : T) (hi : RL (RIndex z.call.archive) z.call.ids ids)
    (ha : RZ N a u.left)
    (args : get ρ 9 = num N ∧ get ρ 5 = num 0 ∧ get ρ 2 = num z.start ∧ RScalarRows N z.scalars (get ρ 1))
    (ht : RL RN (absolute z.call.archive z.call.ids) t) :
    ∃ w, Within settlement (push t scalar (chosen z ids ρ (outcome z).2 u)) w (scalarFactor z*(budget z+1)) := by
  let e := push t scalar (chosen z ids ρ (outcome z).2 u)
  let p := priorCharge z
  let rs := get ρ 1
  let c := settleEnv N 0 z.start p .nil (residue N a) t rs e
  have h := continue_final z a hit ht args.2.2.2 (.pair BitYScalar.continueCode c)
  have w := settle_body (ρ:=e) (nz:=.nil) h
  have n := idx 15 (num N) (env:=e) args.1
  have m := idx 11 (num 0) (env:=e) args.2.1
  have b := idx 8 (num z.start) (env:=e) args.2.2.1
  have f := idx 1 (residue N a) (env:=e) ha
  have x := idx 0 t (env:=e) rfl
  have r := idx 7 rs (env:=e) rfl
  have pr : Within priorCode e (num p) (priorFactor (total z).size*(total z+1)) :=
    prior_code (f:=debit z) (n:=count z) (d:=(outcome z).2) (u:=.pair (.tag 1) u)
      hi rfl args.2.1 rfl rfl rfl (prior_charge_le z)
  have g := Within.app (.app (.app (.app (.app (.app (.app (.app .lam n .lam)
    (Within.literal (y:=.nil)) .lam) m .lam) b .lam) pr .lam) f .lam) x .lam) r w
  refine ⟨_,g.mono ?_⟩
  change _ ≤ scalarFactor z*(total z+1)
  unfold scalarFactor
  rw [Nat.add_mul _ 250, Nat.add_mul (priorFactor _)]
  omega

end BitYLast.Backend
#print axioms BitYLast.Backend.scalar_apply
