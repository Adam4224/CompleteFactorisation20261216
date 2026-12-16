module

public import BitYScalarBoundary

@[expose] public section

noncomputable section
namespace BitYScalar
open BitXCode BitYCost BitYPre
open BitXCode (index)
open PrivateChronological (Row)
open BitPublicFinalClock (finish compareRun foldRun)
open BitPublicModularClock (unitTicks)
open NativeMixedLedger (Archive Family)
open LiteralPublicFactorJoin (Factor)
open LiteralSelectedRows (absolute pickRows)
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
variable {N k raw : ℕ}

def settleBody : T :=
  .app (.lam continueCode) (.mk (index 7) (.mk (index 5) (.mk (index 4) (.mk (index 3)
    (.mk (index 2) (.mk (index 1) .arg))))))

def settleCode : T := .lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam settleBody)))))))

abbrev RSettle := Arrow RN fun N=> Arrow (Erased (NeZero N)) fun _=>
    Arrow RN fun _=> Arrow RN fun _=> Arrow RN fun _=> Arrow (RZ N) fun _=>
    Arrow (RL RN) fun _=> Arrow (RScalarRows N) fun _=>
    RP (RO (RS RN (fun t => KalaiCompositeHalving.proper N t))) RN

def settleEnv (N A start prior : ℕ) (nz z is rs ρ : T) :=
  let push (x b cap : T) := T.pair x (.pair b cap)
  let p := settleBody
  push rs p (push is p.lam (push z p.lam.lam (push (num prior) p.lam.lam.lam
    (push (num start) p.lam.lam.lam.lam (push (num A) p.lam.lam.lam.lam.lam
    (push nz p.lam.lam.lam.lam.lam.lam (push (num N) p.lam.lam.lam.lam.lam.lam.lam ρ)))))))

theorem settle_body {A start prior : ℕ} {z : ZMod N} {nz is rs ρ out : T} {i : ℕ}
    (h : Within continueCode (.pair (continuationInput A start prior z is rs) (.pair continueCode
      (settleEnv N A start prior nz (residue N z) is rs ρ))) out i) :
    Within settleBody (settleEnv N A start prior nz (residue N z) is rs ρ) out (i+80) := by
  let e := settleEnv N A start prior nz (residue N z) is rs ρ
  have a := indexed 7 (ρ:=e) (x:=num N) rfl
  have b := indexed 5 (ρ:=e) (x:=num A) rfl
  have c := indexed 4 (ρ:=e) (x:=num start) rfl
  have d := indexed 3 (ρ:=e) (x:=num prior) rfl
  have f := indexed 2 (ρ:=e) (x:=residue N z) rfl
  have k := indexed 1 (ρ:=e) (x:=is) rfl
  have u : Within .arg e rs 2 := .arg
  exact (Within.app .lam (a.mk (b.mk (c.mk (d.mk (f.mk (k.mk u)))))) h).mono (by omega)

theorem settle_rule (ρ : T) : Realizes RSettle (@settle) settleCode ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  intro inst nz _
  let _ := inst
  apply Realizes.lam
  rintro A _ rfl
  apply Realizes.lam
  rintro start _ rfl
  apply Realizes.lam
  rintro prior _ rfl
  apply Realizes.lam
  rintro z _ rfl
  apply Realizes.lam
  intro ids is hi
  apply Realizes.lam
  intro rows rs hr
  obtain ⟨W,wi,wr⟩ := joint_width ids rows
  let e := settleEnv N A start prior nz (residue N z) is rs ρ
  have h := continuation_counted (A:=A) (start:=start) (prior:=prior) z hi hr wi wr (.pair continueCode e)
  rw [←settle_tree] at h
  exact ⟨_,(settle_body h).value,_,_,rfl,option_repr (fun _ => rfl),rfl⟩

end BitYScalar
#print axioms BitYScalar.settle_rule
