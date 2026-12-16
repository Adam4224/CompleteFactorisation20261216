module

public import BitYReconstructApplyRootStep

@[expose] public section

/-! Finish the guard's continuation. The incoming recovery bill is
stored and returned, while the visit bound charges recovery once. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYFeasible
open BitYPre (mod_mul_counted residueBasicCost)
open BitYScalar (optionTree)
open BitPublicOrderClock (Run)
open BitPublicModularClock (unitTicks inverseRun evaluateRun)
open LiteralPublicOrder (Word)
open MainInternalChildLoop (Outcome)
set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
variable {A n B i j k l u v : ℕ} {m delta den : ZMod n} {recovery : Run (Option Word)}
variable {M N P D V X ρ : T}

def applyRootWork (w : ℕ) := hornerWork w + 2*((w+2)^BitYSeed.exp ModInput.inverse_meter_fast)
  + 2*residueBasicCost w + feeBook w + 600*w+1200

theorem applyRootWork_mono : Monotone applyRootWork := by
  intro a b h
  unfold applyRootWork hornerWork hornerLocal feeBook residueBasicCost
  gcongr

theorem applyRootWork_small : Small id applyRootWork := by
  have w : Small id (fun n : ℕ=>n) := Small.scale
  have sq := (w.add (.const 1)).pow 2
  have f : Small id feeBook := (Small.const 1000).mul sq
  have h : Small id hornerWork := ((((Small.const 3).mul f).add
    ((Small.const 2000).mul w)).add (.const 1900)).add (.const 100)
  have r : Small id residueBasicCost := (Small.const 700).mul sq
  exact ((((h.add ((Small.const 2).mul ((w.add (.const 2)).pow _))).add
    ((Small.const 2).mul r)).add f).add ((Small.const 600).mul w)).add (.const 1200)

namespace ApplyRoot
theorem cover (A n B d t : ℕ) (h : d≤t) :
    hornerWork B*d+2*inverseWork A n+feeBook B+76*n.size+
    2*residueBasicCost n.size+400*B+800 ≤ applyRootWork (A.size+n.size+B)*(t+1) := by
  let w := A.size+n.size+B
  have hi : (A.size+n.size+2)^BitYSeed.exp ModInput.inverse_meter_fast ≤
    (w+2)^BitYSeed.exp ModInput.inverse_meter_fast :=
      Nat.pow_le_pow_left (by unfold w; omega) _
  have b : B≤w := by unfold w; omega
  have c : n.size≤w := by unfold w; omega
  have f : feeBook B≤feeBook w := by unfold feeBook; gcongr
  have r : residueBasicCost n.size≤residueBasicCost w := by unfold residueBasicCost; gcongr
  have le : hornerWork B ≤ applyRootWork w := by
    unfold applyRootWork hornerWork hornerLocal
    omega
  have out := Nat.mul_le_mul le h
  change _ ≤ applyRootWork w*(t+1)
  rw [Nat.mul_succ (applyRootWork w)]
  have q : 2*inverseWork A n+feeBook B+76*n.size+2*residueBasicCost n.size+400*B+800 ≤
      applyRootWork w := by unfold inverseWork applyRootWork; omega
  omega

def body :=
  let A := T.arg.fst
  let N := T.arg.snd.fst
  let m := T.arg.snd.snd.fst
  let d := T.arg.snd.snd.snd.fst
  let e := T.arg.snd.snd.snd.snd.fst
  let r := T.arg.snd.snd.snd.snd.snd
  let payload := N.mk ((hornerCode N A m r.fst.fst).mk
    ((inverseCode A N d).mk ((inverseCode A N e).mk (r.snd.mk (unitDebit A N)))))
  r.fst.branch ((outcomeTree (residue 1) (n:=1) .failed).literal.mk r.snd)
    (finish.lam.app payload)

def input (A : ℕ) (m delta den : ZMod n) (r : Run (Option Word)) :=
  (num A).pair ((num n).pair ((residue n m).pair
    ((residue n delta).pair ((residue n den).pair (runTree (optionTree wordTree) r)))))

theorem body_run (big : 1<n) (fit : (applyRoot A m delta den recovery).2.size ≤ B) (ρ : T) :
    Within body (push (input A m delta den recovery) body ρ)
      (runTree (outcomeTree (residue n)) (applyRoot A m delta den recovery))
      (applyRootWork (A.size+n.size+B)*((applyRoot A m delta den recovery).2-recovery.2+1)-10) := by
  obtain ⟨opt,c⟩ := recovery
  have arg := Within.arg (x:=input A m delta den (opt,c)) (f:=.pair body ρ)
  have h := arg.right.right.right.right.right
  cases opt with
  | none =>
    have room := cover A n B 0 0 le_rfl
    refine (Within.no h.left (Within.mk .literal h.right)).mono ?_
    change _ ≤ applyRootWork (A.size+n.size+B)*(c-c+1)-10
    rw [Nat.sub_self]
    omega
  | some w =>
    let z := evaluateRun A m w
    let d := inverseRun A delta
    let e := inverseRun A den
    let total := c+z.2+d.2+e.2+2*unitTicks A n
    have size {x : ℕ} (b : x≤total) : x.size≤B := (Nat.size_le_size b).trans fit
    have nm := arg.right.left
    have pos : 0<n := by omega
    have hr := horner_counted (p:=w) pos nm arg.left arg.right.right.left h.left.left
      (size (x:=z.2) (by unfold total; omega))
    have i₁ := inverse_counted big arg.left nm arg.right.right.right.left
    have i₂ := inverse_counted big arg.left nm arg.right.right.right.right.left
    have unit := unit_debit arg.left nm (size (by unfold total; omega))
    have payload := Within.mk nm (Within.mk hr (Within.mk i₁ (Within.mk i₂ (Within.mk h.right unit))))
    have out := finish_run (z:=z) (d:=d) (e:=e) (s:=c) (t:=unitTicks A n) pos fit
      (push (input A m delta den (some w,c)) body ρ)
    have budget := cover A n B z.2 (total-c) (by unfold total; omega)
    refine (Within.yes h.left (Within.app .lam payload out)).mono ?_
    change _ ≤ applyRootWork (A.size+n.size+B)*(total-c+1)-10
    dsimp only [z] at budget ⊢
    omega
end ApplyRoot

def applyRootCode (M N P D V X : T) :=
  ApplyRoot.body.lam.app (M.mk (N.mk (P.mk (D.mk (V.mk X)))))

theorem apply_root_counted (big : 1<n) (fit : (applyRoot A m delta den recovery).2.size ≤ B)
    (ha : Within M ρ (num A) i) (hn : Within N ρ (num n) j) (hm : Within P ρ (residue n m) k)
    (hd : Within D ρ (residue n delta) l) (hv : Within V ρ (residue n den) u)
    (hx : Within X ρ (runTree (optionTree wordTree) recovery) v) :
    Within (applyRootCode M N P D V X) ρ (runTree (outcomeTree (residue n)) (applyRoot A m delta den recovery))
      (i+j+k+l+u+v+applyRootWork (A.size+n.size+B)*((applyRoot A m delta den recovery).2-recovery.2+1)) := by
  have pack := Within.mk ha (Within.mk hn (Within.mk hm (Within.mk hd (Within.mk hv hx))))
  let spent := (applyRoot A m delta den recovery).2-recovery.2
  have room := ApplyRoot.cover A n B 0 spent (Nat.zero_le _)
  exact (Within.app .lam pack (ApplyRoot.body_run big fit ρ)).mono (by unfold spent at room; omega)

end BitYReconstruct
#print axioms BitYReconstruct.apply_root_counted
