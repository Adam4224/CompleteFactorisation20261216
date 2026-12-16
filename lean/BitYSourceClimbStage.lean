module

public import BitYSourceClimbData

@[expose] public section

/-! The carry reuses the residue. A proper recursive child consumes
only the suffix left by the successful algebraic report. -/
namespace BitYSource.Climb
open BitXCode BitYCost BitYPublic
open BitYProbeCount (frame input_eq fstFast sndFast)
open BitYFeasible (Small Fast Num)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateBudgetedRank (Strip)
open BitYBackend (Rate Cost)
open Floor.Strip (tree size)
open BitCantorBudgetedTrial (execute)
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000
noncomputable section

variable {N i j k l U V W M K L D : ℕ} {P Q B ρ x y z t : T} {bits : List Bool}
  {on : Prop} {fee : ReportFee}

open BitPrivateRecursiveInput (Schedule Level legalTest)
open Rank.Region (power power_run power_bound Width)
open BitYPre (le_apply succ_apply)
open BitYArithmetic (powStepCost powCost)
open Rank (Region)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
variable {S : Schedule} {h p m : ℕ} {g v loopCode : T} {f : Kids.Branch N}
  {a : Region N} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

open Rank.Region (capacity scale overhead innerCount invoke inner_call)
open BitPrivateRecursiveInput (run launch)
open BitYSource.Frame (pred_run ResultBound)

def active (B y : T) (a : Region N) (v : T) (h j p : ℕ) (t : ZMod p) (bits : List Bool) :=
  frame y (stage B) (.pair (pair (h+1) j (Kids.arg p t bits)) (closure B a v))

theorem stage_call (reader : ReportSpec B fee)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (r : RSchedule S v) (cost : on → Point.Model fee D)
    (good : on → Support rh grh a S v M W)
    (ok : h+1+j≤N.size.size+5) (rep : RLevel (S.atLevel (j+1)) y)
    (ih : Again on (recursor rh grh a S h (j+1)) (closure B a v) h (j+1) K)
    (prime : p.Prime) (small : p.size≤3*N.size+1) (t : ZMod p) (bits : List Bool) :
    ResultBound on (stage B) (active B y a v h j p t bits)
      (recursor rh grh a S (h+1) j p t bits)
      (step D N M W K (S.atLevel (j+1)).frame) := by
  let e := active B y a v h j p t bits
  have c : Within .arg e y 2 := .arg
  have f : Within .outer e (.pair (pair (h+1) j (Kids.arg p t bits)) (closure B a v)) 3 := .outer
  have b := c.fst
  rw [show y.left=num (S.atLevel (j+1)).bits from rep.1] at b
  have limit := c.snd.fst.snd.snd.snd.snd.snd.fst
  rw [show _ = num (S.atLevel (j+1)).frame.cut from rep.2.1.2.2.2.2.2.1] at limit
  have pos := prime.pos
  have : NeZero p := ⟨pos.ne'⟩
  have p₀ := f.left.right.right.left
  have t₀ := f.left.right.right.right.left
  rw [BitYPre.residue_pos pos] at t₀
  have bits₀ := f.left.right.right.right.right
  have head := f.right.right.left
  have q := test_run p₀ b
  have d := test_run p₀ limit
  have fuel := pred_run f.left.left
  have level := succ_apply f.left.right.left
  have j₀ : j+1≤N.size.size+5 := by omega
  have h₁ := BitYPre.size_self N.size
  have h₂ := BitYPre.size_self (h+1)
  have h₃ := BitYPre.size_self j
  have levels (paid : on) := (good paid).bounded (j+1) j₀
  have bu (paid : on) := test_le small (levels paid).1
  have du (paid : on) := test_le small (levels paid).2.1.cut
  rw [rec_step]
  by_cases big : p≤2^(S.atLevel (j+1)).bits
  · rw [ite_eq_left big]
    rw [decide_eq_true big] at q
    by_cases smallp : p≤2^(S.atLevel (j+1)).frame.cut
    · rw [ite_eq_left smallp]
      rw [decide_eq_true smallp] at d
      obtain ⟨out,i,ev,yes,bd⟩ := ih p prime small t bits
      refine ⟨_,_,q.yes (d.yes (ev.run f.right
        (fuel.mk (level.mk f.left.right.right)))),yes,fun paid=>?_⟩
      have a₀ := bu paid
      have b₀ := du paid
      have c₀ := bd paid
      unfold step move
      omega
    rw [ite_eq_right smallp]
    rw [decide_eq_false smallp] at d
    have kids : Kids.Ready on (next rh grh a S h (j+1))
        (guard B a v h (j+1)) W (toll N M+K) :=
      rec_guard rh grh false r (fun paid=>(good paid).span) a ih
        (fun paid=>(good paid).thin _ _ (by omega))
    have us := Nat.size_le_size (ZMod.val_lt t).le
    have g : Within _ e (guard B a v h (j+1)) _ :=
      Within.literal.mk (fuel.mk (level.mk f.right))
    obtain ⟨out,i,ev,yes,bd⟩ := inner_call reader rh grh rep.2.1 kids cost
      (fun paid=>(good paid).width) (fun paid=>(levels paid).2.1)
      (fun _=>small) (fun paid=>(levels paid).2.2) (fun _=>us.trans small)
      head p₀ t₀ c.snd.fst g bits₀
    refine ⟨_,_,q.yes (d.no ev),yes,fun paid=>?_⟩
    have a₀ := bu paid
    have b₀ := du paid
    have c₀ := bd paid
    unfold step move
    omega
  rw [ite_eq_right big]
  rw [decide_eq_false big] at q
  refine ⟨_,_,q.no (accept_run .literal bits₀),
    ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun paid=>?_⟩
  have a₀ := bu paid
  unfold step move
  omega

end
end BitYSource.Climb
set_option linter.hashCommand false in
#print axioms BitYSource.Climb.stage_call
