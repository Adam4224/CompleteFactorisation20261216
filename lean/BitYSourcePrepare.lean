module

public import BitYSourceFrames

@[expose] public section

/-! Compile the parameter record and the next-depth closure into
the rank reader's registers. -/
namespace BitYSource.Rank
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

open BitYArithmetic (powStepCost powCost)
open BitYPre (pow_apply le_apply succ_apply size_apply)
namespace Region
variable {a : Region N} {p s : ℕ} {child : Kids.Branch N} {g : T}

def reg (a : Region N) (p s : ℕ) (y g : T) :=
  T.pair a.header (.pair (num p) (.pair (num s) (.pair y g)))

def power (x : T) := (powCode.app (num 2).literal).app x

theorem power_run {n : ℕ} (h : Within x ρ (num n) i) :
    Within (power x) ρ (num (2^n)) (1+i+powCost 2 n) := pow_apply .literal h

def prepFee (N l c : ℕ) := 1000+38*N.size+15*N.size.size+powCost 2 l+powCost 2 c+38*c.size
def inner : T :=
  let n := T.fst (.fst .arg)
  let q := T.arg.fst.snd.fst
  let r := T.arg.fst.snd.snd.fst
  let d := T.arg.fst.snd.snd.snd.fst
  let f := T.arg.fst.snd.snd.snd.snd.fst
  let bad := T.arg.fst.snd.snd.snd.snd.snd
  let p := T.arg.snd.fst
  let s := T.arg.snd.snd.fst
  let c := T.arg.snd.snd.snd.fst
  let g := T.arg.snd.snd.snd.snd
  let fieldSize := c.fst
  let width := c.snd.fst
  let rational := c.snd.snd.fst
  let lower := c.snd.snd.snd.fst
  let upper := c.snd.snd.snd.snd.fst
  let cut := c.snd.snd.snd.snd.snd.fst
  let high := c.snd.snd.snd.snd.snd.snd.fst
  let room := c.snd.snd.snd.snd.snd.snd.snd.fst
  let raw := c.snd.snd.snd.snd.snd.snd.snd.snd.fst
  let algebraic := c.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
  let candidates := c.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
  let target := power cut
  let base := power lower
  let live := (leCode.app cut).app upper
  (.mk raw (.mk algebraic (.mk candidates (.mk (.mk p (.mk fieldSize (.mk width (.mk q (.mk r s))))) (.mk d (.mk f (.mk n (.mk p (.mk rational (.mk target (.mk base (.mk room (.mk high (.mk live (.mk bad g)))))))))))))))

theorem inner_run {b : BitPrivateInternalInput.Params} (rep : RFrame b y) (a : Region N) (p s : ℕ)
    (child : Kids.Branch N) (g ρ : T) :
    Within inner (frame (a.reg p s y g) inner ρ)
      (packed (a.internal p s child g b) b.raw b.algebraic b.candidates)
      (prepFee N b.lower b.cut) := by
  let ρ := frame (a.reg p s y g) inner ρ
  have u : Within .arg ρ (a.reg p s y g) 2 := .arg
  have hn : Within _ ρ (num N) 4 := u.left.left
  have hq := u.left.right.left
  have hr := u.left.right.right.left
  have hd := u.left.right.right.right.left
  have hf := u.left.right.right.right.right.left
  have hbad := u.left.right.right.right.right.right
  have hp := u.right.left
  have hs := u.right.right.left
  have c := u.right.right.right.left
  have hg := u.right.right.right.right
  have hfieldSize : Within (T.arg.snd.snd.snd.fst.fst) ρ (num b.fieldSize) 7 := by
    have w := c.fst
    rw [show _ = num b.fieldSize from rep.1] at w
    exact w
  have hwidth : Within (T.arg.snd.snd.snd.fst.snd.fst) ρ (num b.width) 8 := by
    have w := c.snd.fst
    rw [show _ = num b.width from rep.2.1] at w
    exact w
  have hrational : Within (T.arg.snd.snd.snd.fst.snd.snd.fst) ρ (num b.rational) 9 := by
    have w := c.snd.snd.fst
    rw [show _ = num b.rational from rep.2.2.1] at w
    exact w
  have hlower : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.fst) ρ (num b.lower) 10 := by
    have w := c.snd.snd.snd.fst
    rw [show _ = num b.lower from rep.2.2.2.1] at w
    exact w
  have hupper : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.fst) ρ (num b.upper) 11 := by
    have w := c.snd.snd.snd.snd.fst
    rw [show _ = num b.upper from rep.2.2.2.2.1] at w
    exact w
  have hcut : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.snd.fst) ρ (num b.cut) 12 := by
    have w := c.snd.snd.snd.snd.snd.fst
    rw [show _ = num b.cut from rep.2.2.2.2.2.1] at w
    exact w
  have hhigh : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.fst) ρ (.bit b.high) 13 := by
    have w := c.snd.snd.snd.snd.snd.snd.fst
    rw [show _ = T.bit b.high from rep.2.2.2.2.2.2.1] at w
    exact w
  have hroom : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.fst) ρ (num b.room) 14 := by
    have w := c.snd.snd.snd.snd.snd.snd.snd.fst
    rw [show _ = num b.room from rep.2.2.2.2.2.2.2.1] at w
    exact w
  have hraw : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.fst) ρ (num b.raw) 15 := by
    have w := c.snd.snd.snd.snd.snd.snd.snd.snd.fst
    rw [show _ = num b.raw from rep.2.2.2.2.2.2.2.2.1] at w
    exact w
  have halgebraic : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst) ρ (num b.algebraic) 16 := by
    have w := c.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
    rw [show _ = num b.algebraic from rep.2.2.2.2.2.2.2.2.2.1] at w
    exact w
  have hcandidates : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst) ρ (num b.candidates) 17 := by
    have w := c.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
    rw [show _ = num b.candidates from rep.2.2.2.2.2.2.2.2.2.2.1] at w
    exact w
  have htarget := power_run hcut
  have hbase := power_run hlower
  have hlive := le_apply hcut hupper
  exact (hraw.mk (halgebraic.mk (hcandidates.mk ((hp.mk (hfieldSize.mk (hwidth.mk (hq.mk (hr.mk hs))))).mk (hd.mk (hf.mk (hn.mk (hp.mk (hrational.mk (htarget.mk (hbase.mk (hroom.mk (hhigh.mk (hlive.mk (hbad.mk hg))))))))))))))).mono (by unfold prepFee; omega)

def outer : T :=
  let n := T.fst (.fst .arg)
  let q := T.arg.fst.snd.fst
  let r := T.arg.fst.snd.snd.fst
  let d := T.arg.fst.snd.snd.snd.fst
  let f := T.arg.fst.snd.snd.snd.snd.fst
  let bad := T.arg.fst.snd.snd.snd.snd.snd
  let p := T.arg.snd.fst
  let s := T.arg.snd.snd.fst
  let c := T.arg.snd.snd.snd.fst
  let g := T.arg.snd.snd.snd.snd
  let fieldSize := c.fst
  let width := c.snd.fst
  let rational := c.snd.snd.fst
  let base := c.snd.snd.snd.fst
  let target := c.snd.snd.snd.snd.fst
  let raw := c.snd.snd.snd.snd.snd.fst
  let algebraic := c.snd.snd.snd.snd.snd.snd.fst
  let candidates := c.snd.snd.snd.snd.snd.snd.snd.fst
  let room := succCode.app (sizeCode.app n)
  let yes := T.literal (.bit true)
  (.mk raw (.mk algebraic (.mk candidates (.mk (.mk p (.mk fieldSize (.mk width (.mk q (.mk r s))))) (.mk d (.mk f (.mk n (.mk p (.mk rational (.mk target (.mk base (.mk room (.mk yes (.mk yes (.mk bad g)))))))))))))))

theorem outer_run {b : BitPrivateTopInput.Params} (rep : RTop b y) (a : Region N) (p s : ℕ)
    (child : Kids.Branch N) (g ρ : T) :
    Within outer (frame (a.reg p s y g) outer ρ)
      (packed (a.top p s child g b) b.raw b.algebraic b.candidates)
      (prepFee N 0 0) := by
  let ρ := frame (a.reg p s y g) outer ρ
  have u : Within .arg ρ (a.reg p s y g) 2 := .arg
  have hn : Within _ ρ (num N) 4 := u.left.left
  have hq := u.left.right.left
  have hr := u.left.right.right.left
  have hd := u.left.right.right.right.left
  have hf := u.left.right.right.right.right.left
  have hbad := u.left.right.right.right.right.right
  have hp := u.right.left
  have hs := u.right.right.left
  have c := u.right.right.right.left
  have hg := u.right.right.right.right
  have hfieldSize : Within (T.arg.snd.snd.snd.fst.fst) ρ (num b.fieldSize) 7 := by
    have w := c.fst
    rw [show _ = num b.fieldSize from rep.1] at w
    exact w
  have hwidth : Within (T.arg.snd.snd.snd.fst.snd.fst) ρ (num b.width) 8 := by
    have w := c.snd.fst
    rw [show _ = num b.width from rep.2.1] at w
    exact w
  have hrational : Within (T.arg.snd.snd.snd.fst.snd.snd.fst) ρ (num b.rational) 9 := by
    have w := c.snd.snd.fst
    rw [show _ = num b.rational from rep.2.2.1] at w
    exact w
  have hbase : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.fst) ρ (num b.base) 10 := by
    have w := c.snd.snd.snd.fst
    rw [show _ = num b.base from rep.2.2.2.1] at w
    exact w
  have htarget : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.fst) ρ (num b.target) 11 := by
    have w := c.snd.snd.snd.snd.fst
    rw [show _ = num b.target from rep.2.2.2.2.1] at w
    exact w
  have hraw : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.snd.fst) ρ (num b.raw) 12 := by
    have w := c.snd.snd.snd.snd.snd.fst
    rw [show _ = num b.raw from rep.2.2.2.2.2.1] at w
    exact w
  have halgebraic : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.fst) ρ (num b.algebraic) 13 := by
    have w := c.snd.snd.snd.snd.snd.snd.fst
    rw [show _ = num b.algebraic from rep.2.2.2.2.2.2.1] at w
    exact w
  have hcandidates : Within (T.arg.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.fst) ρ (num b.candidates) 14 := by
    have w := c.snd.snd.snd.snd.snd.snd.snd.fst
    rw [show _ = num b.candidates from rep.2.2.2.2.2.2.2.1] at w
    exact w
  have hroom := succ_apply (size_apply hn)
  have hyes := Within.literal (ρ:=ρ) (y:=T.bit true)
  exact (hraw.mk (halgebraic.mk (hcandidates.mk ((hp.mk (hfieldSize.mk (hwidth.mk (hq.mk (hr.mk hs))))).mk (hd.mk (hf.mk (hn.mk (hp.mk (hrational.mk (htarget.mk (hbase.mk (hroom.mk (hyes.mk (hyes.mk (hbad.mk hg))))))))))))))).mono (by unfold prepFee; omega)


end Region
end
end BitYSource.Rank
set_option linter.hashCommand false in
#print axioms BitYSource.Rank.Region.inner_run
