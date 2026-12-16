module

public import BitTapeGenusWord

@[expose] public section

noncomputable section
namespace BitTape.Genus
open BitXCode (T predCode succCode num RL RZ)
open BitYCost (Within Call)
open BitYPre
open BitCantorDenseCoefficients (Dense poly)
open BitCantorDenseStep (Pair)
open GuardedCantorArithmetic (Result)
open BitCantorDenseTrial (reported)
open BitCantorStageCursor (advance scan)
open TreeIO (width)
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
variable {n p cap left l : ℕ} {f : Dense (ZMod n)} {a : Pair n}

def compute : T :=
  let fields := T.fst (.snd (.snd .arg))
  .app (.app (.app (.app (stageAdvanceCode curveAddCode)
    (.fst fields)) (.snd fields)) (.fst (.snd .arg))) (.snd (.snd (.snd .arg)))

def resume : T :=
  let old := T.fst .outer
  let rest := T.snd (.snd old)
  let a := T.fst (.snd .arg)
  let pt := T.mk (.fst a) (.mk (.fst (.snd a)) (.literal .nil))
  let next := T.mk (.app predCode (.fst old)) (.mk (.app succCode (.fst (.snd old)))
    (.mk (.fst rest) pt))
  let report := T.mk (.literal reportBody) (.fst (.fst rest))
  .branch (.fst .arg) (.mk next (.literal (.bit true)))
    (.mk (.app report .arg) (.literal (.bit false)))

def step : T := .branch (.fst .arg) (.literal (.pair .nil (.bit false))) (.app (.lam resume) compute)
def code : T := .pair step .nil
def price (n cap : ℕ) := genusStageFee n cap+reportCost n+40*cap.size+300

def returned (left l : ℕ) (f : Dense (ZMod n)) (r : Result (Pair n)) : T :=
  match r with
  | .ok b => .pair (state left (l+1) f b) (.bit true)
  | _ => .pair (reportedTree (reported n r)) (.bit false)

theorem resume_exec {r : Result (Pair n)} {v : T} (hr : RResult (PairRel n) r v)
    (lim : l+(left+1)≤cap) :
    Within resume (TreeIO.frame resume v (.pair (state (left+1) l f a) code))
      (returned left l f r) (reportCost n+40*cap.size+240) := by
  let env := TreeIO.frame resume v (.pair (state (left+1) l f a) code)
  have test : Within (.fst .arg) env v.left 3 := Within.arg.fst
  have params : Within (.fst (.snd (.snd (.fst .outer)))) env
      (.pair (num n) (denseTree f)) 7 := Within.outer.left.right.right.left
  have report := Within.mk (Within.literal (y:=reportBody)) params.left
  have val : Within .arg env v 2 := Within.arg
  have finish := Within.app report val (report_counted hr (n:=n))
  cases r with
  | factor d =>
    rw [show v.left=.tag 1 from hr.1] at test
    exact (Within.yes test (Within.mk finish Within.literal)).mono (by omega)
  | invalid =>
    rw [show v.left=.tag 2 from hr.1] at test
    exact (Within.yes test (Within.mk finish Within.literal)).mono (by omega)
  | ok b =>
    rw [show v.left=.nil from hr.1] at test
    have he : Within (.fst (.fst .outer)) env (num (left+1)) 5 := Within.outer.left.left
    have hi : Within (.fst (.snd (.fst .outer))) env (num l) 6 := Within.outer.left.right.left
    have u : Within (.fst (.fst (.snd .arg))) env (denseTree b.u) 5 := by
      rw [←dense_eq hr.2.1.1]
      exact Within.arg.snd.fst.fst
    have z : Within (.fst (.snd (.fst (.snd .arg)))) env (denseTree b.v) 6 := by
      rw [←dense_eq hr.2.1.2.1]
      exact Within.arg.snd.fst.snd.fst
    have dec := pred_visit he
    rw [Nat.add_sub_cancel] at dec
    have pt := Within.mk u (Within.mk z (Within.literal (y:=.nil)))
    have next := Within.mk dec (Within.mk (succ_apply hi) (Within.mk params pt))
    have := Nat.size_le_size (show l≤cap by omega)
    have := Nat.size_le_size (show left+1≤cap by omega)
    refine (Within.no test (Within.mk next (Within.literal (y:=.bit true)))).mono ?_
    omega

theorem round [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n) (fs : f.length≤7)
    (fm : (poly f).Monic) (fd : (poly f).natDegree=5) (valid : SmallPoint hp f a)
    (lim : l+(left+1)≤cap) :
    Call code (state (left+1) l f a) (returned left l f (advance f l a)) (price n cap) := by
  let env := T.pair (state (left+1) l f a) code
  have fields : Within (.fst (.snd (.snd .arg))) env (.pair (num n) (denseTree f)) 5 :=
    Within.arg.right.right.left
  have idx : Within (.fst (.snd .arg)) env (num l) 4 := Within.arg.right.left
  have pt : Within (.snd (.snd (.snd .arg))) env (point a) 5 := Within.arg.right.right.right
  have big : 1<n := Fact.out
  have ops := curve_approach big fs (dense_repr f) (fun a (h : SmallPoint hp f a) => h.2)
  obtain ⟨v,g,h⟩ := advance_program_counted fields.left fields.right idx pt (repr a)
    (by omega : 0<n) valid (identity_small hp f) (small_addition_closed hp fm fd) ops
  have t : Within (.fst .arg) env (num (left+1)) 3 := Within.arg.left
  have lsize : l.size≤cap.size := Nat.size_le_size (by omega)
  have pc : BitYArithmetic.primePrice l.size≤primeCap cap.size :=
    (BitYArithmetic.primePrice_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  refine ⟨step,.nil,rfl,?_⟩
  exact (Within.positive t (Nat.succ_pos _) (Within.app Within.lam g
    (resume_exec (a:=a) (f:=f) h lim))).mono (by unfold price advanceCost genusStageFee; omega)

end BitTape.Genus
#print axioms BitTape.Genus.round
