module

public import BitTapeEllipticRound
import all BitYPreNodePrice

@[expose] public section

/-! Fixed elliptic dispatcher for one positive cofactor, with no
assumption about the surrounding walk depth. -/
noncomputable section
namespace BitTape.Elliptic
open BitXCode BitYCost BitYPre BitYPrivate BitYFeasible
open TreeIO (width state)
open SmallFactorDispatcher (Outcome)
open SmallFactorPreparation (Step)
open NativeLiteralPrimeTest (test)
open BitScreenArithmeticCursor (finishNode)
open private prepareUnit_small from BitYPreNodePrice
set_option maxHeartbeats 700000
set_option maxRecDepth 25000

def cfg (B y L : ℕ) := T.pair (num B) (.pair (num y) (num L))
def input (B y L depth a : ℕ) := T.pair (cfg B y L) (.pair (num depth) (num a))
def source (x : FastArgs) (d : ℕ) := input x.B x.y x.L d x.n
def start (x : FastArgs) : Step x.n → T × Bool
  | .one h => (outcomeTree (.one h),false)
  | .prime h => (outcomeTree (.prime h),false)
  | .divide d => (outcomeTree (.divide d),false)
  | .compress q => (outcomeTree (.compress q),false)
  | .curves _ _ => startAt x (turns x)

def afterPrep : T :=
  let old := T.fst .outer
  let a := T.snd (.snd old)
  let cfg := T.fst old
  let req := T.mk a (.mk (.fst (.snd cfg)) (.mk (.snd (.snd cfg)) (.fst cfg)))
  let sched := T.app (.lam (BitYSeed.body fast_schedule)) req
  .branch (.snd (.snd (.snd (.fst .arg)))) (.mk .arg (.literal .nil)) (.app (.lam startBody) sched)

def prepBody : T :=
  let prep := T.app (.app (.app (.app (.app YPrograms.code.SmallFactorLiteralPrepare.prepareWith
    YPrograms.code.NativeLiteralPrimeTest.test) (.literal .nil)) (.snd (.snd .arg)))
      (.literal (num 0))) (.literal .nil)
  .app (.lam afterPrep) prep
def prep := T.pair prepBody .nil

def initVisits (x : FastArgs) := prepareCost x.n 0+(x.width+2)^BitYSeed.exp fast_schedule+140
def initRoom (x : FastArgs) (d : ℕ) :=
  width (source x d)+(width (full x (turns x))+20*(x.n.size+3))+initVisits x

theorem after_run (x : FastArgs) (d : ℕ) (s : Step x.n) :
    let v := start x s
    Within afterPrep (TreeIO.frame afterPrep (prepareTree s) (TreeIO.frame prepBody (source x d) .nil))
      (.pair v.1 (.bit v.2)) ((x.width+2)^BitYSeed.exp fast_schedule+110) := by
  intro v
  let env := TreeIO.frame afterPrep (prepareTree s) (TreeIO.frame prepBody (source x d) .nil)
  have a : Within .arg env (prepareTree s) 2 := Within.arg
  have tag := a.fst.snd.snd.snd
  have src : Within (.fst .outer) env (source x d) 4 := Within.outer.left
  have arg := src.right.right.mk (src.left.right.left.mk (src.left.right.right.mk src.left.left))
  have info := Within.app Within.lam arg
    (BitYSeed.priced fast_schedule x (.pair (BitYSeed.body fast_schedule) env))
  have run := Within.app Within.lam info (start_call x (turns x) env)
  cases s with
  | curves _ _ => exact (tag.yes run).mono (by omega)
  | _ => exact (tag.no (a.mk Within.literal)).mono (by omega)

def initialStep (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (x : FastArgs) (pos : 0<x.n) :=
  SmallFactorLiteralPrepare.prepareWith test (NativeLiteralPrimeTest.correct rh grh) x.n 0 pos

theorem prepared (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (x : FastArgs) (d : ℕ) (pos : 0<x.n) :
    let v := start x (initialStep rh grh x pos)
    Call prep (source x d) (.pair v.1 (.bit v.2)) (initVisits x) := by
  intro v
  have a : Within .arg (TreeIO.frame prepBody (source x d) .nil) (source x d) 2 := Within.arg
  have c := prepare_counted rh grh pos a.right.right (Within.literal (y:=num 0))
  exact Call.body ((Within.app Within.lam c (after_run x d (initialStep rh grh x pos))).mono
    (by unfold initVisits;omega))

theorem start_width (x : FastArgs) (s : Step x.n) :
    width (start x s).1 ≤ width (full x (turns x))+20*(x.n.size+3) := by
  have t0 : width (.tag 0)≤20 := by decide
  have t1 : width (.tag 1)≤20 := by decide
  have t2 : width (.tag 2)≤20 := by decide
  have t3 : width (.tag 3)≤20 := by decide
  cases s with
  | curves _ _ =>
    rw [start,startAt]
    split
    · have small : width empty≤36 := by decide
      exact small.trans (by omega)
    · exact Nat.le_add_right _ _
  | one _ | prime _ =>
    simp only [start,outcomeTree,TreeIO.pair_width,TreeIO.nil_width];omega
  | divide d =>
    have := Genus.width_num d.val
    have := Nat.size_le_size d.property.2.1.le
    simp only [start,outcomeTree,TreeIO.pair_width,TreeIO.nil_width];omega
  | compress q =>
    have := Genus.width_num q.base
    have := Genus.width_num q.exponent
    have := Nat.size_le_size q.base_lt.le
    have eq := (Nat.lt_two_pow_self (n:=q.exponent)).le.trans
      ((Nat.pow_le_pow_left q.base_ge _).trans_eq q.eqn)
    have := Nat.size_le_size eq
    simp only [start,outcomeTree,powerTree,TreeIO.pair_width,TreeIO.nil_width];omega

private theorem bypass (P : Draw.Block Pair.Port) (y : T) (n : ℕ) :
    (P.again .second).Exec (state y false) (state y false) [] (n+1) := by
  have h : P.Travel .second (state y false) (state y false) [] 0 := Draw.Runs.refl _ _
  exact (h.mono (Nat.zero_le n)).exit rfl

theorem afterCurves (x : FastArgs) [NeZero x.n] (big : 1<x.n) (m c : ℕ)
    (hcost : ∀ i < turns x, roundPrice x i ≤ m) (le : c ≤ turns x)
    {d : Option (SmallFactorBranch.Divisor x.n)} {l t : List Bool}
    (h : BitScreenArithmeticCursor.firstInput
       (BitScreenArithmeticCursor.trialInput x.n test x.y (span x) (x.B^4)) c l=some (d,t)) :
    ∃ z, l=z++t ∧ loop.Exec (state (startAt x c).1 (startAt x c).2)
      (state (outcomeTree (finishNode big d)) false) z (c*m+1) := by
  obtain ⟨z,e,r⟩ := many x big m hcost c le h
  exact ⟨z,e,r.exit rfl⟩

private theorem switched {A B : Type} (p : SmallFactorStreamedTrials.Input A) (f : A → B) (l t : List Bool)
    (v : B) (h : SmallFactorStreamedTrials.transform p f l = some (v,t)) :
    ∃ u, p l = some (u,t) ∧ f u=v := by
  unfold SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead at h
  cases e : p l with
  | none => rw [e] at h;cases h
  | some pair =>
    obtain ⟨u,r⟩ := pair
    rw [e] at h
    change some (f u,r) = some (v,t) at h
    cases h
    exact ⟨u,rfl,rfl⟩

def Completed (p : Draw.Block Pair.Port) (time : ℕ) (x : FastArgs)
    (v : T × Bool) (o : Outcome x.n) (l t : List Bool) :=
  ∃ z, l=z++t ∧ p.Exec (state v.1 v.2) (state (outcomeTree o) false) z time

private theorem after_case (x : FastArgs) (pos : 0<x.n)
    {P : Draw.Block Pair.Port} {time : ℕ}
    (bypass : ∀ u : Outcome x.n, ∀ l, Completed P time x (outcomeTree u,false) u l l)
    (curve : ∀ [NeZero x.n] (big : 1<x.n) (l t : List Bool) (d : Option (SmallFactorBranch.Divisor x.n)),
      BitScreenArithmeticCursor.scheduledInput x.n test x.B x.y x.L l=some (d,t) →
      Completed P time x (startAt x (turns x)) (finishNode big d) l t)
    (s : Step x.n) {o : Outcome x.n} {l t : List Bool}
    (h : fastPrepared x test pos s l=some (o,t)) :
    Completed P time x (start x s) o l t := by
  cases s with
  | one h' | prime h' | divide h' | compress h' =>
    simp only [fastPrepared,SmallFactorStreamedTrials.ret,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact bypass _ _
  | curves big comp =>
    letI : NeZero x.n := ⟨pos.ne'⟩
    obtain ⟨d,e,rfl⟩ := switched (BitScreenArithmeticCursor.scheduledInput x.n test x.B x.y x.L)
      (finishNode big) l t o h
    rw [start]
    exact curve big l t d e

theorem after (x : FastArgs) (pos : 0<x.n) (s : Step x.n) {o : Outcome x.n} {l t : List Bool}
    (h : fastPrepared x test pos s l=some (o,t)) :
    Completed loop (turns x*perTrial x+1) x (start x s) o l t := by
  refine after_case x pos ?_ ?_ s h
  · exact fun u v => ⟨[],rfl,bypass round (outcomeTree u) (turns x*perTrial x)⟩
  · intro ne big l t d e
    unfold BitScreenArithmeticCursor.scheduledInput at e
    unfold Completed
    exact afterCurves x big (perTrial x) (turns x) (lap_bound.choose_spec x) le_rfl (d:=d) (l:=l) (t:=t) e

def node : Draw.Block Pair.Port := (TreeIO.body prep).draw.seq loop

def total (x : FastArgs) (depth : ℕ) :=
  TreeIO.fee prep (initRoom x depth)+1+(turns x*perTrial x+1)
def nodePrice (B y L depth a : ℕ) := total ⟨a,y,L,B⟩ depth

theorem node_exec (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (B y L depth a : ℕ) (pos : 0<a) {o : Outcome a} {w t : List Bool}
    (h : BitScreenArithmeticCursor.nodeInput rh grh test B y L a pos w=some (o,t)) :
    ∃ used, w=used++t ∧ node.Exec (state (input B y L depth a) true) (state (outcomeTree o) false)
      used (nodePrice B y L depth a) := by
  let x := FastArgs.mk a y L B
  have eq : fastPrepared x test pos (initialStep rh grh x pos) =
      BitScreenArithmeticCursor.nodeInput rh grh test B y L a pos := by
    unfold initialStep BitScreenArithmeticCursor.nodeInput
    dsimp only [x]
    cases SmallFactorLiteralPrepare.prepareWith test (NativeLiteralPrimeTest.correct rh grh) a 0 pos <;> rfl
  rw [← eq] at h
  obtain ⟨u,e,r⟩ := after x pos _ h
  have upper := start_width x (initialStep rh grh x pos)
  have p := fire (prepared rh grh x depth pos)
    (Nat.add_le_add_right (Nat.add_le_add_left upper (width (source x depth))) (initVisits x))
  have g := p.draw.seq r
  rw [List.nil_append] at g
  exact ⟨u,e,g⟩

theorem node_paid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (B y L depth a : ℕ) (pos : 0<a) {o : Outcome a} {w t : List Bool}
    (h : BitScreenArithmeticCursor.nodeInput rh grh test B y L a pos w=some (o,t)) :
    ∃ used, w=used++t ∧ node.Paid (state (input B y L depth a) true) (state (outcomeTree o) false)
      used (2*nodePrice B y L depth a) := by
  obtain ⟨u,e,r⟩ := node_exec rh grh B y L depth a pos h
  exact ⟨u,e,r.paid⟩

/-! A uniform schedule bound for any nested cofactor. -/
def budget (p : FastArgs × ℕ) := fastWeight p.1+p.2.size

theorem extras : ∃ e : ℕ, ∀ (x : FastArgs) (d : ℕ),
    TreeIO.fee prep (initRoom x d)+2+2*(fastWeight x+2)^lap_bound.choose ≤
      (fastWeight x+d.size+2)^e := by
  have ct (i : ℕ) : Small budget (fun _ => i) := .const i
  have f : Small budget (fun p => fastWeight p.1) := Small.scale.mono (fun _ => Nat.le_add_right _ _)
  have n : Small budget (fun p => p.1.n.size) := f.mono fun _ => by unfold fastWeight;omega
  have y : Small budget (fun p => p.1.y.size) := f.mono fun _ => by unfold fastWeight;omega
  have l : Small budget (fun p => p.1.L.size) := f.mono fun _ => by unfold fastWeight;omega
  have b : Small budget (fun p => p.1.B) := f.mono fun _ => by unfold fastWeight;omega
  have d : Small budget (fun p => p.2.size) := Small.scale.mono (fun _ => Nat.le_add_left _ _)
  have req : Small budget (fun p => width (source p.1 p.2)) :=
    pair_small (pair_small (num_small b.bits) (pair_small (num_small y) (num_small l)))
      (pair_small (num_small d) (num_small n))
  have answer := (full_small f (terms_small f)).add ((ct 20).mul (n.add (ct 3)))
  have sch : Small budget (fun p => p.1.width) := ((n.add y).add l).add b.bits
  have cost : Small budget (fun p => prepareCost p.1.n 0) :=
    (prepareUnit_small n (ct (0:ℕ).size)).mono fun p => by simpa using prepare_unit p.1.n 0
  have v := (cost.add ((sch.add (ct 2)).pow (BitYSeed.exp fast_schedule))).add (ct 140)
  have fees := fee_small prep ((req.add answer).add v)
  obtain ⟨e,h⟩ := (fees.add (ct 2)).add ((ct 2).mul ((f.add (ct 2)).pow lap_bound.choose))
  exact ⟨e,fun x d => h (x,d)⟩

theorem total_bound (x : FastArgs) (d : ℕ) :
    total x d ≤ (fastWeight x+d.size+2)^extras.choose * fastScale x := by
  let v := (fastWeight x+2)^lap_bound.choose
  let f := TreeIO.fee prep (initRoom x d)
  have pp : 0<fastScale x := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (extras.choose_spec x d))
  change f+1+(turns x*((span x+2)*v)+1) ≤ (f+2+2*v)*fastScale x
  rw [Nat.add_mul (f+2)]
  have h : turns x*(span x+2)≤2*fastScale x := by
    change turns x*(span x+2) ≤ 2*((span x+1)*(turns x+1))
    nlinarith
  have g := Nat.mul_le_mul_right v h
  rw [Nat.mul_assoc (turns x),show 2*fastScale x*v=2*v*fastScale x by ring] at g
  have := Nat.le_mul_of_pos_right (f+2) pp
  omega

theorem node_bound : ∃ e : ℕ, ∀ B y L depth a h : ℕ, depth ≤ h → a ≤ h →
    nodePrice B y L depth a ≤ (B+y.size+L.size+h.size+h.size+2)^e * fastScale ⟨h,y,L,B⟩ := by
  refine ⟨extras.choose,?_⟩
  intro B y L depth a h hd ha
  have d := Nat.size_le_size hd
  have n := Nat.size_le_size ha
  apply (total_bound ⟨a,y,L,B⟩ depth).trans
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_left
    change a.size+y.size+L.size+B+depth.size+2 ≤ _
    omega
  · dsimp only [fastScale,FastEllipticSchedule.trials]
    gcongr

end BitTape.Elliptic
#print axioms BitTape.Elliptic.node_paid
#print axioms BitTape.Elliptic.node_bound
