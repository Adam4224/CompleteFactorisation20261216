module

public import BitYRetainCoin

@[expose] public section

/-! The chain keeps the upper bound, lower bound and block limit fixed.
The sampled range can only shrink at a recursive call. -/
noncomputable section
namespace BitYRetain
open BitXCode BitYCost BitYPre
open BitXCode (index)
open KalaiBinaryClassCursor (FactorList factored)
open KalaiFactoredBits (executeTape readIndex readIndex_lt retainTape readIndex_asCoin asCoin)
open BitYClassIndex (draw)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {M m lo b t a j k u i l : ℕ} {ρ x y z : T} {w : List Bool}

def next : T :=
  let old := T.fst .outer
  let a := T.fst (.snd old)
  let f := T.snd .outer
  let M := T.fst (.snd (.snd f))
  let b := T.snd (.snd (.snd f))
  let lo := T.fst (.snd f)
  let t := T.app predCode (.fst old)
  let w := T.snd .arg
  let fail := T.mk (.literal .nil) w
  let done := T.app (.mk (.literal coin) (.mk lo a)) (drawCode M b w)
  let k := T.fst (.fst .arg)
  let p := T.app succCode k
  let u := T.app (.app mulCode a) p
  let go := fun v=>T.app f (.mk t (.mk v (.mk p w)))
  let more := T.app (.mk (.literal push) p) (go u)
  .branch (.fst .arg) fail (.branch k done
    (.branch (.app BitYArithmetic.primeCode p) (go a)
      (.branch (.app (.app leCode u) M) fail more)))

def loop : T :=
  let t := T.fst .arg
  let a := T.fst (.snd .arg)
  let m := T.fst (.snd (.snd .arg))
  let w := T.snd (.snd (.snd .arg))
  let M := T.fst (.snd .outer)
  let b := T.snd (.snd .outer)
  let fail := T.mk (.literal .nil) w
  .branch t fail (.branch (.app (.app leCode a) M) fail (.app (.lam next) (drawCode m b w)))

def params (lo M b : ℕ) := T.pair (num lo) (.pair (num M) (num b))
def state (t a m : ℕ) (w : List Bool) := T.pair (num t) (.pair (num a) (.pair (num m) (.bits w)))
def env (lo M b t a m : ℕ) (w : List Bool) :=
  T.pair (state t a m w) (.pair loop (params lo M b))

def mult := 1000000 * (NativeLiteralPrimeTest.constant + NativeLiteralPrimeTest.constant.size + 1)
def unit (M b t : ℕ) := 2*BitYClassIndex.price M b + mult*(M.size+1)^8 +
  2*(M.size*(64*M.size+60))+300*M.size+15*t.size+1200
def work (M b t : ℕ) := (t+1)*unit M b t

theorem mono (hm : m≤M) (b : ℕ) :
    BitYClassIndex.price m b ≤ BitYClassIndex.price M b := by
  have c := Nat.clog_mono_right 2 hm
  have d := Nat.size_le_size c
  have e := Nat.size_le_size hm
  unfold BitYClassIndex.price BitYClassIndex.work BitYClassIndex.unitFee digitPrice
    BitYCoin.price BitYMetadata.rootFee BitYMetadata.rootStep
  gcongr

theorem run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lo M b t a m : ℕ)
    (hm : m≤M) (w : List Bool) :
    Within loop (env lo M b t a m w)
      (result (endAt lo M b a (executeTape M b t a m w))) (work M b t) := by
  induction t generalizing a m w with
  | zero =>
    rw [executeTape]
    exact (Within.no Within.arg.left (Within.literal.mk Within.arg.right.right.right)).mono
      (by simp only [work]; unfold unit; omega)
  | succ t ih =>
    let e := env lo M b (t+1) a m w
    have args : Within .arg e (state (t+1) a m w) 2 := .arg
    have par : Within .outer e (params lo M b) 3 := .outer
    have ht := args.left
    have ha := args.right.left
    have hi := par.right.left
    have ok := le_apply ha hi
    have lim := min_le_right a.size M.size
    have inc : work M b t + unit M b (t+1) ≤ work M b (t+1) := by
      have u : unit M b t ≤ unit M b (t+1) := by
        have z : t.size≤(t+1).size := Nat.size_le_size (Nat.le_succ t)
        unfold unit
        omega
      unfold work
      rw [Nat.succ_mul (t+1)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ u) _
    apply Within.mono _ inc
    rw [executeTape]
    by_cases h : a≤M
    · rw [ite_eq_left h]
      rw [decide_eq_true h] at ok
      have rd := read args.right.right.left par.right.right args.right.right.right
      have cost := mono hm b
      have aw := Nat.size_le_size h
      let tail := (readIndex m b w).remaining
      dsimp only
      cases r : (readIndex m b w).value with
      | none =>
        change Within _ _ (BitYClassIndex.out ((readIndex m b w).value,tail)) _ at rd
        rw [r] at rd
        exact (ht.positive (Nat.succ_pos _) (ok.yes (Within.app Within.lam rd
          (Within.no Within.arg.left (Within.literal.mk Within.arg.right))))).mono (by unfold unit; omega)
      | some k =>
        change Within _ _ (BitYClassIndex.out ((readIndex m b w).value,tail)) _ at rd
        rw [r] at rd
        let d := T.pair (T.pair (.pair (num k) .nil) (.bits tail)) (.pair next e)
        have arg : Within .arg d (.pair (.pair (num k) .nil) (.bits tail)) 2 := .arg
        have os : Within (.fst .outer) d (state (t+1) a m w) 4 := Within.outer.left
        have f : Within (.snd .outer) d (.pair loop (params lo M b)) 4 := Within.outer.right
        have acc := os.right.left
        have mx := f.right.right.left
        have v := arg.left.left
        dsimp only
        by_cases zero : k=0
        · rw [ite_eq_left zero,finish]
          have rr := read mx f.right.right.right arg.right
          have c := Within.app (Within.mk Within.literal (f.right.left.mk acc)) rr (coin_run lo a (draw M b tail))
          rw [zero,num_zero] at v
          exact (ht.positive (Nat.succ_pos _) (ok.yes (Within.app Within.lam rd
            (arg.left.yes (v.no c))))).mono (by unfold unit; omega)
        rw [ite_eq_right zero]
        have lt := (Nat.succ_le_of_lt (readIndex_lt m b w r)).trans hm
        have kw := Nat.size_le_size ((Nat.le_succ k).trans lt)
        have jw : (k+1).size≤M.size := Nat.size_le_size lt
        have p := succ_apply v
        have test : Within (.app BitYArithmetic.primeCode (.app succCode (.fst (.fst .arg)))) d
            (.bit (NativeLiteralPrimeTest.test (k+1)))
            (4+15*k.size+6+BitYArithmetic.primePrice (k+1).size) := by
          obtain ⟨_,le,ev⟩ := p
          exact Within.mono (BitYArithmetic.prime_counted ev) (by omega)
        have pr := (BitYArithmetic.primePrice_bound (k+1).size).trans
          (Nat.mul_le_mul_left mult (Nat.pow_le_pow_left (Nat.add_le_add_right jw 1) 8))
        have pred := pred_visit os.left
        rw [Nat.add_sub_cancel] at pred
        have mul := mul_apply acc p
        have bound := Nat.mul_le_mul aw (Nat.add_le_add_right (Nat.mul_le_mul_left 64 jw) 60)
        have size := min_le_right (a*(k+1)).size M.size
        by_cases prime : (k+1).Prime
        · rw [ite_eq_left prime]
          rw [(NativeLiteralPrimeTest.correct rh grh _).mpr prime] at test
          have check := le_apply mul mx
          by_cases enough : a*(k+1)≤M
          · rw [ite_eq_left enough]
            rw [decide_eq_true enough] at check
            have recurse := Within.app f (pred.mk (mul.mk (p.mk arg.right))) (ih _ _ lt tail)
            have c := Within.app (Within.mk Within.literal p) recurse
              (push_run (k+1) (endAt lo M b (a*(k+1)) (executeTape M b t (a*(k+1)) (k+1) tail)))
            rw [←prepend] at c
            exact (ht.positive (Nat.succ_pos _) (ok.yes (Within.app Within.lam rd
              (arg.left.yes (v.positive (Nat.pos_of_ne_zero zero) (test.yes (check.yes c))))))).mono
              (by unfold unit; omega)
          · rw [ite_eq_right enough]
            rw [decide_eq_false enough] at check
            exact (ht.positive (Nat.succ_pos _) (ok.yes (Within.app Within.lam rd
              (arg.left.yes (v.positive (Nat.pos_of_ne_zero zero)
                (test.yes (check.no (Within.literal.mk arg.right)))))))).mono (by unfold unit; omega)
        · rw [ite_eq_right prime]
          have no : NativeLiteralPrimeTest.test (k+1)=false :=
            Bool.eq_false_iff.mpr (fun h=>prime ((NativeLiteralPrimeTest.correct rh grh _).mp h))
          rw [no] at test
          have recurse := Within.app f (pred.mk (acc.mk (p.mk arg.right))) (ih a _ lt tail)
          exact (ht.positive (Nat.succ_pos _) (ok.yes (Within.app Within.lam rd
            (arg.left.yes (v.positive (Nat.pos_of_ne_zero zero) (test.no recurse)))))).mono
            (by unfold unit; omega)
    · rw [ite_eq_right h]
      rw [decide_eq_false h] at ok
      exact (ht.positive (Nat.succ_pos _) (ok.no (Within.literal.mk args.right.right.right))).mono
        (by unfold unit; omega)

end BitYRetain
