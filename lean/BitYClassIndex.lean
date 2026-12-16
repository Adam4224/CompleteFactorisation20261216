module

public import BitYPreDigit
public import BitYPreScan
public import BitYMetadataRoots
public import KalaiBinaryClassCursor

@[expose] public section

/-! A finite index draw reuses the counted digit decoder. A short read
returns the current suffix, and a rejected full block advances it once. -/
namespace BitYClassIndex
open BitXCode BitYCost BitYPre
open KalaiExactCoin (readWord value)
open KalaiFactoredBits (readIndex)
open SmallFactorStreamedTrials (digitInput)
open BitYMetadata (clog_counted rootFee)
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def out : Option ℕ × List Bool → T
  | (none,w) => .pair .nil (.bits w)
  | (some n,w) => .pair (.pair (num n) .nil) (.bits w)

def draw := KalaiBinaryClassCursor.index

theorem step (m n : ℕ) (w : List Bool) :
    draw m (n+1) w =
      match digitInput (Nat.clog 2 m) w with
      | none => (none,w)
      | some (v,t) => if v.val<m then (some v.val,t) else draw m n t := by
  unfold draw KalaiBinaryClassCursor.index
  rw [readIndex]
  unfold digitInput SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead SmallFactorStreamedTrials.ret
  cases h : readWord (Nat.clog 2 m) w with
  | none => rfl
  | some p =>
    obtain ⟨v,t⟩ := p
    by_cases eq : value (Nat.clog 2 m) v < m <;> simp [eq]

def after : T :=
  let x := T.arg.fst.fst
  let t := T.arg.fst.snd
  let n := T.outer.fst.fst
  let m := T.outer.snd.snd.fst
  let retry := T.outer.snd.app ((predCode.app n).mk t)
  .branch .arg (T.nil.literal.mk T.outer.fst.snd)
    (.branch ((ltCode.app x).app m) retry ((x.mk T.nil.literal).mk t))

def loop : T :=
  let digit := (digitCode.app T.outer.snd).app T.arg.snd
  .branch T.arg.fst (T.nil.literal.mk T.arg.snd) (after.lam.app digit)

def state (m n : ℕ) (w : List Bool) :=
  T.pair (.pair (num n) (.bits w)) (.pair loop (.pair (num m) (num (Nat.clog 2 m))))
def unitFee (m n : ℕ) := digitPrice (Nat.clog 2 m)+38*m.size+15*n.size+160
def work (m n : ℕ) := n*unitFee m n+10

theorem run (m n : ℕ) (w : List Bool) :
    Within loop (state m n w) (out (draw m n w)) (work m n) := by
  induction n generalizing w with
  | zero =>
    have h : Within .arg (state m 0 w) (.pair .nil (.bits w)) 2 := .arg
    exact (h.left.no (Within.literal.mk h.right)).mono (by simp [work])
  | succ n ih =>
    let k := Nat.clog 2 m
    let e := state m (n+1) w
    have h : Within .arg e (.pair (num (n+1)) (.bits w)) 2 := .arg
    have b : Within T.outer.snd e (num k) 4 := Within.outer.right
    have rd := digit_counted b h.right
    dsimp only [k] at rd
    have inc : work m n + unitFee m (n+1) ≤ work m (n+1) := by
      have d : n.size ≤ (n+1).size := Nat.size_le_size (Nat.le_succ n)
      have z := Nat.mul_le_mul_left n (show unitFee m n ≤ unitFee m (n+1) by unfold unitFee; omega)
      unfold work
      rw [Nat.succ_mul n]
      omega
    apply Within.mono _ inc
    rw [step]
    cases d : digitInput (Nat.clog 2 m) w with
    | none =>
      rw [d] at rd
      exact (Within.positive h.left (Nat.succ_pos n) (.app .lam rd
        (Within.no Within.arg (Within.literal.mk Within.outer.left.right)))).mono
        (by unfold unitFee; omega)
    | some u =>
      obtain ⟨v,t⟩ := u
      rw [d] at rd
      let e' := T.pair (digitTree (some (v,t))) (.pair after e)
      have a : Within .arg e' (.pair (.pair (num v.val) (.bits t)) .nil) 2 := .arg
      have mod : Within T.outer.snd.snd.fst e' (num m) 6 := Within.outer.right.right.left
      have test := lt_apply a.left.left mod
      have lim := min_le_right v.val.size m.size
      dsimp only
      by_cases g : v.val < m
      · rw [decide_eq_true g] at test
        rw [ite_eq_left g]
        exact (Within.positive h.left (Nat.succ_pos n) (.app .lam rd
          (a.yes (test.yes ((a.left.left.mk Within.literal).mk a.left.right))))).mono
          (by unfold unitFee; omega)
      · rw [decide_eq_false g] at test
        rw [ite_eq_right g]
        have q : Within T.outer.fst.fst e' (num (n+1)) 5 := Within.outer.left.left
        have dec := pred_visit q
        rw [Nat.add_sub_cancel] at dec
        have r : Within T.outer.snd e' (.pair loop (.pair (num m) (num k))) 4 := Within.outer.right
        have tail := Within.app r (dec.mk a.left.right) (ih t)
        exact (Within.positive h.left (Nat.succ_pos n) (.app .lam rd (a.yes (test.no tail)))).mono
          (by unfold unitFee; omega)

open BitXCode (index)
def start : T :=
  let m := index 2
  let width := (clogCode.app (num 2).literal).app m
  (loop.literal.mk (m.mk width)).app ((index 1).mk .arg)

def code := start.lam.lam.lam
def saved (ρ : T) (m n : ℕ) :=
  T.pair start (.pair (num n) (.pair start.lam (.pair (num m) (.pair start.lam.lam ρ))))

def price (m n : ℕ) := work m n + rootFee m.size+30*m.size+120

theorem counted (m n : ℕ) (w : List Bool) (ρ : T) :
    Call (saved ρ m n) (.bits w) (out (draw m n w)) (price m n) := by
  let e := T.pair (.bits w) (saved ρ m n)
  have a := indexed 2 (ρ:=e) (x:=num m) rfl
  have b := indexed 1 (ρ:=e) (x:=num n) rfl
  have c := clog_counted (Within.literal (y:=num 2)) a
  have g := Within.mk (Within.literal (y:=loop)) (a.mk c)
  exact Call.body ((Within.app g (b.mk Within.arg) (run m n w)).mono (by unfold price; omega))

theorem repr (v : Option ℕ × List Bool) :
    RP (RO RN) (RL RB) v (out v) := by
  rcases v with ⟨_|i,t⟩
  · exact ⟨_,_,rfl,rfl,bool_bits t⟩
  · exact ⟨_,_,rfl,⟨_,rfl,rfl⟩,bool_bits t⟩

theorem rule (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => Arrow (RL RB) fun _ => RP (RO RN) (RL RB))
      KalaiBinaryClassCursor.index code ρ := by
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro w t h
  obtain rfl := BitYCoin.input_repr _ _ h
  obtain ⟨p,c,e,z⟩ := counted m n w ρ
  obtain ⟨rfl,rfl⟩ := T.pair.inj e
  exact ⟨_,z.value,repr _⟩

end BitYClassIndex
#print axioms BitYClassIndex.rule
