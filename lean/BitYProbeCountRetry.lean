module

public import BitYProbeCountTrace

@[expose] public section

/-! Tail selection and paid retries. Each recursion is guarded by a
successfully decoded packet followed by an actual rejected report. -/
namespace BitYProbeCount
open BitXCode BitYCost BitProbePaidLoops
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
variable {α β : Type} {Q : Rel β} {word : List Bool → Option (α × List Bool)}
  {report : α → Option β × ℕ} {u v x y ρ : T} {i j k fee K P : ℕ} {bits : List Bool}

def add (x y : T) : T := .app (.app addCode x) y

theorem plus {a b : ℕ} (h : Within x ρ (num a) i) (g : Within y ρ (num b) j) :
    Within (add x y) ρ (num (a+b)) (i+j+15*a.size+64*b.size+24) := by
  obtain ⟨_,hi,ei⟩ := h
  obtain ⟨_,hj,ej⟩ := g
  exact Within.mono (BitYArithmetic.add_counted ei ej) (by omega)

theorem succ {a : ℕ} (h : Within x ρ (num a) i) :
    Within (.app succCode x) ρ (num (a+1)) (i+15*a.size+6) := by
  obtain ⟨_,hi,ei⟩ := h
  exact Within.mono (BitYArithmetic.succ_counted ei) (by omega)

theorem pred {a : ℕ} (h : Within x ρ (num (a+1)) i) :
    Within (.app predCode x) ρ (num a) (i+15*(a+1).size+6) := by
  obtain ⟨_,hi,ei⟩ := h
  have ev := BitYArithmetic.pred_counted ei
  rw [Nat.add_sub_cancel] at ev
  exact Within.mono ev (by omega)

def combine : T := .mk (.fst (.fst .arg)) (add (.snd .arg) (.snd (.fst .arg)))

def onReport : T :=
  let frame := T.snd (.snd .outer)
  let stat := T.snd (.snd (.fst frame))
  let fee := T.fst (.snd stat)
  let charge := T.app succCode (add fee (.snd .arg))
  let k := T.fst (.fst frame)
  let tail := T.snd (.fst (.fst .outer))
  let next := T.app (.snd frame) (.mk (.app predCode k) (.mk tail stat))
  .branch (.fst .arg)
    (.app (.lam combine) (.mk next charge))
    (.mk (.mk (.mk (.fst .arg) tail) (.literal .nil)) charge)

def onRead : T :=
  let stat := T.snd (.snd (.fst .outer))
  let fee := T.fst (.snd stat)
  let rep := T.snd (.snd stat)
  .branch .arg (.mk (.literal .nil) (.app succCode fee))
    (.app (.lam onReport) (.app rep (.fst (.fst .arg))))

def retry : T :=
  let bits := T.fst (.snd .arg)
  let read := T.fst (.snd (.snd .arg))
  .branch (.fst .arg)
    (.mk (.mk (.mk (.literal .nil) bits) (.literal .nil)) (.literal (num 1)))
    (.app (.lam onRead) (.app read bits))

def retryFrame (k : ℕ) (bits : List Bool) (u : T) (fee : ℕ) (v c : T) :=
  T.pair (.pair (num k) (.pair (.bits bits) (.pair u (.pair (num fee) v)))) (.pair retry c)

def stepCost (k fee K P : ℕ) := 2*K+200*(k.size+fee.size+P.size+1)+1100

def retryCost (k fee K P : ℕ) := k*stepCost k fee K P+16

theorem retryCost_step (k fee K P : ℕ) :
    retryCost k fee K P + stepCost (k+1) fee K P ≤ retryCost (k+1) fee K P := by
  have h : stepCost k fee K P ≤ stepCost (k+1) fee K P := by
    unfold stepCost
    have := Nat.size_le_size (show k ≤ k+1 by omega)
    omega
  have := Nat.mul_le_mul_left k h
  unfold retryCost
  rw [Nat.succ_mul]
  omega

theorem result_bits (h : ∀ a, (report a).2 ≤ P) :
    (first word fee report k bits).2.size ≤ k.size+fee.size+P.size+4 := by
  have lim := Nat.size_le_size (first_bound word fee report k bits P h)
  have h1 := BitYArithmetic.size_add fee P
  have h2 := BitYArithmetic.size_add (fee+P) 1
  have h3 := BitYArithmetic.size_mul k (fee+P+1)
  have h4 := BitYArithmetic.size_add (k*(fee+P+1)) 1
  rw [Nat.size_one] at h2 h4
  omega


theorem retry_count (chain : Chain Q word report u v K k bits) (h : ∀ a, (report a).2 ≤ P)
    (fee : ℕ) (c : T) :
    ∃ z, Within retry (retryFrame k bits u fee v c) z (retryCost k fee K P) ∧
      RRun Q (first word fee report k bits) z := by
  induction k generalizing bits with
  | zero =>
    rw [first]
    refine ⟨.pair (.pair (.pair .nil (.bits bits)) .nil) (num 1),?_,
      _,_,rfl,⟨_,rfl,_,_,rfl,rfl,bool_bits _⟩,rfl⟩
    unfold retryFrame
    rw [num_zero]
    exact (Within.no Within.arg.left
      (((Within.literal.mk Within.arg.right.left).mk .literal).mk .literal)).mono
      (by simp [retryCost])
  | succ k ih =>
    rw [Chain] at chain
    obtain ⟨⟨t,et,ht⟩,next⟩ := chain
    rw [first]
    let env := retryFrame (k+1) bits u fee v c
    have start : Within .arg env
        (.pair (num (k+1)) (.pair (.bits bits) (.pair u (.pair (num fee) v)))) 2 := .arg
    have got := et.run start.right.right.left start.right.left
    have lim := retryCost_step k fee K P
    rcases hw : word bits with _ | ⟨a,tail⟩ <;> rw [hw] at ht
    · change t = .nil at ht
      subst t
      refine ⟨.pair .nil (num (fee+1)),?_,_,_,rfl,rfl,rfl⟩
      refine (start.left.positive (Nat.succ_pos k)
        (Within.app .lam got (Within.no Within.arg
          (Within.literal.mk (succ Within.outer.left.right.right.right.left))))).mono ?_
      unfold stepCost at lim
      omega
    obtain ⟨r,o,rfl,er,ho⟩ := ht
    let tmp := T.pair (.pair (.pair r (.bits tail)) .nil) (.pair onRead env)
    have carg : Within .arg tmp (.pair (.pair r (.bits tail)) .nil) 2 := .arg
    have ret := er.run Within.outer.left.right.right.right.right carg.left.left
    let ctx := T.pair (.pair o (num (report a).2)) (.pair onReport tmp)
    have arg : Within .arg ctx (.pair o (num (report a).2)) 2 := .arg
    have src : Within (.snd (.snd .outer)) ctx env 5 := Within.outer.right.right
    have stat := src.left.right.right
    have tail' : Within (.snd (.fst (.fst .outer))) ctx (.bits tail) 6 :=
      Within.outer.left.left.right
    have fee' := succ (plus stat.right.left arg.right)
    have amt := Nat.size_le_size (h a)
    have m1 := BitYArithmetic.size_add fee (report a).2
    dsimp only
    cases ha : (report a).1 with
    | some b =>
      rw [ha] at ho
      obtain ⟨y,rfl,hy⟩ := ho
      refine ⟨.pair (.pair (.pair (.pair y .nil) (.bits tail)) .nil)
        (num (fee+(report a).2+1)),?_,_,_,rfl,
        ⟨_,rfl,_,_,rfl,⟨_,rfl,hy⟩,bool_bits _⟩,rfl⟩
      refine (start.left.positive (Nat.succ_pos k) (Within.app .lam got
        (Within.yes carg (Within.app .lam ret (Within.yes arg.left
          (((arg.left.mk tail').mk .literal).mk fee')))))).mono ?_
      unfold stepCost at lim
      omega
    | none =>
      rw [ha] at ho
      change o = .nil at ho
      subst o
      obtain ⟨z,ez,hz⟩ := ih (next a tail hw ha)
      obtain ⟨a',_,rfl,hr,rfl⟩ := hz
      have nextCall := Within.app src.right ((pred src.left.left).mk (tail'.mk stat)) ez
      have m2 := BitYArithmetic.size_add (fee+(report a).2) 1
      rw [Nat.size_one] at m2
      have m3 := result_bits (word:=word) (fee:=fee) (k:=k) (bits:=tail) h
      have cmp := Nat.size_le_size (show k ≤ k+1 by omega)
      refine ⟨.pair a' (num (fee+(report a).2+1+(first word fee report k tail).2)),?_,
        _,_,rfl,hr,rfl⟩
      refine (start.left.positive (Nat.succ_pos k) (Within.app .lam got
        (Within.yes carg (Within.app .lam ret (Within.no arg.left
          (Within.app .lam (nextCall.mk fee') (Within.arg.left.left.mk
            (plus Within.arg.right Within.arg.left.right)))))))).mono ?_
      unfold stepCost at lim
      omega

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.retry_count
