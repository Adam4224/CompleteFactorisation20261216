module

public import BitYSparseCancel

@[expose] public section

/-! Descending reduction. The counter is bounded by the initial
product length, and cancellation work is paid once per iteration. -/
namespace BitYSparseCode
open BitXCode BitYCost BitSparseScalarSlotTrace
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {B n m i j k w : ℕ} {x y z t p q r ρ : T} {a b f : Word}


def reduceTake : T := .mk (.fst .arg) (inc (.snd .arg))
def reduceOut : T := .mk (.fst .arg) (plus (.snd (index 1)) (.snd .arg))
def reduceStep : T :=
  .app (.lam reduceOut)
    (.app (.snd .outer)
      (.mk (.fst (index 1)) (.mk (.app predCode (.fst (.snd (index 1)))) (.fst .arg))))
def reduceBody : T :=
  .branch (.fst (.snd .arg))
    (.app (.lam reduceTake) (walk takeBody (.snd (.fst .arg)) (.snd (.snd .arg))))
    (.app (.lam reduceStep)
      (cancelCode (.fst (.fst .arg)) (.snd (.fst .arg))
        (.app predCode (.fst (.snd .arg))) (.snd (.snd .arg))))
def reduceCode (f w n a : T) : T :=
  .app (.lam reduceBody) (.mk (.mk f w) (.mk n a))
def reduceSteps (B n : ℕ) := (n+1)*(40*tick B)

theorem cancel_pos (f : Word) (w n : ℕ) (a : Word) : 1≤(cancelRun f w n a).2 := by
  unfold cancelRun
  simp only
  omega

theorem reduce_body (hf : RW f x) (ha : RW a y) (hw : w+n≤B)
    (ok : (reduceRun f w n a).2≤B) (ρ : T) :
    Priced RW reduceBody (push (.pair (.pair x (num w)) (.pair (num n) y)) reduceBody ρ)
      (reduceRun f w n a) (reduceSteps B (reduceRun f w n a).2) := by
  induction n generalizing a y with
  | zero =>
    let env := push (.pair (.pair x (num w)) (.pair .nil y)) reduceBody ρ
    have width : Within (.snd (.fst .arg)) env (num w) 4 := Within.arg.left.right
    simp only [reduceRun,num_zero] at ok ⊢
    obtain ⟨t,et,ht⟩ := take_word ha (show w≤B by omega) (show (takeRun w a).2≤B by omega)
      width Within.arg.right.right
    refine ⟨t,(Within.arg.right.left.no (Within.lam.app et
      (Within.arg.left.mk (inc_eval Within.arg.right ok)))).mono ?_,ht⟩
    simp only [steps,reduceSteps,Nat.add_mul,one_mul,mul_left_comm _ 3 (tick _),
      mul_left_comm _ 40 (tick _)]
    unfold tick
    omega
  | succ n ih =>
    let c := cancelRun f w n a
    let z := reduceRun f w n c.1
    change c.2+z.2≤B at ok
    let fw := T.pair x (num w)
    let args := T.pair fw (.pair (num (n+1)) y)
    let env := push args reduceBody ρ
    have ef : Within (.fst (.fst .arg)) env x 4 := Within.arg.left.left
    have en : Within (.fst (.snd .arg)) env (num (n+1)) 4 := Within.arg.right.left
    have prev := predB en (show n+1≤B by omega)
    obtain ⟨u,eu,hu⟩ := cancel_word hf ha (show w+n≤B by omega) (show c.2≤B by omega)
      ef Within.arg.left.right prev Within.arg.right.right
    obtain ⟨v,ev,hv⟩ := ih hu (by omega) (show z.2≤B by omega)
    let cu := T.pair u (num c.2)
    let step := push cu reduceStep env
    have pair := idx 1 args (env:=step) rfl
    have pred := predB pair.right.left (show n+1≤B by omega)
    have self : Within (.snd .outer) step (.pair reduceBody ρ) 4 := Within.outer.right
    have recd := self.app (pair.left.mk (pred.mk Within.arg.left)) ev
    let out := push (.pair v (num z.2)) reduceOut step
    have bill := plusB (idx 1 cu (env:=out) rfl).right Within.arg.right ok
    refine ⟨v,(Within.arg.right.left.positive (Nat.succ_pos n)
      (Within.lam.app eu (Within.lam.app recd (Within.arg.left.mk bill)))).mono ?_,hv⟩
    change _ ≤ reduceSteps B (c.2+z.2)
    unfold z c
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (cancel_pos f w n a))
    rw [hr]
    simp only [scaleSteps,reduceSteps,Nat.succ_eq_add_one,Nat.add_mul,one_mul,
      mul_left_comm _ 16 (tick _),mul_left_comm _ 40 (tick _)]
    unfold tick
    omega

theorem reduce_word {u : T} {l : ℕ} (hf : RW f x) (ha : RW a y) (hw : w+n≤B)
    (ok : (reduceRun f w n a).2≤B) (ef : Within p ρ x i) (ew : Within q ρ (num w) j)
    (en : Within r ρ (num n) k) (ea : Within u ρ y l) :
    Priced RW (reduceCode p q r u) ρ (reduceRun f w n a)
      (i+j+k+l+reduceSteps B (reduceRun f w n a).2+5) := by
  obtain ⟨t,et,ht⟩ := reduce_body hf ha hw ok ρ
  exact ⟨_,(Within.lam.app ((ef.mk ew).mk (en.mk ea)) et).mono (by omega),ht⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.reduce_word
