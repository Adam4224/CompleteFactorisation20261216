module

public import BitYSparseAfter

@[expose] public section

/-! The executable packed trial. The counter bound is the source trial
quote plus room for the initial observation count. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

variable {fw : Table m (List (Fin c))} {bw : Table c (List (Fin m))}
    {d v : Vector m w} {e : Vector c w}
open BitSparsePaidKrylov (observe replay dot combine step)
variable {u : Vector m w} {B : ℕ}
open BitSparsePaidScan (zero trim)
open BitSparseCorePrice.Recovery (shape Tape)
open BitSparsePaidRecover (recover Good)
open BitSparsePaidTrial (trial budget)
open BitSparsePaidCheck (check)
variable {i : Fin m} {a : Tape w}

def trialArgs (x : T) (i : ℕ) (y z : T) := T.pair (.pair x (.pair (num i) y)) z

def trialEnd : T :=
  walk afterBody (.fst (index 2)) (.mk (.fst .arg) (plus (fee (index 1)) (fee .arg)))
def trialRec : T := .app (.lam trialEnd)
  (walk recoverBody (.mk (argW (params (index 1))) (argA (params (index 1)))) (.mk (argM (params (index 1))) (.fst .arg)))
def trialBody : T := .app (.lam trialRec)
  (walk observeBody (.mk (params .arg) (.snd .arg))
    (.mk (twice (argM (params .arg))) (.snd (.snd (.fst .arg)))))

def trialClock (m c w S L : ℕ) := 2*m+budget m c (S+L) w
def trialCost (m c w S L : ℕ) :=
  let B := trialClock m c w S L
  (2*m+1)*observeCost m c w S L B+recoveryCost m w+afterCost m c w S L B+2*tick B+96

theorem trial_counted (valid : Good w f) (wp : 0<w) (h : Ready f fw bw d e x)
    (hv : RVector m w v y) (hu : RVector m w u z) (i : Fin m) (ρ : T) :
    let ans := trial f valid wp fw bw i d e v u
    ∃ r,Within trialBody (push (trialArgs x i.val y z) trialBody ρ) (paid r ans.work)
      (trialCost m c w (edges fw.get).length (edges bw.get).length) ∧
      RO BinaryRows ans.value r := by
  let B := trialClock m c w (edges fw.get).length (edges bw.get).length
  let hf := good_length valid
  let A := observed valid fw bw d e v u
  let R := recovered valid wp fw bw i d e v u
  let V := trial f valid wp fw bw i d e v u
  have enough : V.work≤B := V.fits.trans (Nat.le_add_left _ _)
  have ok : (afterTrial hf fw bw i d e v R.value (A.work+R.work)).2≤B := by
    rw [←trial_model]
    exact enough
  have long : 2*m≤B := Nat.le_add_right _ _
  let args := trialArgs x i.val y z
  let env := push args trialBody ρ
  have cap : Within .arg env args 2 := Within.arg
  have room : A.work≤B := by
    have below := A.fits
    apply below.trans
    dsimp only [B,trialClock,budget,BitSparsePaidKrylov.edges]
    omega
  obtain ⟨t,et,ht⟩ := observe_body hf h hu hv long room env
  have count := twice_eval (h.em cap.left.left) long
  have ra := Within.lam.app ((cap.left.left.mk cap.right).mk (count.mk cap.left.right.right)) et
  rw [←(observe f hf fw bw d e u (2*m) v).agrees] at ht
  let ta := paid t A.work
  let sub := push ta trialRec env
  have arg := (idx 1 args (env:=sub) rfl).left.left
  have wf := (h.ew arg).mk arg.fst.snd.snd
  obtain ⟨l,el,hl⟩ := recover_counted valid wp (Nat.zero_lt_of_lt i.isLt)
    (obs_len hf fw bw d e u v) h.hf ht sub
  have rr := Within.lam.app (wf.mk ((h.em arg).mk Within.arg.left)) el
  let out := push (paid l R.work) trialEnd sub
  obtain ⟨le,q,eq,hq⟩ := after_body hf h hv hl (fun _ hit=>recovered_len (i:=i) valid wp hit) ok out
  have bill := plusB (idx 1 ta (env:=out) rfl).right.left Within.arg.right.left le
  have ret := Within.lam.app ((idx 2 args (env:=out) rfl).left.mk (Within.arg.left.mk bill)) eq
  have raw : Checked trialBody env (afterTrial hf fw bw i d e v R.value (A.work+R.work))
      (trialCost m c w (edges fw.get).length (edges bw.get).length) := by
    exact ⟨_,(Within.lam.app ra (Within.lam.app rr ret)).mono (by dsimp only [trialCost,B]; omega),hq⟩
  rw [←trial_model] at raw
  exact raw

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.trial_counted
