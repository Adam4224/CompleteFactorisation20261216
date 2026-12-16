module

public import BitYSparseTrialCases

@[expose] public section

/-! The nontrivial trial branch trims a returned polynomial, replays it
and checks the resulting vector. Only reached work counters are added. -/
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

def tailFee (w : T) := times (lit 20) (inc w)
theorem tail_fee {p : T} (ew : Within p ρ (num w) n) (ok : 20*(w+1)≤B) :
    Within (tailFee p) ρ (num (20*(w+1))) (n+4*tick B) := by
  have le : w+1≤B := by omega
  have := Nat.size_le_size le
  apply (times_eval (Within.literal (y:=num 20)) (inc_eval ew le)).mono
  rw [show Nat.size 20=5 by decide]
  unfold tick
  omega

def params (p : T) := T.fst (.fst p)
def lastOut : T :=
  receipt (.fst .arg) (plus (plus (plus (plus (argV (index 3))
    (fee (index 2))) (fee (index 1))) (fee .arg)) (tailFee (argW (params (index 3)))))
def lastCheck : T := .app (.lam lastOut)
  (checkCode (argM (params (index 2))) (argC (params (index 2))) (argW (params (index 2)))
    (.snd (argB (params (index 2)))) (.fst (.snd (.fst (index 2)))) (.fst .arg))
def lastReplay : T := .app (.lam lastCheck)
  (walk replayBody (params (index 1)) (.mk (.fst .arg) (.snd (.snd (.fst (index 1))))))
def lastBody : T := .app (.lam lastReplay)
  (walk trimBody (argW (params .arg)) (.snd (argB .arg)))

def lastCost (m c w S L B : ℕ) :=
  (B+1)*unitTime w B+((2*m+1)*replayCost m c w S L B+replayBase m w B)+
    checkCost m c L w+8*tick B+210

theorem last_body (hf : f.length≤w+1) (h : Ready f fw bw d e x)
    (hv : RVector m w v y) (ha : TapeRep w a z) (small : a.length≤2*m+1)
    (ok : (lastTrial hf fw bw i d e v a n).2≤B) (ρ : T) :
    n≤B ∧ Checked lastBody
      (push (.pair (.pair x (.pair (num i.val) y)) (.pair z (num n))) lastBody ρ)
      (lastTrial hf fw bw i d e v a n)
      (lastCost m c w (edges fw.get).length (edges bw.get).length B) := by
  let T' := trim a.tail
  let Z := replay f hf fw bw d e T'.value v
  let C := check bw i Z.value
  change n+T'.work+Z.work+C.work+20*(w+1)≤B at ok
  have short : T'.value.length≤2*m+1 := by
    rw [T'.agrees,BitSparseCorePrice.Recovery.trim]
    split <;> simp [List.length_take]; omega
  let args := T.pair (.pair x (.pair (num i.val) y)) (.pair z (num n))
  let env := push args lastBody ρ
  have cap : Within .arg env args 2 := Within.arg
  have le : T'.work≤B := by omega
  obtain ⟨t,et,ht⟩ := trim_body (tape_tail ha) le env
  have tbound := et.mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))
  have rt := Within.lam.app ((h.ew cap.left.left).mk cap.right.left.snd) tbound
  let tc := paid t T'.work
  let s1 := push tc lastReplay env
  have c1 := idx 1 args (env:=s1) rfl
  obtain ⟨r,er,hr⟩ := replay_body hf h ht hv (show Z.work≤B by omega) s1
  have rbound := er.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ short) _)
  have rr := Within.lam.app (c1.left.left.mk (Within.arg.left.mk c1.left.right.right)) rbound
  rw [←(replay f hf fw bw d e T'.value v).agrees] at hr
  let rc := paid r Z.work
  let s2 := push rc lastCheck s1
  have c2 := idx 2 args (env:=s2) rfl
  have setup := c2.left.left
  obtain ⟨q,eq,hq⟩ := check_counted (a:=i) h.hbw hr (h.em setup) (h.ec setup)
    (h.ew setup) setup.snd.fst.snd c2.left.right.left Within.arg.left
  let out := push (paid q C.work) lastOut s2
  have c3 := idx 3 args (env:=out) rfl
  have tail := tail_fee (h.ew c3.left.left) (show 20*(w+1)≤B by omega)
  have b1 := plusB c3.right.right (idx 2 tc (env:=out) rfl).right.left
    (show n+T'.work≤B by omega)
  have b2 := plusB b1 (idx 1 rc (env:=out) rfl).right.left
    (show n+T'.work+Z.work≤B by omega)
  have b3 := plusB b2 Within.arg.right.left (show n+T'.work+Z.work+C.work≤B by omega)
  have ret := paid_eval Within.arg.left (plusB b3 tail ok)
  exact ⟨by omega,_,(Within.lam.app rt (Within.lam.app rr
    (Within.lam.app eq ret))).mono (by simp only [lastCost,Nat.succ_eq_add_one]; omega),hq⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.last_body
