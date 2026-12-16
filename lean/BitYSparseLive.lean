module

public import BitYSparseCoreCases

@[expose] public section

/-! In the live branch the four packet buffers are materialized once.
The resulting vectors and seed are retained throughout the trial. -/
namespace BitYSparseCore
open BitXCode BitYCost BitYSparseCode
open BitSparseCorePrice (Packed Vector)
open BitSparseLiveReserve (Mounted)
open BitSparsePackedPacket (Packet Buffer load loadCost)
open BitSparsePaidMounted (core coreBudget)
open SparseSolverField (width)
open SparseSequentialProducts (edges)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {m c n w i j k : ℕ} {x y z p q r ρ : T}
variable {M : Mounted m c} {a : Packet m c (width m)}
open BitSparseSeedClock (seed)
open BitSparsePaidTrial (trial)
open BitSparsePaidRecover (Good)
open SparseBitPolynomial (Word)

def liveArgs (m c w : ℕ) (x y f : T) (fee : ℕ) :=
  T.pair (.pair (.pair (num m) (num c)) (.pair (num w) f)) (.pair (.pair x y) (num fee))
def pkt (p : T) : T := .snd (argB p)
def supports (p : T) : T := .fst (argB p)
def liveBill : T :=
  plus (plus (plus (plus (plus (plus (argV (index 5)) (fee (index 4))) (fee (index 3)))
    (fee (index 2))) (fee (index 1))) (fee .arg)) (lit 10)
def liveOut : T := receipt (.fst .arg) liveBill
def liveTrial : T := .app (.lam liveOut) (.app (.lam trialBody)
  (.mk (.mk
    (.mk (.fst (index 4))
      (.mk (.mk (.fst (supports (index 4))) (.fst (.snd (supports (index 4)))))
        (.mk (.fst (index 3)) (.fst (index 2)))))
    (.mk (.fst (pkt (index 4))) (.fst (index 1)))) (.fst .arg)))
def liveTest : T := .app (.lam liveTrial)
  (loadCode (argM (index 3)) (argW (index 3)) (.fst (.snd (.snd (.snd (.snd (pkt (index 3))))))))
def liveVector : T := .app (.lam liveTest)
  (loadCode (argM (index 2)) (argW (index 2)) (.fst (.snd (.snd (.snd (pkt (index 2)))))))
def liveRight : T := .app (.lam liveVector)
  (loadCode (argC (index 1)) (argW (index 1)) (.fst (.snd (.snd (pkt (index 1))))))
def liveBody : T := .app (.lam liveRight)
  (loadCode (argM .arg) (argW .arg) (.fst (.snd (pkt .arg))))
def liveCost (m c S w : ℕ) :=
  3*loadTime m w+loadTime c w+trialCost m c w S S+6*tick (coreBudget m c S w)+480

theorem live_counted {f : Word} (hm : RMount m c M x) (hp : RPacket m c (width m) a y)
    (h : RW f z) (inside : a.mark<m) (eq : (seed m).1=some f) (ρ : T) :
    ∃ t,Within liveBody (push (liveArgs m c (width m) x y z (seed m).2) liveBody ρ)
      (paid t (core M a).work) (liveCost m c M.visits (width m)) ∧ RO BinaryRows (core M a).value t := by
  let w := width m
  let B := coreBudget m c M.visits w
  let D := load a.left
  let E := load a.right
  let V := load a.vector
  let U := load a.test
  let i : Fin m := ⟨a.mark,inside⟩
  have pos := Nat.zero_lt_of_lt inside
  have wp := SparseSolverField.width_pos pos
  have valid := marked_seed pos eq
  let R := trial f valid wp M.forward M.backward i D.value E.value V.value U.value
  obtain ⟨val,work⟩ := core_live M a inside eq
  have ok : (seed m).2+D.work+E.work+V.work+U.work+R.work+10≤B :=
    work.symm.le.trans (core M a).fits
  let args := liveArgs m c w x y z (seed m).2
  let env := push args liveBody ρ
  have cap : Within .arg env args 2 := Within.arg
  obtain ⟨d,ed,hd⟩ := load_counted hp.2.1 cap.left.left.left cap.left.right.left
    cap.right.left.right.snd.fst
  let td := paid d D.work
  let s1 := push td liveRight env
  have c1 := idx 1 args (env:=s1) rfl
  obtain ⟨e,ee,he⟩ := load_counted hp.2.2.1 c1.left.left.right c1.left.right.left
    c1.right.left.right.snd.snd.fst
  let te := paid e E.work
  let s2 := push te liveVector s1
  have c2 := idx 2 args (env:=s2) rfl
  obtain ⟨v,ev,hv⟩ := load_counted hp.2.2.2.1 c2.left.left.left c2.left.right.left
    c2.right.left.right.snd.snd.snd.fst
  let tv := paid v V.work
  let s3 := push tv liveTest s2
  have c3 := idx 3 args (env:=s3) rfl
  obtain ⟨u,eu,hu⟩ := load_counted hp.2.2.2.2.1 c3.left.left.left c3.left.right.left
    c3.right.left.right.snd.snd.snd.snd.fst
  let tu := paid u U.work
  let s4 := push tu liveTrial s3
  have c4 := idx 4 args (env:=s4) rfl
  have mount := c4.right.left.left
  have setup := c4.left.mk ((mount.fst.mk mount.snd.fst).mk
    ((idx 3 td (env:=s4) rfl).left.mk (idx 2 te (env:=s4) rfl).left))
  have mark := c4.right.left.right.fst
  rw [show y.left=num a.mark from hp.1] at mark
  have vst := idx 1 tv (env:=s4) rfl
  have trialInput := (setup.mk (mark.mk vst.left)).mk Within.arg.left
  let block := T.pair (.pair (.pair (num m) (num c)) (.pair (num w) z))
    (.pair (.pair x.left x.right.left) (.pair d e))
  have ready : Ready f M.forward M.backward D.value E.value block :=
    ⟨rfl,rfl,rfl,h,hm.1,hm.2.1,hd,he⟩
  obtain ⟨r,er,hr⟩ := trial_counted valid wp ready hv hu i s4
  have le : (edges M.forward.get).length≤M.visits := (Nat.le_add_right _ _).trans_eq M.counted.symm
  have lt : (edges M.backward.get).length≤M.visits := (Nat.le_add_left _ _).trans_eq M.counted.symm
  have run := Within.lam.app trialInput (er.mono (trial_mono le lt))
  let out := push (paid r R.work) liveOut s4
  have b1 := plusB (idx 5 args (env:=out) rfl).right.right
    (idx 4 td (env:=out) rfl).right.left (show (seed m).2+D.work≤B by omega)
  have b2 := plusB b1 (idx 3 te (env:=out) rfl).right.left (show (seed m).2+D.work+E.work≤B by omega)
  have b3 := plusB b2 (idx 2 tv (env:=out) rfl).right.left
    (show (seed m).2+D.work+E.work+V.work≤B by omega)
  have b4 := plusB b3 (idx 1 tu (env:=out) rfl).right.left
    (show (seed m).2+D.work+E.work+V.work+U.work≤B by omega)
  have b5 := plusB b4 Within.arg.right.left
    (show (seed m).2+D.work+E.work+V.work+U.work+R.work≤B by omega)
  have ret := paid_eval Within.arg.left (plusB b5 .literal ok)
  rw [work,val]
  refine ⟨r,(Within.lam.app ed (Within.lam.app ee (Within.lam.app ev
    (Within.lam.app eu (Within.lam.app run ret))))).mono ?_,hr⟩
  unfold liveCost B w
  omega

end BitYSparseCore
set_option linter.hashCommand false in
#print axioms BitYSparseCore.live_counted
