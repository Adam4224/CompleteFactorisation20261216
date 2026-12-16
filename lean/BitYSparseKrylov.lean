module

public import BitYSparseReplay

@[expose] public section

/-! Compiler-facing adapters for the two Krylov loops. Both programs
operate on the same representations as the compiled caller, including
the returned work fields. The price includes all tree reads in the
closed body. -/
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
variable {tf tfw tbw td te tu tp tv : T}

def observeKernel : T :=
  walk observeBody (.mk (mount (index 11) (index 10) (index 9) (index 8) (index 6) (index 5) (index 4) (index 3))
    (index 2)) (.mk (index 1) (index 0))

def replayKernel : T :=
  walk replayBody (mount (index 10) (index 9) (index 8) (index 7) (index 5) (index 4) (index 3) (index 2))
    (.mk (index 1) (index 0))

def observation (m c w S L n : ℕ) :=
  (n+1)*observeCost m c w S L (n+(n*step m c (S+L) w+1))+200

def playback (m c w S L n : ℕ) :=
  let B := n*step m c (S+L) w+(m*(w+1)+4*m)
  n*replayCost m c w S L B+replayBase m w B+200

theorem observe_counted (hf : f.length≤w+1) (h : RW f tf)
    (hfw : RSupport m c fw tfw) (hbw : RSupport c m bw tbw)
    (hd : RVector m w d td) (he : RVector c w e te)
    (hu : RVector m w u tu) (hv : RVector m w v tv)
    (em : Within (index 11) ρ (num m) 24)
    (ec : Within (index 10) ρ (num c) 22)
    (ew : Within (index 9) ρ (num w) 20)
    (ef : Within (index 8) ρ tf 18)
    (efw : Within (index 6) ρ tfw 14)
    (ebw : Within (index 5) ρ tbw 12)
    (ed : Within (index 4) ρ td 10)
    (ee : Within (index 3) ρ te 8)
    (eu : Within (index 2) ρ tu 6)
    (en : Within (index 1) ρ (num n) 4)
    (ev : Within (index 0) ρ tv 2) :
    ∃ t,Within observeKernel ρ t
      (observation m c w (edges fw.get).length (edges bw.get).length n) ∧
      RR (RL (RPacked w)) (observe f hf fw bw d e u n v) t := by
  have cap := ((em.mk ec).mk (ew.mk ef)).mk ((efw.mk ebw).mk (ed.mk ee))
  have ready : Ready f fw bw d e (.pair (.pair (.pair (num m) (num c)) (.pair (num w) tf))
      (.pair (.pair tfw tbw) (.pair td te))) :=
    ⟨rfl,rfl,rfl,h,hfw,hbw,hd,he⟩
  let b := n*step m c (BitSparsePaidKrylov.edges fw bw) w+1
  obtain ⟨_,et,ht⟩ := observe_body hf ready hu hv (Nat.le_add_right n b)
    ((observe f hf fw bw d e u n v).fits.trans (Nat.le_add_left _ _)) ρ
  have run := Within.lam.app ((cap.mk eu).mk (en.mk ev)) et
  exact ⟨_,run.mono (by unfold observation b BitSparsePaidKrylov.edges; omega),
    paid_rep _ ht⟩

theorem replay_counted {p : List (Packed w)} (hf : f.length≤w+1) (h : RW f tf)
    (hfw : RSupport m c fw tfw) (hbw : RSupport c m bw tbw)
    (hd : RVector m w d td) (he : RVector c w e te)
    (hp : RL (RPacked w) p tp) (hv : RVector m w v tv)
    (em : Within (index 10) ρ (num m) 22)
    (ec : Within (index 9) ρ (num c) 20)
    (ew : Within (index 8) ρ (num w) 18)
    (ef : Within (index 7) ρ tf 16)
    (efw : Within (index 5) ρ tfw 12)
    (ebw : Within (index 4) ρ tbw 10)
    (ed : Within (index 3) ρ td 8)
    (ee : Within (index 2) ρ te 6)
    (ep : Within (index 1) ρ tp 4)
    (ev : Within (index 0) ρ tv 2) :
    ∃ t,Within replayKernel ρ t
      (playback m c w (edges fw.get).length (edges bw.get).length p.length) ∧
      RR (RVector m w) (replay f hf fw bw d e p v) t := by
  have cap := ((em.mk ec).mk (ew.mk ef)).mk ((efw.mk ebw).mk (ed.mk ee))
  have ready : Ready f fw bw d e (.pair (.pair (.pair (num m) (num c)) (.pair (num w) tf))
      (.pair (.pair tfw tbw) (.pair td te))) :=
    ⟨rfl,rfl,rfl,h,hfw,hbw,hd,he⟩
  obtain ⟨_,et,ht⟩ := replay_body hf ready hp hv (replay f hf fw bw d e p v).fits ρ
  have run := Within.lam.app (cap.mk (ep.mk ev)) et
  exact ⟨_,run.mono (by dsimp only [playback,BitSparsePaidKrylov.edges]; omega),
    paid_rep _ ht⟩

end BitYSparseCode
open BitYSparseCode BitXCode
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

private theorem realizes_counted {α : Type} {R : Rel α} {a : α} {p ρ : T} {c : ℕ}
    (h : ∃ t,BitYCost.Within p ρ t c ∧ R a t) : Realizes R a p ρ := by
  obtain ⟨_,ev,ht⟩ := h
  exact ⟨_,ev.value,ht⟩

def YPrograms.code.BitSparsePaidKrylov.observe : T := (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam observeKernel))))))))))))
theorem YPrograms.correct.BitSparsePaidKrylov.observe (ρ : T) :
    Realizes (Arrow RN fun {m}=>
      Arrow RN fun {c}=>
      Arrow RN fun {w}=>
      Arrow RW fun f=>
      Arrow (Erased (f.length≤w+1)) fun _hf=>
      Arrow (RSupport m c) fun _fw=>
      Arrow (RSupport c m) fun _bw=>
      Arrow (RVector m w) fun _d=>
      Arrow (RVector c w) fun _e=>
      Arrow (RVector m w) fun _u=>
      Arrow RN fun _n=>
      Arrow (RVector m w) fun _v=>
      RR (RL (RPacked w)))
    (@_root_.BitSparsePaidKrylov.observe) YPrograms.code.BitSparsePaidKrylov.observe ρ := by
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro c _ rfl
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  intro f tf hword
  apply Realizes.lam
  intro hf thf hhf
  apply Realizes.lam
  intro fw tfw hfw
  apply Realizes.lam
  intro bw tbw hbw
  apply Realizes.lam
  intro d td hd
  apply Realizes.lam
  intro e te he
  apply Realizes.lam
  intro u tu hu
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro v tv hv
  refine realizes_counted (c:=observation m c w (SparseSequentialProducts.edges fw.get).length
    (SparseSequentialProducts.edges bw.get).length n) ?_
  apply observe_counted hf hword hfw hbw hd he hu hv
  all_goals exact idx _ _ rfl

def YPrograms.code.BitSparsePaidKrylov.replay : T := (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam replayKernel)))))))))))
theorem YPrograms.correct.BitSparsePaidKrylov.replay (ρ : T) :
    Realizes (Arrow RN fun {m}=>
      Arrow RN fun {c}=>
      Arrow RN fun {w}=>
      Arrow RW fun f=>
      Arrow (Erased (f.length≤w+1)) fun _hf=>
      Arrow (RSupport m c) fun _fw=>
      Arrow (RSupport c m) fun _bw=>
      Arrow (RVector m w) fun _d=>
      Arrow (RVector c w) fun _e=>
      Arrow (RL (RPacked w)) fun _p=>
      Arrow (RVector m w) fun _v=>
      RR (RVector m w))
    (@_root_.BitSparsePaidKrylov.replay) YPrograms.code.BitSparsePaidKrylov.replay ρ := by
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro c _ rfl
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  intro f tf hword
  apply Realizes.lam
  intro hf thf hhf
  apply Realizes.lam
  intro fw tfw hfw
  apply Realizes.lam
  intro bw tbw hbw
  apply Realizes.lam
  intro d td hd
  apply Realizes.lam
  intro e te he
  apply Realizes.lam
  intro p tp hp
  apply Realizes.lam
  intro v tv hv
  refine realizes_counted (c:=playback m c w (SparseSequentialProducts.edges fw.get).length
    (SparseSequentialProducts.edges bw.get).length p.length) ?_
  apply replay_counted hf hword hfw hbw hd he hp hv
  all_goals exact idx _ _ rfl
set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitSparsePaidKrylov.observe
set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitSparsePaidKrylov.replay
