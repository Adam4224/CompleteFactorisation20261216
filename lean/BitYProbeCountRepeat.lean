module

public import BitYProbeCountSeq

@[expose] public section

/-! Enter a fixed number of retry blocks, stopping at the first
exhaustion or unsuccessful block. The retry budget is multiplied by
a polynomial in the smaller block count and in binary charge sizes. -/
namespace BitYProbeCount
open BitXCode BitYCost BitProbePaidLoops
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

def replayBody : T :=
  let cap := T.snd (.snd (BitXCode.index 2))
  .app (.lam retry) (.mk (.fst cap) (.mk .arg (.snd cap)))

def replay := T.lam (.lam replayBody)

def repeatBody : T :=
  .app (.app (.app paidSeqCode (.fst .arg)) replay) (.fst (.snd .arg))

def repeatFrame (m : ℕ) (bits : List Bool) (k : ℕ) (u : T) (fee : ℕ) (v c : T) :=
  T.pair (.pair (num m) (.pair (.bits bits) (.pair (num k) (.pair u (.pair (num fee) v))))) c

def repeatPrice (m k fee K P : ℕ) :=
  seqCost m 1 (retryCost k fee K P+26) (k*(fee+P+1)+1)+32

variable {α β : Type} {Q : Rel β} {word : List Bool → Option (α × List Bool)}
  {report : α → Option β × ℕ} {u v x y ρ : T} {i j k fee K P : ℕ} {bits : List Bool}

theorem replay_count (chain : Chain Q word report u v K k bits) (h : ∀ a, (report a).2 ≤ P)
    (fee : ℕ) (m : ℕ) (bs : List Bool) (c z : T) :
    ∃ t, Call (.pair replayBody (.pair z (.pair (.lam replayBody) (repeatFrame m bs k u fee v c))))
      (.bits bits) t (retryCost k fee K P+26) ∧ RRun Q (first word fee report k bits) t := by
  let frame := repeatFrame m bs k u fee v c
  let env := T.pair (.bits bits) (.pair replayBody (.pair z (.pair (.lam replayBody) frame)))
  have cap := exact_cost (BitYTrie.frame_counted 2
    (.pair (num m) (.pair (.bits bs) (.pair (num k) (.pair u (.pair (num fee) v)))))
      (ρ:=env) rfl)
  obtain ⟨t,ev,hv⟩ := retry_count chain h fee env
  exact ⟨t,Call.body ((Within.app .lam
    (cap.right.right.left.mk (Within.arg.mk cap.right.right.right)) ev).mono (by omega)),hv⟩

theorem repeat_realizes {R : Rel α} (hw : Arrow (RL RB) (fun _ => RO (RP R (RL RB))) word u)
    (hr : Arrow R (fun _ => RP (RO Q) RN) report v) (h : ∀ a, (report a).2 ≤ P)
    (m k fee : ℕ) (bits : List Bool) (c : T) :
    Realizes (RRun (Arrow (RF m) (fun _ => Q)))
      (seq m (fun _ => first word fee report k) bits)
      repeatBody (repeatFrame m bits k u fee v c) := by
  let frame := repeatFrame m bits k u fee v c
  have draw : Realizes (RDraw (RF m) (fun _ => Q))
      (fun _ => first word fee report k) replay frame := by
    apply Realizes.lam
    intro i z _
    refine ⟨_,.lam,?_⟩
    intro b t ht
    rw [input_eq ht]
    obtain ⟨K,hK⟩ := Chain.exists_cost (k:=k) (bits:=b) hw hr
    obtain ⟨a,ca,ha⟩ := replay_count hK h fee m bits c z
    exact ⟨a,ca.value,ha⟩
  exact ((paid_seq (m:=m) (fun _ => Q)
    (show Realizes RN m (.fst .arg) frame from ⟨_,Eval.left .arg,rfl⟩)).app draw).app
      ⟨_,Eval.left (Eval.right .arg),bool_bits bits⟩


theorem repeat_count (trials : ∀ bits, Trial Q word report u v K bits)
    (h : ∀ a, (report a).2 ≤ P) (m k fee : ℕ) (bits : List Bool) (c : T) :
    ∃ z, Within repeatBody (repeatFrame m bits k u fee v c) z (repeatPrice m k fee K P) ∧
      RRun (FinCalls (m:=m) (fun _ => Q) (access m))
        (seq m (fun _ => first word fee report k) bits) z := by
  let frame := repeatFrame m bits k u fee v c
  let draw := T.pair (.lam replayBody) frame
  let arg := T.pair (.bits bits) (.pair paidSeqBody
    (.pair draw (.pair (.lam paidSeqBody) (.pair (num m) (.pair (.lam (.lam paidSeqBody)) frame)))))
  have hd : DrawCalls (m:=m) (fun _ => Q) (fun _ => first word fee report k) draw 1
      (retryCost k fee K P+26) := by
    intro i
    refine ⟨_,Call.body Within.lam,?_⟩
    exact fun b => replay_count (Chain.uniform trials) h fee m bits c (num i.val)
  obtain ⟨z,ez,hz⟩ := seq_loop arg m _ _ draw hd
    (fun _ b => first_bound word fee report k b P h) bits
  have count := exact_cost (BitYTrie.frame_counted 2 (num m) (ρ:=arg) rfl)
  have function := exact_cost (BitYTrie.frame_counted 1 draw (ρ:=arg) rfl)
  refine ⟨z,?_,hz⟩
  exact (Within.app (Within.app (Within.app .lam Within.arg.left .lam) .lam .lam)
    Within.arg.right.left (Within.app .lam (count.mk (function.mk .arg)) ez)).mono
    (by unfold repeatPrice; omega)

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.repeat_count
