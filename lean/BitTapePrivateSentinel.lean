module

public import BitTapeTreeRead

@[expose] public section

/-! Finite-prefix admission for a cursor that may reject a short read.
The deterministic padding is appended locally. The return is admitted
only if its suffix still has at least the length of that padding. -/
namespace BitTape.Private.Sentinel
open BitXCode (T)
open BitYCost (Within Call)
open TreeIO (frame)

def append : T := .branch (.fst .arg) (.snd .arg)
  (.mk (.fst (.fst .arg)) (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))))

theorem appends (w pad : List Bool) (ρ : T) :
    Within append (frame append (.pair (.bits w) (.bits pad)) ρ) (.bits (w++pad)) (20*(w.length+1)) := by
  induction w with
  | nil => exact (Within.arg.left.no Within.arg.right).mono (by decide)
  | cons b w ih =>
    exact (Within.arg.left.yes (Within.arg.left.left.mk
      (Within.app Within.self (Within.arg.left.right.mk Within.arg.right) ih))).mono
      (by simp; omega)

def enough : T := .branch (.fst .arg) (.literal (.bit true))
  (.branch (.snd .arg) (.literal .nil)
    (.app .self (.mk (.snd (.fst .arg)) (.snd (.snd .arg)))))

theorem enough_run (pad suffix : List Bool) (ρ : T) :
    Within enough (frame enough (.pair (.bits pad) (.bits suffix)) ρ)
      (.bit (decide (pad.length≤suffix.length))) (24*(pad.length+1)) := by
  induction pad generalizing suffix with
  | nil => exact (Within.arg.left.no Within.literal).mono (by decide)
  | cons p ps ih =>
    cases suffix with
    | nil =>
      exact (Within.arg.left.yes (Within.arg.right.no Within.literal)).mono (by simp; omega)
    | cons s ss =>
      simp only [List.length_cons,Nat.add_le_add_iff_right]
      refine (Within.arg.left.yes (Within.arg.right.yes
        (Within.app Within.self (Within.arg.left.right.mk Within.arg.right.right) (ih ss)))).mono ?_
      omega

def header (h : T) (pad : List Bool) := T.pair h (.bits pad)

def keep : T := .branch (.app (.literal (.pair enough .nil))
  (.mk (.snd (.fst (.fst .outer))) (.snd .arg))) (.literal .nil) (.mk (.fst .arg) (.literal .nil))

def body (p : T) : T :=
  let work := T.app (.literal (.pair append .nil)) (.mk (.snd .arg) (.snd (.fst .arg)))
  .app (.lam keep) (.app (.literal p) (.mk (.fst (.fst .arg)) work))

def headCode (p : T) := T.pair (body p) .nil

def admitted (pad suffix : List Bool) (z : T) := if pad.length≤suffix.length then T.pair z .nil else .nil

theorem keep_run (p h z : T) (pad w suffix : List Bool) :
    let e := frame (body p) (.pair (header h pad) (.bits w)) .nil
    Within keep (frame keep (.pair z (.bits suffix)) e) (admitted pad suffix z) (24*(pad.length+1)+20) := by
  intro e
  have a : Within (.snd (.fst (.fst .outer))) (frame keep (.pair z (.bits suffix)) e) (.bits pad) 6 :=
    Within.outer.left.left.right
  have b : Within (.snd .arg) (frame keep (.pair z (.bits suffix)) e) (.bits suffix) 3 := Within.arg.right
  have h := Within.app Within.literal (Within.mk a b) (enough_run pad suffix .nil)
  by_cases fit : pad.length≤suffix.length
  · rw [decide_eq_true fit] at h
    rw [admitted,ite_eq_left fit]
    exact (h.yes (Within.mk Within.arg.left Within.literal)).mono (by omega)
  · rw [decide_eq_false fit] at h
    rw [admitted,ite_eq_right fit]
    exact (h.no Within.literal).mono (by omega)

def bill (c n b : ℕ) := c+20*(n+1)+24*(b+1)+40

theorem run {p h z : T} {pad w suffix : List Bool} {c : ℕ}
    (h' : Call p (.pair h (.bits (w++pad))) (.pair z (.bits suffix)) c) :
    Call (headCode p) (.pair (header h pad) (.bits w)) (admitted pad suffix z) (bill c w.length pad.length) := by
  let e := frame (body p) (.pair (header h pad) (.bits w)) .nil
  have a : Within (.snd .arg) e (.bits w) 3 := Within.arg.right
  have b : Within (.snd (.fst .arg)) e (.bits pad) 4 := Within.arg.left.right
  have h : Within (.fst (.fst .arg)) e h 4 := Within.arg.left.left
  have q := Within.app Within.literal (Within.mk a b) (appends w pad .nil)
  have r := h'.run (Within.literal (ρ:=e)) (Within.mk h q)
  exact Call.body ((Within.app Within.lam r (keep_run p _ z pad w suffix)).mono (by unfold bill; omega))

end BitTape.Private.Sentinel
#print axioms BitTape.Private.Sentinel.run
