module

public import BitYPreNode
public import BitYPreFirst

@[expose] public section

/-! The preliminary cofactor walk stores the first extracted prime and
the exact unread suffix. Both children run on a split, in sequence. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost
open SmallFactorStreamedTrials (thenRead transform ret)

def firstTape := packetScanTree num

def walkState (h a : ℕ) (w : List Bool) : T := .pair (num h) (.pair (num a) (.bits w))
def walkShared (y z d : ℕ) : T := .pair (num y) (.pair (num z) (num d))

def walkPack (a tape : T) : T := .mk (.mk a tape) (.literal .nil)

def walkMerge : T :=
  let saved := T.fst (.fst (.fst .outer))
  let r := T.fst .arg
  .branch .arg (.literal .nil) (walkPack (.branch saved (.fst r) saved) (.snd r))

def walkSecond : T :=
  let call := T.fst .outer
  let h := T.fst (.snd .outer)
  let a := T.snd (.snd .outer)
  let w := T.snd (.fst .arg)
  .branch .arg (.literal .nil)
    (.app (.lam walkMerge) (.app call (.mk h (.mk a w))))

def walkAfter : T :=
  let old := T.fst .outer
  let params := T.snd (.snd .outer)
  let call := T.snd .outer
  let child := T.app predCode (.fst old)
  let a := T.fst (.snd old)
  let y := T.fst params
  let encoded := T.fst (.fst .arg)
  let tape := T.snd (.fst .arg)
  let tag := T.fst encoded
  let data := T.fst (.snd encoded)
  let quiet := walkPack (.literal .nil) tape
  let found := walkPack (.mk a (.literal .nil)) tape
  let prime := T.branch (.app (.app ltCode y) a) found quiet
  let other := T.app (.app divCode a) data
  let split := T.app (.mk (.literal walkSecond) (.mk call (.mk child other)))
    (.app call (.mk child (.mk data tape)))
  let compress := T.app call (.mk child (.mk (.fst data) tape))
  .branch .arg (.literal .nil)
    (.branch tag quiet
      (.branch (.snd tag) prime
        (.branch (.snd (.snd tag)) split
          (.branch (.snd (.snd (.snd tag))) compress quiet))))

noncomputable def walkCode : T :=
  let h := T.fst .arg
  let a := T.fst (.snd .arg)
  let w := T.snd (.snd .arg)
  let z := T.fst (.snd .outer)
  let d := T.snd (.snd .outer)
  let quiet := walkPack (.literal .nil) w
  let next := T.app (.mk (.literal nodeCode) (.literal .nil)) (.mk a (.mk z (.mk d w)))
  .branch h quiet (.branch (.app (.app eqCode a) (.literal (num 1)))
    (.app (.lam walkAfter) next) quiet)

noncomputable def walkFrame (h a y z d : ℕ) (w : List Bool) : T :=
  .pair (walkState h a w) (.pair walkCode (walkShared y z d))

set_option maxRecDepth 12000

private theorem walk_merge_counted (l r : Option ℕ) (s t : List Bool) (ρ : T) :
    Within walkMerge (.pair (firstTape (some (r,t)))
      (.pair walkMerge (.pair (firstTape (some (l,s))) ρ)))
      (firstTape (some (l.or r,t))) 35 := by
  have saved : Within (.fst (.fst (.fst .outer)))
      (.pair (firstTape (some (r,t))) (.pair walkMerge (.pair (firstTape (some (l,s))) ρ)))
      (packetAnswer num l) 6 := Within.outer.left.left.left
  cases l with
  | none =>
    exact (Within.yes Within.arg
      (Within.mk (Within.mk (Within.no saved Within.arg.left.left) Within.arg.left.right)
        Within.literal)).mono (by decide)
  | some a =>
    exact (Within.yes Within.arg
      (Within.mk (Within.mk (Within.yes saved saved) Within.arg.left.right)
        Within.literal)).mono (by decide)

def rightAnswer (l : Option ℕ) (r : Option (Option ℕ × List Bool)) :
    Option (Option ℕ × List Bool) := r.map (fun (v,t) => (l.or v,t))

theorem walk_second_counted {call : T} {h a : ℕ} {out : List Bool → Option (Option ℕ × List Bool)} {price : ℕ}
    (callValid : ∀ w, Call call (walkState h a w) (firstTape (out w)) price)
    (l : Option (Option ℕ × List Bool)) :
    Within walkSecond (.pair (firstTape l) (.pair walkSecond (.pair call (.pair (num h) (num a)))))
      (firstTape (l.bind (fun (v,w) => rightAnswer v (out w)))) (price+80) := by
  cases l with
  | none => exact (Within.no Within.arg Within.literal).mono (by omega)
  | some p =>
    obtain ⟨v,w⟩ := p
    let env := T.pair (firstTape (some (v,w))) (.pair walkSecond (.pair call (.pair (num h) (num a))))
    have arg : Within .arg env (firstTape (some (v,w))) 2 := Within.arg
    have c : Within (.fst .outer) env call 4 := Within.outer.left
    have hRep : Within (.fst (.snd .outer)) env (num h) 5 := Within.outer.right.left
    have aRep : Within (.snd (.snd .outer)) env (num a) 5 := Within.outer.right.right
    have tape : Within (.snd (.fst .arg)) env (.bits w) 4 := arg.left.right
    have called := (callValid w).run c (Within.mk hRep (Within.mk aRep tape))
    cases rd : out w with
    | none =>
      rw [rd] at called
      simp only [Option.bind_some,rightAnswer,rd,Option.map_none]
      refine (Within.yes arg (Within.app Within.lam called (Within.no Within.arg Within.literal))).mono ?_
      omega
    | some u =>
      obtain ⟨r,t⟩ := u
      rw [rd] at called
      simp only [Option.bind_some,rightAnswer,rd,Option.map_some]
      have finish := walk_merge_counted v r w t (.pair walkSecond (.pair call (.pair (num h) (num a))))
      refine (Within.yes arg (Within.app Within.lam called finish)).mono ?_
      omega

end BitYPre
