module

public import BitYPreDigit
public import BitYPreWalkCost
public import BitScreenArithmeticCursor

@[expose] public section

/-! The three elliptic lanes have separate retry counters. Rejected
digits advance to its actual unread suffix before a new digit is read. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallFactorStreamedTrials (Input thenRead transform ret digitInput)
open BitScreenArithmeticCursor (scalarInput tripleInput)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def scalarTape {n : ℕ} : Option (Option (Fin n) × List Bool) → T :=
  packetScanTree (fun i : Fin n => num i.val)

def drawNext : T :=
  let old := T.fst .outer
  let curr := T.fst old
  let n := T.fst (.snd (.snd .outer))
  let x := T.fst (.fst .arg)
  let tape := T.snd (.fst .arg)
  let retry := T.app (.snd .outer) (.mk (.app predCode curr) tape)
  let success := walkPack (.mk x (.literal .nil)) tape
  .branch .arg (.literal .nil) (.branch (.app (.app ltCode x) n) retry success)

def drawLoop : T :=
  let count := T.fst .arg
  let tape := T.snd .arg
  let width := T.snd .outer
  .branch count (walkPack (.literal .nil) tape)
    (.app (.lam drawNext) (.app (.app digitCode width) tape))

def drawArg (s : ℕ) (w : List Bool) := T.pair (num s) (.bits w)
def drawParams (n b : ℕ) := T.pair (num n) (num b)
def drawRound (n b s : ℕ) := digitPrice b+38*n.size+15*s.size+150

theorem draw_loop_counted (n b s : ℕ) (w : List Bool) :
    Within drawLoop (.pair (drawArg s w) (.pair drawLoop (drawParams n b)))
      (scalarTape (scalarInput n b s w)) (s*drawRound n b s+15) := by
  induction s generalizing w with
  | zero =>
    let env := T.pair (drawArg 0 w) (.pair drawLoop (drawParams n b))
    have ready : Within (.fst .arg) env .nil 3 := num_zero ▸ Within.arg.left
    have tape : Within (.snd .arg) env (.bits w) 3 := Within.arg.right
    exact (Within.no ready (walkPack_counted (Within.literal (y := .nil)) tape)).mono (by simp)
  | succ s ih =>
    let env := T.pair (drawArg (s+1) w) (.pair drawLoop (drawParams n b))
    have ready : Within (.fst .arg) env (num (s+1)) 3 := Within.arg.left
    have tape : Within (.snd .arg) env (.bits w) 3 := Within.arg.right
    have width : Within (.snd .outer) env (num b) 4 := Within.outer.right
    have read := digit_counted width tape
    have inc : s*drawRound n b s≤s*drawRound n b (s+1) := by
      have width := Nat.size_le_size (Nat.le_succ s)
      unfold drawRound
      gcongr
    unfold scalarInput thenRead
    cases rd : digitInput b w with
    | none =>
      rw [rd] at read
      refine (Within.positive ready (Nat.succ_pos s) (Within.app Within.lam read
        (Within.no Within.arg Within.literal))).mono ?_
      rw [Nat.add_mul,Nat.one_mul]
      unfold drawRound
      omega
    | some r =>
      obtain ⟨x,t⟩ := r
      rw [rd] at read
      let env' := T.pair (digitTree (some (x,t))) (.pair drawNext env)
      have arg : Within .arg env' (digitTree (some (x,t))) 2 := Within.arg
      have xRep : Within (.fst (.fst .arg)) env' (num x.val) 4 := arg.left.left
      have rest : Within (.snd (.fst .arg)) env' (.bits t) 4 := arg.left.right
      have nRep : Within (.fst (.snd (.snd .outer))) env' (num n) 6 := Within.outer.right.right.left
      have test := lt_apply xRep nRep
      have cap := min_le_right x.val.size n.size
      by_cases fits : x.val<n
      · rw [decide_eq_true fits] at test
        dsimp only
        rw [dite_eq_left fits]
        have success := walkPack_counted (Within.mk xRep (Within.literal (y := .nil))) rest
        refine (Within.positive ready (Nat.succ_pos s) (Within.app Within.lam read
          (Within.yes arg (Within.yes test success)))).mono ?_
        rw [Nat.add_mul,Nat.one_mul]
        unfold drawRound
        omega
      · rw [decide_eq_false fits] at test
        dsimp only
        rw [dite_eq_right fits]
        have curr : Within (.fst (.fst .outer)) env' (num (s+1)) 5 := Within.outer.left.left
        have prev := pred_visit curr
        rw [Nat.add_sub_cancel] at prev
        have fn : Within (.snd .outer) env' (.pair drawLoop (drawParams n b)) 4 := Within.outer.right
        have recur := Within.app fn (Within.mk prev rest) (ih t)
        refine (Within.positive ready (Nat.succ_pos s) (Within.app Within.lam read
          (Within.yes arg (Within.no test recur)))).mono ?_
        rw [Nat.add_mul,Nat.one_mul]
        unfold drawRound at inc ⊢
        omega

def tripleVal {n : ℕ} (q : FastEllipticBits.Triple n) : T :=
  .pair (num q.1.val) (.pair (num q.2.1.val) (num q.2.2.val))

def tripleTape {n : ℕ} : Option (Option (FastEllipticBits.Triple n) × List Bool) → T :=
  packetScanTree tripleVal

def digitGuard (go : T) : T :=
  .branch .arg (.literal .nil)
    (.branch (.fst (.fst .arg)) (walkPack (.literal .nil) (.snd (.fst .arg))) go)

def lane (config tape : T) : T :=
  .app (.mk (.literal drawLoop) (.mk (.fst config) (.fst (.snd config))))
    (.mk (.snd (.snd config)) tape)

def tripleLast : T := digitGuard
  (walkPack (.mk (.mk (.fst .outer) (.mk (.snd .outer) (.fst (.fst (.fst .arg))))) (.literal .nil))
    (.snd (.fst .arg)))

def tripleMid : T :=
  let fn := T.mk (.literal tripleLast) (.mk (.snd .outer) (.fst (.fst (.fst .arg))))
  digitGuard (.app fn (lane (.fst .outer) (.snd (.fst .arg))))

def tripleFirst : T :=
  let config := T.snd (.snd .outer)
  let fn := T.mk (.literal tripleMid) (.mk config (.fst (.fst (.fst .arg))))
  digitGuard (.app fn (lane config (.snd (.fst .arg))))

def tripleCode : T := .app (.lam tripleFirst) (lane .outer .arg)

def tripleConfig (n b s : ℕ) : T := .pair (num n) (.pair (num b) (num s))

private theorem lane_counted {cfg tape ρ : T} {n b s i j : ℕ} {w : List Bool}
    (hc : Within cfg ρ (tripleConfig n b s) i) (ht : Within tape ρ (.bits w) j) :
    Within (lane cfg tape) ρ (scalarTape (scalarInput n b s w))
      (3*i+j+(s*drawRound n b s+15)+13) := by
  refine (Within.app (Within.mk (Within.literal (y := drawLoop)) (Within.mk hc.left hc.right.left))
    (Within.mk hc.right.right ht) (draw_loop_counted n b s w)).mono ?_
  omega

private theorem triple_last_counted {n : ℕ} (A x : Fin n) (r : Option (Option (Fin n) × List Bool)) :
    Within tripleLast (.pair (scalarTape r) (.pair tripleLast (.pair (num A.val) (num x.val))))
      (tripleTape (r.map (fun (y,t) => (ReachedFastTrialDraft.finish (some A) (some x) y,t)))) 44 := by
  cases r with
  | none => exact (Within.no Within.arg Within.literal).mono (by decide)
  | some r =>
    obtain ⟨y,t⟩ := r
    cases y with
    | none =>
      exact (Within.yes Within.arg (Within.no Within.arg.left.left
        (walkPack_counted (Within.literal (y := .nil)) Within.arg.left.right))).mono (by decide)
    | some y =>
      exact (Within.yes Within.arg (Within.yes Within.arg.left.left
        (walkPack_counted (Within.mk (Within.mk Within.outer.left
          (Within.mk Within.outer.right Within.arg.left.left.left)) (Within.literal (y := .nil)))
          Within.arg.left.right))).mono (by decide)

private theorem triple_mid_counted {n b s : ℕ} (A : Fin n) (r : Option (Option (Fin n) × List Bool)) :
    Within tripleMid (.pair (scalarTape r) (.pair tripleMid (.pair (tripleConfig n b s) (num A.val))))
      (tripleTape (r.bind (fun (x,w) => BitScreenArithmeticCursor.afterTwoInput n b s A x w)))
      (s*drawRound n b s+110) := by
  cases r with
  | none => exact (Within.no Within.arg Within.literal).mono (by omega)
  | some p =>
    obtain ⟨x,w⟩ := p
    let env := T.pair (scalarTape (some (x,w))) (.pair tripleMid (.pair (tripleConfig n b s) (num A.val)))
    have arg : Within .arg env (scalarTape (some (x,w))) 2 := Within.arg
    have atVal : Within (.fst (.fst .arg)) env (packetAnswer (fun i : Fin n => num i.val) x) 4 := arg.left.left
    have tape : Within (.snd (.fst .arg)) env (.bits w) 4 := arg.left.right
    change Within tripleMid env _ _
    cases x with
    | none =>
      refine (Within.yes arg (Within.no atVal (walkPack_counted (Within.literal (y := .nil)) tape))).mono ?_
      omega
    | some X =>
      have cfg : Within (.fst .outer) env (tripleConfig n b s) 4 := Within.outer.left
      have aRep : Within (.snd .outer) env (num A.val) 4 := Within.outer.right
      have f := Within.mk (Within.literal (y := tripleLast)) (Within.mk aRep atVal.left)
      have lane := lane_counted cfg tape
      have last := triple_last_counted A X (scalarInput n b s w)
      have h : (BitScreenArithmeticCursor.afterTwoInput n b s A (some X)) w =
          (scalarInput n b s w).map (fun (y,t) => (ReachedFastTrialDraft.finish (some A) (some X) y,t)) := by
        simp only [BitScreenArithmeticCursor.afterTwoInput,transform,thenRead,ret]
        cases scalarInput n b s w <;> rfl
      simp only [Option.bind_some,h]
      refine (Within.yes arg (Within.yes atVal (Within.app f lane last))).mono ?_
      omega

private theorem triple_first_counted (n b s : ℕ) (r : Option (Option (Fin n) × List Bool)) (w : List Bool) :
    Within tripleFirst (.pair (scalarTape r)
      (.pair tripleFirst (.pair (.bits w) (.pair tripleCode (tripleConfig n b s)))))
      (tripleTape (r.bind (fun (x,t) => BitScreenArithmeticCursor.afterOneInput n b s x t)))
      (2*(s*drawRound n b s)+220) := by
  cases r with
  | none => exact (Within.no Within.arg Within.literal).mono (by omega)
  | some p =>
    obtain ⟨x,t⟩ := p
    let env := T.pair (scalarTape (some (x,t)))
      (.pair tripleFirst (.pair (.bits w) (.pair tripleCode (tripleConfig n b s))))
    have arg : Within .arg env (scalarTape (some (x,t))) 2 := Within.arg
    have atVal : Within (.fst (.fst .arg)) env (packetAnswer (fun i : Fin n => num i.val) x) 4 := arg.left.left
    have tape : Within (.snd (.fst .arg)) env (.bits t) 4 := arg.left.right
    change Within tripleFirst env _ _
    cases x with
    | none =>
      refine (Within.yes arg (Within.no atVal (walkPack_counted (Within.literal (y := .nil)) tape))).mono ?_
      omega
    | some X =>
      have cfg : Within (.snd (.snd .outer)) env (tripleConfig n b s) 5 := Within.outer.right.right
      have f := Within.mk (Within.literal (y := tripleMid)) (Within.mk cfg atVal.left)
      have lane := lane_counted cfg tape
      have after := triple_mid_counted (b := b) (s := s) X (scalarInput n b s t)
      have h : (BitScreenArithmeticCursor.afterOneInput n b s (some X)) t =
          (scalarInput n b s t).bind (fun (x,w) => BitScreenArithmeticCursor.afterTwoInput n b s X x w) := by
        simp only [BitScreenArithmeticCursor.afterOneInput,thenRead]
        cases scalarInput n b s t <;> rfl
      simp only [Option.bind_some,h]
      refine (Within.yes arg (Within.yes atVal (Within.app f lane after))).mono ?_
      omega

theorem triple_counted (n b s : ℕ) (w : List Bool) :
    Within tripleCode (.pair (.bits w) (.pair tripleCode (tripleConfig n b s)))
      (tripleTape (tripleInput n b s w)) (3*(s*drawRound n b s)+290) := by
  let env := T.pair (.bits w) (.pair tripleCode (tripleConfig n b s))
  have args : Within .outer env (tripleConfig n b s) 3 := Within.outer
  have input : Within .arg env (.bits w) 2 := Within.arg
  have read := lane_counted args input
  have rest := triple_first_counted n b s (scalarInput n b s w) w
  have h : tripleInput n b s w =
      (scalarInput n b s w).bind (fun (x,t) => BitScreenArithmeticCursor.afterOneInput n b s x t) := by
    unfold tripleInput thenRead
    cases scalarInput n b s w <;> rfl
  rw [h]
  exact (Within.app Within.lam read rest).mono (by omega)

end BitYPrivate
