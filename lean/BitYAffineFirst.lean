module

public import BitYReadWord
public import BitYPrePacketScan
public import BitYUniform
public import BitNumericalRationalSetup

@[expose] public section

/-! First accepted rational rank. A rejection tail-calls the reader on the
unread suffix. An acceptance leaves all unused retries untouched. -/
namespace BitYAffine
open BitXCode BitYCost BitYPre BitYCoin KalaiExactCoin
open BitNumericalRationalSetup (first)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

def resume : T :=
  let last := T.snd (.fst (.fst .outer))
  let before := T.snd (.snd .outer)
  .branch .arg (.app (.snd before) (.mk (.app predCode (.fst (.fst before))) last))
    (.mk (.mk .arg last) (.literal .nil))

def check (p : T) : T :=
  let rank := T.app (.lam (.app (.lam decodeLoop) (.mk .arg (.literal .nil)))) (.fst (.fst .arg))
  let env := T.snd (.snd (.snd .outer))
  .branch .arg (.literal .nil) (.app (.lam resume) (.app (.lam p) (.mk rank env)))

def scan (p : T) : T :=
  let load := T.app (.lam BitYCoin.loop) (.mk (.fst .outer) (.snd .arg))
  .branch (.fst .arg) (.mk (.mk (.literal .nil) (.snd .arg)) (.literal .nil))
    (.app (.lam (check p)) load)

def ctx (p : T) (k : ℕ) (e : T) (n : ℕ) (w : List Bool) : T :=
  .pair (.pair (num n) (.bits w)) (.pair (scan p) (.pair (num k) e))

def fee (k n B : ℕ) := price k + 30*k + 15*n.size + B + 130

theorem counted (k : ℕ) (f : ℕ → Option ℕ) (p e : T) (B : ℕ)
    (test : ∀ (a : Word k) c, Within p (.pair (.pair (num (value k a)) e) c)
      (packetAnswer num (f (value k a))) B)
    (n : ℕ) (w : List Bool) :
    Within (scan p) (ctx p k e n w) (packetScanTree num (first k f n w)) (n*fee k n B+15) := by
  induction n generalizing w with
  | zero =>
    simp only [ctx,first,num_zero,packetScanTree,packetAnswer]
    exact (Within.no Within.arg.left (.mk (.mk .literal Within.arg.right) .literal)).mono (by omega)
  | succ n ih =>
    let r := ctx p k e (n+1) w
    have idx : Within (.fst .arg) r (num (n+1)) 3 := Within.arg.left
    have width : Within (.fst .outer) r (num k) 4 := Within.outer.left
    have tape : Within (.snd .arg) r (.bits w) 3 := Within.arg.right
    have load := Within.app .lam (width.mk tape) (read_loop k w r)
    have prev : n*fee k n B ≤ n*fee k (n+1) B := by
      have : n.size ≤ (n+1).size := Nat.size_le_size (Nat.le_succ n)
      exact Nat.mul_le_mul_left _ (by unfold fee; omega)
    rw [first,Nat.succ_mul]
    change Within (scan p) r _ _
    cases got : readWord k w with
    | none =>
      rw [got] at load
      exact (Within.positive idx (Nat.succ_pos _) (.app .lam load
        (.no .arg .literal))).mono (by unfold fee; omega)
    | some z =>
      obtain ⟨a,t⟩ := z
      rw [got] at load
      let s := T.pair (output k (some (a,t))) (.pair (check p) r)
      have cell : Within .arg s (.pair (.pair (digits k a) (.bits t)) .nil) 2 := Within.arg
      have env : Within (.snd (.snd (.snd .outer))) s e 6 := Within.outer.right.right.right
      have code := Within.app (.lam (ρ:=s)) cell.left.left (decode_count k a _)
      have call := Within.app .lam (code.mk env) (test a _)
      let u := T.pair (packetAnswer num (f (value k a))) (.pair resume s)
      have rest : Within (.snd (.fst (.fst .outer))) u (.bits t) 6 := Within.outer.left.left.right
      have old : Within (.snd (.snd .outer)) u r 5 := Within.outer.right.right
      have answer : Within .arg u (packetAnswer num (f (value k a))) 2 := Within.arg
      dsimp only [Option.bind]
      cases verdict : f (value k a) with
      | none =>
        have sub := pred_visit old.left.left
        rw [Nat.add_sub_cancel] at sub
        have recu := Within.app old.right (sub.mk rest) (ih t)
        rw [verdict] at answer
        exact (Within.positive idx (Nat.succ_pos _) (.app .lam load
          (.yes cell (.app .lam call (.no answer recu))))).mono (by unfold fee at *; omega)
      | some b =>
        rw [verdict] at answer
        exact (Within.positive idx (Nat.succ_pos _) (.app .lam load
          (.yes cell (.app .lam call (.yes answer (.mk (answer.mk rest) .literal)))))).mono
          (by unfold fee; omega)

end BitYAffine
#print axioms BitYAffine.counted
