module

public import BitYPreTuple

@[expose] public section

/-! Read every reserved packet, while calling the trial only until the
first hit. Both the returned suffix and a short-word failure are exact. -/
namespace BitYPre

open BitXCode BitYCost
open SmallFactorStreamedTrials (Input scan tuple digitInput)

def packetAnswer {A : Type*} (enc : A → T) : Option A → T
  | none => .nil
  | some a => .pair (enc a) .nil

def packetScanTree {A : Type*} (enc : A → T) : Option (Option A × List Bool) → T
  | none => .nil
  | some (a,t) => .pair (.pair (packetAnswer enc a) (.bits t)) .nil

def packetScanNext : T :=
  let old := T.fst .outer
  let remaining := T.app predCode (.fst old)
  let held := T.fst (.snd old)
  let test := T.snd (.snd (.snd .outer))
  let checked := T.branch held (.app test (.fst (.fst .arg))) held
  let tail := T.snd (.fst .arg)
  .branch .arg (.literal .nil)
    (.app (.snd .outer) (.mk remaining (.mk checked tail)))

def packetScanLoop : T :=
  let count := T.fst .arg
  let held := T.fst (.snd .arg)
  let tape := T.snd (.snd .arg)
  let read := T.app (.mk (.literal tupleLoop) (.fst .outer)) (.mk (.literal (num 8)) tape)
  .branch count (.mk (.mk held tape) (.literal .nil)) (.app (.lam packetScanNext) read)

def packetScanEnv {A : Type*} (enc : A → T) (k d : ℕ) (a : Option A) (w : List Bool) (fn : T) : T :=
  .pair (.pair (num d) (.pair (packetAnswer enc a) (.bits w))) (.pair packetScanLoop (.pair (num k) fn))

def packetRound (k count fee : ℕ) := tuplePrice k 8+15*count.size+fee+100

theorem packet_scan_counted {A : Type*} (enc : A → T) (k : ℕ) (test : (Fin 8 → Fin (2^k)) → Option A)
    (fn : T) {fee : ℕ} (calls : ∀ b, Call fn (rawPacket (List.ofFn fun i => (b i).val)) (packetAnswer enc (test b)) fee)
    (d : ℕ) (a : Option A) (w : List Bool) :
    Within packetScanLoop (packetScanEnv enc k d a w fn)
      (packetScanTree enc (scan (tuple (digitInput k) 8) test d a w)) (d*packetRound k d fee+15) := by
  induction d generalizing a w with
  | zero =>
    change Within packetScanLoop (.pair (.pair (num 0) (.pair (packetAnswer enc a) (.bits w)))
      (.pair packetScanLoop (.pair (num k) fn))) _ _
    rw [num_zero,scan]
    refine (Within.no Within.arg.left (.mk (.mk Within.arg.right.left Within.arg.right.right) Within.literal)).mono ?_
    simp [packetRound]
  | succ d ih =>
    let env := packetScanEnv enc k (d+1) a w fn
    have ready : Within (.fst .arg) env (num (d+1)) 3 := Within.arg.left
    have width : Within (.fst .outer) env (num k) 4 := Within.outer.left
    have inp : Within (.snd (.snd .arg)) env (.bits w) 4 := Within.arg.right.right
    have read := Within.app (Within.mk (Within.literal (y := tupleLoop)) width)
      (Within.mk (Within.literal (y := num 8)) inp) (tuple_loop_counted k 8 w)
    have oldCost : d*packetRound k d fee≤ d*packetRound k (d+1) fee := by
      have le := Nat.size_le_size (Nat.le_succ d)
      unfold packetRound
      gcongr
    rw [scan]
    unfold SmallFactorStreamedTrials.thenRead
    cases readout : tuple (digitInput k) 8 w with
    | none =>
      simp only [readout,tupleTree] at read
      refine (Within.positive ready (Nat.succ_pos _) (Within.app Within.lam read
        (Within.no Within.arg Within.literal))).mono ?_
      rw [Nat.add_mul d 1,Nat.one_mul]
      unfold packetRound
      omega
    | some v =>
      obtain ⟨b,t⟩ := v
      rw [readout] at read
      let next := T.pair (tupleTree (some (b,t))) (.pair packetScanNext env)
      have got : Within .arg next (tupleTree (some (b,t))) 2 := Within.arg
      have stored : Within (.fst (.snd (.fst .outer))) next (packetAnswer enc a) 6 := Within.outer.left.right.left
      have fnVal : Within (.snd (.snd (.snd .outer))) next fn 6 := Within.outer.right.right.right
      have index : Within (.fst (.fst .outer)) next (num (d+1)) 5 := Within.outer.left.left
      have l := pred_visit index
      rw [Nat.add_sub_cancel] at l
      have word : Within (.fst (.fst .arg)) next (rawPacket (List.ofFn fun i => (b i).val)) 4 := got.left.left
      have rest : Within (.snd (.fst .arg)) next (.bits t) 4 := got.left.right
      have self : Within (.snd .outer) next (.pair packetScanLoop (.pair (num k) fn)) 4 := Within.outer.right
      change Within packetScanLoop env _ _
      cases state : a with
      | none =>
        rw [state] at stored
        have tryTest := (calls b).run fnVal word
        have seen := Within.no (b := .fst (.snd (.fst .outer))) stored tryTest
        have recurse := Within.app self (Within.mk l (Within.mk seen rest)) (ih (test b) t)
        change Within packetScanLoop env
          (packetScanTree enc (scan (tuple (digitInput k) 8) test d (test b) t)) _
        refine (Within.positive ready (Nat.succ_pos _) (Within.app Within.lam read
          (Within.yes got recurse))).mono ?_
        rw [Nat.add_mul d 1,Nat.one_mul]
        unfold packetRound at oldCost ⊢
        omega
      | some hit =>
        rw [state] at stored
        have seen := Within.yes (a := .app (.snd (.snd (.snd .outer))) (.fst (.fst .arg))) stored stored
        have recurse := Within.app self (Within.mk l (Within.mk seen rest)) (ih (some hit) t)
        change Within packetScanLoop env
          (packetScanTree enc (scan (tuple (digitInput k) 8) test d (some hit) t)) _
        refine (Within.positive ready (Nat.succ_pos _) (Within.app Within.lam read
          (Within.yes got recurse))).mono ?_
        rw [Nat.add_mul d 1,Nat.one_mul]
        unfold packetRound at oldCost ⊢
        omega

end BitYPre
