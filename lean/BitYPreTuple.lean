module

public import BitYPreDigit
public import BitYPrePacket
public import BitYPreScan

@[expose] public section

/-! Read the tuple required by the preliminary packet and return raw
values in draw order. All short inputs have the same failure result. -/
namespace BitYPre

open BitXCode BitYCost
open SmallFactorStreamedTrials (tuple digitInput)

def tupleTree {k d : ℕ} : Option ((Fin d → Fin (2^k)) × List Bool) → T
  | none => .nil
  | some (f,t) => .pair (.pair (rawPacket (List.ofFn fun i => (f i).val)) (.bits t)) .nil

def tuplePack : T :=
  let digit := T.fst (.fst (.fst .outer))
  let vals := T.fst (.fst .arg)
  let tail := T.snd (.fst .arg)
  .branch .arg (.literal .nil) (.mk (.mk (.mk digit vals) tail) (.literal .nil))

def tupleNext : T :=
  let count := T.fst (.fst .outer)
  let rest := T.snd (.fst .arg)
  .branch .arg (.literal .nil)
    (.app (.lam tuplePack) (.app (.snd .outer) (.mk (.app predCode count) rest)))

def tupleLoop : T :=
  .branch (.fst .arg) (.mk (.mk (.literal .nil) (.snd .arg)) (.literal .nil))
    (.app (.lam tupleNext) (.app (.app digitCode .outer) (.snd .arg)))

def tuplePrice (k d : ℕ) := d*(digitPrice k+15*d.size+85)+14

private theorem packed_values {k d : ℕ} (x : Fin (2^k)) (f : Fin d → Fin (2^k)) :
    (List.ofFn fun i => (LiteralClassVector.pack d x f i).val) =
      x.val::List.ofFn (fun i => (f i).val) := by
  rw [List.ofFn_succ]
  rfl

theorem tuple_loop_counted (k d : ℕ) (w : List Bool) :
    Within tupleLoop (.pair (.pair (num d) (.bits w)) (.pair tupleLoop (num k)))
      (tupleTree (tuple (digitInput k) d w)) (tuplePrice k d) := by
  induction d generalizing w with
  | zero =>
    rw [num_zero,tuple]
    refine (Within.no Within.arg.left (.mk (.mk Within.literal Within.arg.right) Within.literal)).mono ?_
    simp [tuplePrice]
  | succ d ih =>
    let env := T.pair (.pair (num (d+1)) (.bits w)) (.pair tupleLoop (num k))
    have ready : Within (.fst .arg) env (num (d+1)) 3 := Within.arg.left
    have read := digit_counted (Within.outer : Within .outer env (num k) 3)
      (Within.arg.right : Within (.snd .arg) env (.bits w) 3)
    have inc : tuplePrice k d+digitPrice k+15*(d+1).size+85≤tuplePrice k (d+1) := by
      have le : d.size ≤ (d+1).size := Nat.size_le_size (by omega)
      have fee := Nat.mul_le_mul_left d (show digitPrice k+15*d.size+85≤digitPrice k+15*(d+1).size+85 by omega)
      unfold tuplePrice
      rw [Nat.add_mul d 1,Nat.one_mul]
      omega
    rw [tuple]
    unfold SmallFactorStreamedTrials.thenRead
    cases rd : digitInput k w with
    | none =>
      rw [rd] at read
      refine (Within.positive ready (Nat.succ_pos _) (Within.app Within.lam read
        (Within.no Within.arg Within.literal))).mono (Nat.le_trans ?_ inc)
      omega
    | some res =>
      obtain ⟨x,t⟩ := res
      rw [rd] at read
      let backed := T.pair (.pair (.pair (num x.val) (.bits t)) .nil) (.pair tupleNext env)
      have count : Within (.fst (.fst .outer)) backed (num (d+1)) 5 := Within.outer.left.left
      have rest : Within (.snd (.fst .arg)) backed (.bits t) 4 := Within.arg.left.right
      have previous := pred_visit count
      rw [Nat.add_sub_cancel] at previous
      have recRun := Within.app (Within.outer.right : Within (.snd .outer) backed (.pair tupleLoop (num k)) 4)
        (Within.mk previous rest) (ih t)
      unfold SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead
      cases next : tuple (digitInput k) d t with
      | none =>
        rw [next] at recRun
        simp only [next]
        refine (Within.positive ready (Nat.succ_pos _) (Within.app Within.lam read
          (Within.yes Within.arg (Within.app Within.lam recRun (Within.no Within.arg Within.literal))))).mono
          (Nat.le_trans ?_ inc)
        omega
      | some pair =>
        obtain ⟨f,s⟩ := pair
        rw [next] at recRun
        simp only [next,SmallFactorStreamedTrials.ret]
        let inner := T.pair (tupleTree (some (f,s))) (.pair tuplePack backed)
        have tag : Within .arg inner (tupleTree (some (f,s))) 2 := Within.arg
        have xRep : Within (.fst (.fst (.fst .outer))) inner (num x.val) 6 :=
          Within.outer.left.left.left
        have inherit : Within tuplePack inner (tupleTree (some (LiteralClassVector.pack d x f,s))) 24 := by
          simp only [tupleTree,packed_values,rawPacket,List.foldr_cons]
          refine (Within.yes tag (Within.mk (Within.mk (Within.mk xRep tag.left.left)
            tag.left.right) Within.literal)).mono ?_
          decide
        refine (Within.positive ready (Nat.succ_pos _) (Within.app Within.lam read
          (Within.yes Within.arg (Within.app Within.lam recRun inherit)))).mono (Nat.le_trans ?_ inc)
        omega

end BitYPre
