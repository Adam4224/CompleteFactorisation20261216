module

public import BitYReadWord
public import BitYPrePrimitives
public import SmallFactorStreamedTrials

@[expose] public section

/-! Read and decode a binary preliminary digit with an exact suffix. -/
namespace BitYPre

open BitXCode BitYCost KalaiExactCoin
open SmallFactorStreamedTrials (digitInput)

def digitTree {k : ℕ} : Option (Fin (2^k) × List Bool) → T
  | none => .nil
  | some (x,t) => .pair (.pair (num x.val) (.bits t)) .nil

def digitDecode : T := .app (.lam BitYCoin.decodeLoop) (.mk .arg (.literal .nil))

def finishDigit : T := .branch .arg (.literal .nil)
  (.mk (.mk (.app (.lam digitDecode) (.fst (.fst .arg))) (.snd (.fst .arg))) (.literal .nil))

def digitCode : T := .lam (.lam (.app (.lam finishDigit)
  (.app (.app BitYCoin.readCode (index 1)) (index 0))))

def digitPrice (k : ℕ) := BitYCoin.price k+30*k+60

theorem digit_counted {A B ρ : T} {k i j : ℕ} {w : List Bool}
    (hn : Within A ρ (num k) i) (hw : Within B ρ (.bits w) j) :
    Within (.app (.app digitCode A) B) ρ (digitTree (digitInput k w)) (i+j+digitPrice k) := by
  let p := T.app (.lam finishDigit) (.app (.app BitYCoin.readCode (index 1)) (index 0))
  let env := T.pair (.bits w) (.pair p (.pair (num k) (.pair (.lam p) ρ)))
  have size : Within (index 1) env (num k) 4 := indexed 1 rfl
  have tape : Within (index 0) env (.bits w) 2 := indexed 0 rfl
  have read : Within (.app (.app BitYCoin.readCode (index 1)) (index 0)) env (BitYCoin.output k (readWord k w))
      (BitYCoin.price k+20) :=
    (Within.app (Within.app Within.lam size Within.lam) tape (BitYCoin.read_count k w _)).mono (by omega)
  have result : Within finishDigit (.pair (BitYCoin.output k (readWord k w)) (.pair finishDigit env))
      (digitTree (digitInput k w)) (30*k+30) := by
    unfold digitInput SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead
    cases out : readWord k w with
    | none => exact (Within.no Within.arg Within.literal).mono (by omega)
    | some res =>
      obtain ⟨v,t⟩ := res
      let inner := T.pair (BitYCoin.output k (some (v,t))) (.pair finishDigit env)
      have bits : Within (.fst (.fst .arg)) inner (BitYCoin.digits k v) 4 := Within.arg.left.left
      have work := Within.app Within.lam bits (BitYCoin.decode_count k v _)
      refine (Within.yes Within.arg (Within.mk (Within.mk work Within.arg.left.right) Within.literal)).mono ?_
      omega
  exact (Within.app (Within.app Within.lam hn Within.lam) hw (Within.app Within.lam read result)).mono (by unfold digitPrice; omega)

end BitYPre
