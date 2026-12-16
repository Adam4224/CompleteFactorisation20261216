module

public import BitYSourcePointCall
public import BitYFlagWord

@[expose] public section

/-! The private rank reader uses the actual strip population even on a
degenerate strip. It shares the binary word reader with the public code. -/
namespace BitYSource.Rank
open BitXCode BitYCost BitYPublic
open BitYProbeCount (frame input_eq)
open BitYFeasible (Small Fast Num)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateBudgetedRank (Strip)
open BitPrivateRankInput (rankInput rankThen)
open BitYPre (indexed)
open BitYBackend (Rate Cost)
open Floor.Strip (tree size)
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000
noncomputable section

variable {N i j k l U V W M K L : ℕ} {P Q B ρ x y z t : T} {bits : List Bool}
  {s : Strip} {on : Prop}

open Floor.Strip (arg_q arg_M arg_V arg_Q arg_r arg_slope)
open BitSparsePacketReadClock (word word_value)
open KalaiExactCoin (value_lt)
open BitPrivateStripFloorPrice (prefix_value)

def width (s : Strip) :=
  (ReachedStripDigit.population s.q s.M s.V s.Q s.r s.slope - 1).size

theorem width_num : Num tree size width := by
  have len := (((Num.const 3).mul arg_V).div (.const 4)).sub (arg_V.div (.const 2))
  have n := (Floor.prefix_fast arg_q arg_M arg_V arg_Q arg_r arg_slope len).1
  refine ((n.sub (.const 1)).size).eq ?_
  intro s
  rw [prefix_value]
  rfl

theorem width_small : Small size width := by
  have len := (((Num.const 3).mul arg_V).div (.const 4)).sub (arg_V.div (.const 2))
  have n := (Floor.prefix_fast arg_q arg_M arg_V arg_Q arg_r arg_slope len).1
  refine (n.sub (.const 1)).width.mono ?_
  intro s
  rw [prefix_value]
  exact le_rfl

def countBody := Classical.choose width_num.fast
def exp := Classical.choose (Classical.choose_spec (Classical.choose_spec width_num.fast)).1

theorem count_run (s : Strip) (ρ : T) :
    Within countBody (.pair (tree s) ρ) (num (width s)) ((size s+2)^exp) := by
  have l := Classical.choose_spec (Classical.choose_spec width_num.fast)
  exact (l.2 s ρ).mono (Classical.choose_spec l.1 s)

def dec := T.branch (.fst .arg) (.literal .nil)
  (accept (.app (.lam BitYCoin.decodeLoop) (.mk (.fst (.fst (.fst .arg))) (.literal .nil)))
    (.snd (.fst (.fst .arg))))

def token : Option (ℕ×List Bool)→T
  | none=>.nil
  | some (n,t)=>yes (num n) (.bits t)

theorem dec_run (s : Strip) (bits : List Bool) (ρ : T) :
    Within dec (frame (BitYFlagWord.result (width s) bits) dec ρ)
      (token (rankInput s.q s.M s.V s.Q s.r s.slope bits)) (30*width s+33) := by
  let n := width s
  change Within dec (frame (BitYFlagWord.result n bits) dec ρ)
    (token (transform (SmallFactorStreamedTrials.digitInput n) Fin.val bits)) (30*n+33)
  simp only [BitYFlagWord.result,SmallFactorStreamedTrials.digitInput,transform,thenRead]
  rw [←word_value]
  rcases (word n bits).1 with _|⟨w,t⟩
  · exact (Within.no Within.arg.left .literal).mono (show 3+1+1≤30*n+33 by omega)
  · let saved := T.pair (yes (BitYCoin.digits n w) (.bits t)) (num (word n bits).2)
    have u : Within .arg (frame saved dec ρ) saved 2 := .arg
    have h := BitYCoin.decode_loop n w 0 (frame saved dec ρ)
    rw [zero_mul,zero_add,num_zero] at h
    exact (u.left.yes (accept_run (.app .lam (u.left.left.left.mk .literal) h)
      u.left.left.right)).mono (show 3+(1+(5+1+1)+(30*n+7)+1+5+3)+1≤30*n+33 by omega)

def draw (x b : T) :=
  T.app (.lam dec) (.app (.app YPrograms.code.BitSparsePacketReadClock.word (.app (.lam countBody) x)) b)

def drawCost (s : Strip) :=
  (size s+2)^exp+BitYFlagWord.cost (width s)+30*width s+37

theorem draw_run (hs : Within P ρ (tree s) i) (hb : Within Q ρ (.bits bits) j) :
    Within (draw P Q) ρ (token (rankInput s.q s.M s.V s.Q s.r s.slope bits)) (i+j+drawCost s) := by
  have h := BitYFlagWord.word_run (Within.app .lam hs (count_run s _)) hb
  exact (Within.app .lam h (dec_run s bits ρ)).mono (by unfold drawCost; omega)

theorem drawn {rank : ℕ} {tail : List Bool}
    (hit : rankInput s.q s.M s.V s.Q s.r s.slope bits=some (rank,tail)) :
    rank.size ≤ width s := by
  unfold rankInput transform thenRead at hit
  split at hit
  · contradiction
  · rename_i r t got
    cases Option.some.inj hit
    exact Nat.size_le.mpr r.isLt

end
end BitYSource.Rank
set_option linter.hashCommand false in
#print axioms BitYSource.Rank.draw_run
